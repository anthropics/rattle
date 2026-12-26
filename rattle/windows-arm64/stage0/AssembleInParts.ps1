#requires -Version 7.4
# Answer the last request of a build with -StreamBatches,
#     assemble PendingN.saved (signatures) (dependencies) (application)
# but in processes that hold less at once. The layout check of crate N has no
# result. The application and the built-in glue need the definitions of the first
# libraries, but only the third process prints those.
#
# The parts are functions of a copy of src/Lib.antt, since its helpers are private.
# With -Whole, answer in one process instead, to compare.
[CmdletBinding()]
param(
    # The `out` folder of a build.
    [Parameter(Mandatory,Position=0)][string]$Build,
    [Parameter(Mandatory)][string]$Checker,
    [int]$ArenaNodes = 48000000,
    [int]$MemoryGiB = 8,
    [switch]$Whole
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/../Tools.ps1"
. "$PSScriptRoot/Fragments.ps1"
$Build = (Resolve-Path -LiteralPath $Build).Path
$Checker = (Resolve-Path -LiteralPath $Checker).Path

$request = [IO.File]::ReadAllText("$Build/src/Lib.antt")
$call = [regex]::Matches($request, '(?m)^result = checkpoint \(assemble (Pending[0-9]+)\.saved \(')
$import = "from WinStage0 use checkpoint, assemble, Assembly`n"
if ($call.Count -ne 1 -or $request.IndexOf($import) -lt 0) { throw 'Lib.antt has another request.' }
$work = $call[0].Groups[1].Value

$dir = "$Build/assemble-$([guid]::NewGuid().ToString('N').Substring(0,8))"
[void][IO.Directory]::CreateDirectory("$dir/src")
[void][IO.Directory]::CreateDirectory("$dir/stage0")
function Copy-Project([string]$From, [string]$To, [hashtable]$Other) {
    $project = Get-Content -Raw -LiteralPath "$From/antt-project.json" | ConvertFrom-Json -AsHashtable
    foreach ($key in @($project.mounts.Keys)) {
        $target = if ($Other.ContainsKey($key)) { $Other[$key] } else { [IO.Path]::GetFullPath($project.mounts[$key], $From) }
        $project.mounts[$key] = [IO.Path]::GetRelativePath($To, $target).Replace('\','/')
    }
    [IO.File]::WriteAllText("$To/antt-project.json", ($project | ConvertTo-Json).ReplaceLineEndings("`n"))
}
Copy-Project $Build $dir @{ WinStage0 = "$dir/stage0" }
Copy-Project $PSScriptRoot "$dir/stage0" @{}
Copy-Item -LiteralPath "$PSScriptRoot/src" -Destination "$dir/stage0" -Recurse
Copy-Item -LiteralPath "$Build/src/$work.antt" -Destination "$dir/src"
[IO.File]::AppendAllText("$dir/stage0/src/Lib.antt", @'

abbrev pub assemble_layouts : Pending → List Definition → List Text → Files → Result Assembly
assemble_layouts work signatures _ _ = do
  checked ← finish_fragment work signatures
  pure (record { target = "checked"; first_code = []; first_mir = []; rest_code = []; rest_mir = [] })

abbrev pub assemble_first : Pending → List Definition → List Text → Files → Result Assembly
assemble_first work signatures dependencies files = do
  let earlier = work.stage.program
  let stage : Stage = record work.stage {
    program = record earlier { definitions = signatures ++ (work.own ++ earlier.definitions) }
  }
  program ← libraries stage.program dependencies [] files
  main ← entry stage.statuses program
  let own = take (length program.definitions - length stage.program.definitions) program.definitions
  let glue = builtin_glue program.items program.definitions
  let platform = program.items.platform
  pure (record {
    target = platform_name platform;
    first_code = blocks (("entry", main.0, main.1) ∷ stage.imports) platform own;
    first_mir = functions_of own;
    rest_code = map (λ d. LLVM.selected platform [ d ]) glue;
    rest_mir = functions_of glue
  })

abbrev pub assemble_rest : Pending → List Definition → List Text → Files → Result Assembly
assemble_rest work _ _ _ = do
  let platform = work.stage.program.items.platform
  let rest = work.stage.program.definitions
  pure (record {
    target = platform_name platform;
    first_code = [];
    first_mir = [];
    rest_code = map (λ d. LLVM.selected platform [ d ]) rest;
    rest_mir = functions_of rest
  })
'@.ReplaceLineEndings("`n") + "`n")

function Invoke-Part([string]$Name) {
    $text = $request.Replace($import, "from WinStage0 use checkpoint, $Name, Assembly`n").Replace(
        "`nresult = checkpoint (assemble ", "`nresult = checkpoint ($Name ")
    [IO.File]::WriteAllText("$dir/src/Lib.antt", $text)
    $clock = [Diagnostics.Stopwatch]::StartNew()
    $answer = & $Checker nf -j 1 --no-cache --whole --arena-nodes $ArenaNodes --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 "$dir/src/Lib.antt" result 2> "$dir/$Name.log"
    if ($LASTEXITCODE) { throw "$Name failed. See $dir/$Name.log." }
    Write-Host ('{0} took {1:n0} s' -f $Name, $clock.Elapsed.TotalSeconds)
    $answer
}
function Join-Lists([string]$First, [string]$Second) {
    $text = [Text.StringBuilder]::new()
    Add-StageList $text $First
    Add-StageList $text $Second
    $text.Append('[]').ToString()
}
if ($Whole) { return Invoke-Part 'assemble' }
$fields = 'target','first_code','first_mir','rest_code','rest_mir'
$first = Read-StageRecord (Invoke-Part 'assemble_first') $fields
$rest = Read-StageRecord (Invoke-Part 'assemble_rest') $fields
if ($first.target -cne $rest.target) { throw 'The parts are for different targets.' }
$layouts = Read-StageRecord (Invoke-Part 'assemble_layouts') $fields
if ($layouts.target -cne '"checked"') { throw 'The layouts were not checked.' }
$code = Join-Lists $rest.rest_code $first.rest_code
$mir = Join-Lists $rest.rest_mir $first.rest_mir
"(`"ok`", `"`", some record {target = $($first.target); first_code = $($first.first_code); first_mir = $($first.first_mir); rest_code = $code; rest_mir = $mir})"
