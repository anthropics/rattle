#requires -Version 7.4
# Make PendingN.antt as Stages.ps1 does with
#     advance_imported PendingM.saved (signatures) ImportedN.saved
# but in processes that hold less at once. The layout check of crate M needs the
# definitions, and has no result. The headers of crate N need the item table only.
# The definitions of the result are those of PendingM, so the text is carried over.
#
# With -Expected, compare with a file that Stages.ps1 made.
[CmdletBinding()]
param(
    # The `out` folder of a build.
    [Parameter(Mandatory,Position=0)][string]$Build,
    [Parameter(Mandatory,Position=1)][int]$Number,
    [string]$Signatures,
    [string]$Expected,
    [Parameter(Mandatory)][string]$Checker,
    [int]$ArenaNodes = 48000000,
    [int]$MemoryGiB = 8
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/../Tools.ps1"
$Build = (Resolve-Path -LiteralPath $Build).Path
$Checker = (Resolve-Path -LiteralPath $Checker).Path
Add-Type -TypeDefinition ([IO.File]::ReadAllText("$PSScriptRoot/SourceText.cs"))
Add-Type -TypeDefinition @'
using System; using System.Collections.Generic;
public static class StageRecord {
    // The fields of the record that opens at `at`, as positions of their values.
    public static List<(string Name, int Start, int End)> Fields(string text, int at) {
        const string open = "record {";
        if (string.CompareOrdinal(text, at, open, 0, open.Length) != 0) throw new Exception("No record at " + at);
        var fields = new List<(string, int, int)>();
        int i = at + open.Length, depth = 0;
        while (true) {
            int equals = text.IndexOf(" = ", i, StringComparison.Ordinal);
            string name = text.Substring(i, equals - i);
            int start = equals + 3;
            for (i = start; ; i++) {
                char c = text[i];
                if (c == '"') { for (i++; text[i] != '"'; i++) if (text[i] == '\\') i++; }
                else if (c == '{' || c == '(' || c == '[') depth++;
                else if (depth > 0 && (c == '}' || c == ')' || c == ']')) depth--;
                else if (depth == 0 && (c == ';' || c == '}')) break;
            }
            fields.Add((name, start, i));
            if (text[i] == '}') return fields;
            i += 2;
        }
    }
}
'@
function Get-Fields([string]$Text, [int]$At, [string]$Names) {
    $found = [ordered]@{}
    foreach ($it in [StageRecord]::Fields($Text, $At)) { $found[$it.Item1] = $it }
    if (($found.Keys -join ' ') -cne $Names) { throw "Expected the fields $Names, found $($found.Keys -join ' ')." }
    $found
}
function Get-Part([string]$Text, $Field) { $Text.Substring($Field.Item2, $Field.Item3 - $Field.Item2) }

$before = $Number - 1
$dir = "$Build/parts-$Number-$([guid]::NewGuid().ToString('N').Substring(0,8))"
[void][IO.Directory]::CreateDirectory("$dir/src")
$project = Get-Content -Raw -LiteralPath "$Build/antt-project.json" | ConvertFrom-Json -AsHashtable
foreach ($key in @($project.mounts.Keys)) {
    $target = [IO.Path]::GetFullPath($project.mounts[$key], $Build)
    $project.mounts[$key] = [IO.Path]::GetRelativePath($dir, $target).Replace('\','/')
}
[IO.File]::WriteAllText("$dir/antt-project.json", ($project | ConvertTo-Json).ReplaceLineEndings("`n"))
Copy-Item -LiteralPath "$Build/src/Pending$before.antt","$Build/src/Imported$Number.antt" -Destination "$dir/src"

$old = [IO.File]::ReadAllText("$dir/src/Pending$before.antt")
$mark = "abbrev pub saved : Pending`nsaved = "
$at = $old.IndexOf($mark, [StringComparison]::Ordinal)
if ($at -lt 0) { throw 'Missing the saved state.' }
$header = $old.Substring(0, $at)
$work = Get-Fields $old ($at + $mark.Length) 'remaining stage own'
$stage = Get-Fields $old $work.stage.Item2 'program names imports statuses'
$program = Get-Fields $old $stage.program.Item2 'items definitions'
$definitions = Get-Part $old $program.definitions
if (!$Signatures) {
    # The request of the step that failed has them.
    $request = [IO.File]::ReadAllText("$Build/src/Lib.antt")
    $begin = "result = checkpoint (advance_imported Pending$before.saved ("
    $end = ") Imported$Number.saved)"
    $from = $request.IndexOf($begin, [StringComparison]::Ordinal)
    if ($from -lt 0 -or !$request.TrimEnd().EndsWith($end)) { throw 'Lib.antt has another request.' }
    $from += $begin.Length
    $Signatures = $request.Substring($from, $request.TrimEnd().Length - $end.Length - $from)
}

$from = "from WinStage0 use checkpoint, finish_stage, resolve_imported`nfrom RattleReference.Prelude use accepted, refused, tt, ◌++◌, ◌×◌, List"
function Invoke-Checker([string]$Name, [string]$Text) {
    [IO.File]::WriteAllText("$dir/src/Lib.antt", $Text.ReplaceLineEndings("`n") + "`n")
    $clock = [Diagnostics.Stopwatch]::StartNew()
    $answer = & $Checker nf -j 1 --no-cache --whole --arena-nodes $ArenaNodes --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 "$dir/src/Lib.antt" result 2> "$dir/$Name.log"
    if ($LASTEXITCODE) { throw "$Name failed. See $dir/$Name.log." }
    Write-Host ('{0} took {1:n0} s' -f $Name, $clock.Elapsed.TotalSeconds)
    $answer
}

# How the checker itself prints the signatures.
$printed = Invoke-Checker 'signatures' "$header$from`npub result : List B.Definition`nresult = $Signatures"
$printed = $printed -replace ' \{s = [^{}]*\}', ''
if ($printed -cne $Signatures) { throw 'The signatures are not in the printed form.' }

$state = "record Pending$before.saved { remaining = 0; stage.program.definitions = Pending$before.saved.own ++ Pending$before.saved.stage.program.definitions; own = $Signatures }"
$answer = Invoke-Checker 'layouts' @"
pub mod Pending$before
$header$from
pub result : String × String
result = elim (finish_stage ($state) tt) [ accepted _ ↦ ("ok", "") | refused _ ↦ ("invalid", "layouts") ]
"@
if ($answer -cne '("ok", "")') { throw "The layouts of crate $before are wrong. $answer" }

# Copy everything but the definitions.
$slim = $old.Substring(0, $at) + "abbrev pub saved : Stage`nsaved = " +
    $old.Substring($work.stage.Item2, $program.definitions.Item2 - $work.stage.Item2) + '[]' +
    $old.Substring($program.definitions.Item3, $work.stage.Item3 - $program.definitions.Item3) + "`n"
[IO.File]::WriteAllText("$dir/src/Slim.antt", $slim)
$own = Get-Part $old $work.own
$slim = $old = $null
[GC]::Collect()
$answer = Invoke-Checker 'headers' @"
pub mod Slim
pub mod Imported$Number
$header$from
pub result : String × String × Option Pending
result = checkpoint (resolve_imported Slim.saved Imported$Number.saved)
"@
# From here on as in Save-Stage.
$begin = '("ok", "", some '
if (!$answer.StartsWith($begin) -or !$answer.EndsWith('})')) { throw "Rejected. $($answer.Substring(0,[Math]::Min(300,$answer.Length)))" }
if ($answer.Contains('‹out of reach ')) { throw 'The result has an unresolved AnTT name.' }
$new = $answer.Substring($begin.Length, $answer.Length - $begin.Length - 1) -replace ' \{s = [^{}]*\}', ''
$answer = $null
$work = Get-Fields $new 0 'remaining stage own'
$stage = Get-Fields $new $work.stage.Item2 'program names imports statuses'
$program = Get-Fields $new $stage.program.Item2 'items definitions'
if ((Get-Part $new $program.definitions) -cne '[]' -or (Get-Part $new $work.own) -cne '[]') { throw 'Unexpected definitions.' }
$items = [WinStage0.SourceText]::Compact($new.Substring($program.items.Item2 - 'items = '.Length, $program.items.Item3 - $program.items.Item2 + 'items = '.Length))
$allOwn = if ($Signatures -ceq '[]') { $own } else { $Signatures.Substring(0, $Signatures.Length - 2) + $own }
$text = $header + $mark + $new.Substring(0, $program.items.Item2 - 'items = '.Length) + $items +
    $new.Substring($program.items.Item3, $program.definitions.Item2 - $program.items.Item3) + $definitions +
    $new.Substring($program.definitions.Item3, $work.own.Item2 - $program.definitions.Item3) + $allOwn + "}`n"
$file = "$dir/Pending$Number.antt"
[IO.File]::WriteAllText($file, $text)
if ($Expected) {
    if ((Get-FileHash -LiteralPath $file).Hash -cne (Get-FileHash -LiteralPath $Expected).Hash) { throw "$file differs from $Expected." }
    Write-Host 'The same bytes as from one process.'
}
$file
