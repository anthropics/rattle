#requires -Version 7.4
# Replay individual definitions from a failed batch in an isolated project.
# A probe reports errors only. It never advances or publishes a checkpoint.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)][string]$Checkpoint,
    [ValidateRange(0,10000000)][int]$Skip = 0,
    [ValidateRange(1,10000)][int]$Count = 220,
    [ValidateRange(1,16)][int]$BatchesPerCheck = 1,
    [ValidateRange(1,64)][int]$MemoryGiB = 8,
    [ValidateRange(1,100000000)][int]$ArenaNodes = 14000000,
    [string]$Checker
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/../Tools.ps1"
if (!$Checker) { $Checker = Get-PackagedTool antt }
if (!$Checker) { $Checker = "$PSScriptRoot/../../../antt/target/release/antt.exe" }
$Checker = (Resolve-Path -LiteralPath $Checker).Path
$saved = Get-Item -LiteralPath $Checkpoint
if ($saved.Name -cnotmatch '^Pending[0-9]+\.antt$') { throw 'Expected a staged PendingN.antt checkpoint.' }
$base = $saved.Directory.Parent.FullName
$dir = "$base/inspect-$([guid]::NewGuid())"
$project = Get-Content -Raw -LiteralPath "$base/antt-project.json" | ConvertFrom-Json -AsHashtable
foreach ($key in @($project.mounts.Keys)) {
    $target = [IO.Path]::GetFullPath($project.mounts[$key],$base)
    $project.mounts[$key] = [IO.Path]::GetRelativePath($dir,$target).Replace('\','/')
}
[void][IO.Directory]::CreateDirectory("$dir/src")
[IO.File]::WriteAllText("$dir/antt-project.json", ($project | ConvertTo-Json).ReplaceLineEndings("`n"))
. "$PSScriptRoot/Fragments.ps1"
$remaining = New-ItemSnapshot $saved.FullName "$dir/src/Snapshot.antt"
$probe = @"
pub mod Snapshot
use RattleReference.Names.Items as I
from RattleReference.Prelude use [], ◌∷◌, ℕ, List, Text, filter_map, accepted, refused, some, none, take, skip, ◌-◌
from RattleReference.Prelude.Failures use Failure
from RattleReference.Names.Items use since
from RattleReference.Program.Definitions use define
abbrev items : I.Items
items = Snapshot.items
"@
# Bound each evaluation independently, while elaborating the checkpoint once.
$names = [Collections.Generic.List[string]]::new()
$size = [int][Math]::Ceiling($Count / $BatchesPerCheck)
for ($offset = 0; $offset -lt $Count; $offset += $size) {
    $from = $Skip + $offset
    $take = [Math]::Min($size, $Count - $offset)
    $name = "result_$offset"
    $names.Add($name)
    $probe += @"

pub $name : List (ℕ × Text × ℕ × Failure)
$name = filter_map (λ (it : I.Item). elim (define items it tt) [
    | refused why ↦ some (it.id, it.name, it.parent, why)
    | accepted _ ↦ none
  ]) (take $take (skip $from (since (items.count - $remaining) items)))
"@
}
[IO.File]::WriteAllText("$dir/src/Lib.antt", $probe.ReplaceLineEndings([char]10))
$answers = @(& $Checker nf -j 1 --no-cache --whole --arena-nodes $ArenaNodes --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 "$dir/src/Lib.antt" @names 2> "$dir/check.log")
if ($LASTEXITCODE) { throw "Inspector failed. See $dir/check.log." }
if ($answers.Count -ne $names.Count) { throw "Incomplete inspector output in $dir." }
$pattern = '^\(([0-9]+), ((?:[0-9]+ ∷ )*\[\]), ([0-9]+), (?:RattleReference.Prelude.Failures\.)?([a-z_]+)(?: ("(?:[^"\\]|\\.)*"))?\) ∷ '
$failures = foreach ($response in $answers) {
    while ($response -cmatch $pattern) {
        $response = $response.Substring($Matches[0].Length)
        $bytes = [byte[]]@([regex]::Matches($Matches[2], '[0-9]+') | ForEach-Object Value)
        [pscustomobject]@{
            Id=[long]$Matches[1]; Name=[Text.Encoding]::UTF8.GetString($bytes)
            Parent=[long]$Matches[3]; Kind=$Matches[4]
            Reason=if ($Matches.ContainsKey(5)) { $Matches[5] | ConvertFrom-Json } else { '' }
        }
    }
    if ($response -cne '[]') { throw "Unexpected inspector output in $dir. $($response.Substring(0,[Math]::Min(200,$response.Length)))" }
}
if (!$failures) { Write-Host 'No rejected definitions in the selected range.' }
$failures
