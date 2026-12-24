#requires -Version 7.4
# Replay individual definitions from a failed batch in an isolated project.
# A probe reports errors only. It never advances or publishes a checkpoint.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)][string]$Checkpoint,
    [ValidateRange(0,10000000)][int]$Skip = 0,
    [ValidateRange(1,10000)][int]$Count = 220,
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
# The definition checker needs the resolved item table only. Leave both
# earlier crates' MIR and any completed batches out of its term arena.
$snapshot = [IO.File]::ReadAllText($saved.FullName)
$start = $snapshot.IndexOf('abbrev pub saved : Pending', [StringComparison]::Ordinal)
if ($start -lt 0) { throw 'Missing staged declaration.' }
$prefix = $snapshot.Substring($start, [Math]::Min(256, $snapshot.Length - $start))
if ($prefix -cnotmatch '^abbrev pub saved : Pending\r?\nsaved = record \{remaining = (\d+); stage = record \{program = record \{items = ') {
    throw 'Unexpected staged item table.'
}
$remaining = [int]$Matches[1]
$table = $start + $Matches[0].Length
$end = $snapshot.IndexOf('; definitions = ', $table, [StringComparison]::Ordinal)
if ($end -le $table) { throw 'Missing end of staged item table.' }
$items = $snapshot.Substring(0,$start) + "abbrev pub items : I.Items`nitems = " + $snapshot.Substring($table,$end-$table)
[IO.File]::WriteAllText("$dir/src/Snapshot.antt", $items + [char]10)
$snapshot = $items = $null
$probe = @"
pub mod Snapshot
use RattleReference.Names.Items as I
from RattleReference.Prelude use [], ◌∷◌, ℕ, List, Text, filter_map, accepted, refused, some, none, take, skip, ◌-◌
from RattleReference.Prelude.Failures use Failure
from RattleReference.Names.Items use since
from RattleReference.Program.Definitions use define
abbrev items : I.Items
items = Snapshot.items
pub result : List (ℕ × Text × ℕ × Failure)
result = filter_map (λ (it : I.Item). elim (define items it tt) [
    | refused why ↦ some (it.id, it.name, it.parent, why)
    | accepted _ ↦ none
  ]) (take $Count (skip $Skip (since (items.count - $remaining) items)))
"@
[IO.File]::WriteAllText("$dir/src/Lib.antt", $probe.ReplaceLineEndings([char]10))
$response = & $Checker nf -j 1 --no-cache --whole --arena-nodes $ArenaNodes --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 "$dir/src/Lib.antt" result 2> "$dir/check.log"
if ($LASTEXITCODE) { throw "Inspector failed. See $dir/check.log." }
if ($response -ceq '[]') { Write-Host 'No rejected definitions in the selected range.'; return }
$pattern = '^\(([0-9]+), ((?:[0-9]+ ∷ )*\[\]), ([0-9]+), (?:RattleReference.Prelude.Failures\.)?([a-z_]+)(?: ("(?:[^"\\]|\\.)*"))?\) ∷ '
$failures = while ($response -cmatch $pattern) {
    $response = $response.Substring($Matches[0].Length)
    $bytes = [byte[]]@([regex]::Matches($Matches[2], '[0-9]+') | ForEach-Object Value)
    [pscustomobject]@{
        Id=[long]$Matches[1]; Name=[Text.Encoding]::UTF8.GetString($bytes)
        Parent=[long]$Matches[3]; Kind=$Matches[4]
        Reason=if ($Matches.ContainsKey(5)) { $Matches[5] | ConvertFrom-Json } else { '' }
    }
}
if ($response -cne '[]') { throw "Unexpected inspector output in $dir. $($response.Substring(0,[Math]::Min(200,$response.Length)))" }
$failures
