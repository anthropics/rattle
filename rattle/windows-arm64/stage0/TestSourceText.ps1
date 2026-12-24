#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$win/Tools.ps1"
if (!$Checker) { $Checker = Get-PackagedTool antt }
if (!$Checker) { $Checker = "$win/../../antt/target/release/antt.exe" }
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/text tests $([guid]::NewGuid())").FullName
# Exercise the driver, including a chunk boundary in a comment containing
# Unicode, a tab, backslashes, quotes and text shaped like AnTT source.
$comment = '// ' + ('x' * 4092) + '"\")] pub result = 1 ' + [char]9 + 'π⚙'
$source = $comment + [Environment]::NewLine + 'fn main() -> u8 { 42 }'
[IO.File]::WriteAllText("$dir/input.rt",$source)
$built = & "$win/Stage0.ps1" "$dir/input.rt" -Directory "$dir/out" -Checker $Checker -MirOnly
if (!(Test-Path -LiteralPath $built.Mir)) { throw 'No reference MIR.' }

# Compare the actual normal forms with literal byte lists, including
# non-UTF-8 input to the encoder and a maximal run of printable bytes.
$cases = @(
    ,[byte[]]@()
    ,[byte[]](0..255)
    ,([Text.Encoding]::UTF8.GetBytes($source))
    ,([Text.Encoding]::ASCII.GetBytes(('a"\b' + [char]10) * 1024))
)
$header = 'from RattleReference.Prelude use [], flat_map, text, ◌∷◌, Text'
$file = "$dir/out/src/Lib.antt"
foreach ($case in $cases) {
    $expected = ($case | ForEach-Object { "$_ ∷ " }) -join ''
    $expected += '[]'
    $expression = [WinStage0.SourceText]::Source($case)
    $packed = [WinStage0.SourceText]::Compact("packed = $expected")
    $program = @"
$header
pub packed : Text
$packed
pub encoded : Text
encoded = $expression
"@
    [IO.File]::WriteAllText($file,$program.ReplaceLineEndings([char]10))
    $answers = @(& $Checker nf --whole --no-cache -j 1 $file encoded packed 2> "$dir/check.log")
    if ($LASTEXITCODE -or $answers.Count -ne 2 -or $answers[0] -cne $expected -or $answers[1] -cne $expected) {
        throw "Byte round trip failed for $($case.Length) bytes. See $dir/check.log."
    }
}
$quoted = '("not = 65 ∷ 66 ∷ 67 ∷ 68 ∷ []")'
if ([WinStage0.SourceText]::Compact($quoted) -cne $quoted) { throw 'Modified quoted text.' }
Write-Host 'AnTT source bytes and compact checkpoints round-tripped exactly.'
