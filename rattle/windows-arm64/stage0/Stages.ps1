# Each module contains the reference compiler's checked state through one
# dependency. The next process imports just that module and its new source.
function New-StageInput([string]$CoreText, [string]$StdText, [string[]]$Crates, [string]$AppText) {
    # Preserve the usual -Library visibility unless an explicit graph is provided.
    # Core is implicit. The reference checks that each named dependency exists.
    $edges = @{}
    foreach ($crate in $Dependencies.Keys) {
        if ($crate -cnotin $names -or $crate -in 'core','std') { throw "Unknown crate '$crate'." }
        $imports = foreach ($dependency in $Dependencies[$crate]) {
            if ($dependency -isnot [string] -or $dependency -cnotin $names -or $dependency -eq 'app') {
                throw "Unknown dependency '$dependency' of '$crate'."
            }
            'text "' + $dependency + '"'
        }
        $edges[$crate] = if ($imports) { '[ ' + ($imports -join ', ') + ' ]' } else { '[]' }
    }
    $header = @'
use Rattle.body.specs.Types
use Rattle.syntax.specs.Ast as A
use Rattle.syntax.types as K
from RattleIeee.Float use binary32, binary64
use RattleLanguage.Syntax as M
use RattleLanguage.Types as C
use RattleReference.Names.Items as I
use RattleReference.Encoding.BuiltIn as B
use RattleReference.Types as T
from RattleReference.Tries use branch, empty
from RattleReference.Prelude use [], flat_map, text, ◌∷◌, some, none, true, false, Option, String
from RattleLanguage.Target use arm64_windows, x64_linux
from WinStage0 use Stage
'@
    $prefix = ''
    $step = "start $platform $CoreText ($StdText)"
    $file = "$dir/src/Lib.antt"
    for ($i = 0; $i -le $Crates.Count; ++$i) {
        $label = if (!$i) { 'runtime' } else { $names[$i + 2] }
        $inputText = @"
$prefix
$header
from WinStage0 use checkpoint, start, extend

pub result : String × String × Option Stage
result = checkpoint ($step)
"@
        [IO.File]::WriteAllText($file, $inputText.ReplaceLineEndings("`n")+"`n")
        $log = "$dir/stage-$i.log"
        $answer = & $Checker nf -j 1 --no-cache --whole --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 $file result 2> $log
        if ($LASTEXITCODE) { throw "Stage $label failed. See $log." }
        $begin = '("ok", "", some '
        if ($answer.StartsWith('("invalid", ')) {
            throw "Reference front end rejected stage $label. $answer"
        }
        if (!$answer.StartsWith($begin) -or !$answer.EndsWith('})')) {
            throw "Could not save stage $label. $($answer.Substring(0,[Math]::Min(250,$answer.Length)))"
        }
        if ($answer.Contains('‹out of reach ')) { throw "Stage $label contains an unresolved AnTT name." }
        # The reference bootstrap drops inferred syntax-sort parameters on reload.
        $state = $answer.Substring($begin.Length, $answer.Length - $begin.Length - 1) -replace ' \{s = [^{}]*\}', ''
        $saved = "$header`nabbrev pub saved : Stage`nsaved = $state`n"
        [IO.File]::WriteAllText("$dir/src/Layer$i.antt", $saved.ReplaceLineEndings("`n"))
        Write-Host "Saved $label in Layer$i.antt"
        $prefix = "pub mod Layer$i"
        $next = if ($i -lt $Crates.Count) { $names[$i + 3] } else { 'app' }
        $visible = if ($edges.ContainsKey($next)) { $edges[$next] } else { "Layer$i.saved.names" }
        if ($i -lt $Crates.Count) { $step = "extend Layer$i.saved ($visible) $($Crates[$i])" }
    }
    @"
$prefix
from WinStage0 use resume_llvm, Output
from RattleIeee.Float use binary32, binary64
from RattleReference.Prelude use [], flat_map, text, ◌∷◌
use RattleLanguage.Syntax as M

pub result : Output
result = resume_llvm Layer$($Crates.Count).saved ($visible) ($AppText)
"@
}
