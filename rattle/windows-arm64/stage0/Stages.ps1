# Entries are trusted local compiler state, like the source checkout. The
# content digest catches interrupted writes and disk corruption.
function Get-StageKey([string]$Text) {
    [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($Text)))
}

function Get-StageEnvironmentKey {
    $pending = [Collections.Generic.Queue[string]]::new()
    $seen = [Collections.Generic.HashSet[string]]::new([StringComparer]::OrdinalIgnoreCase)
    foreach ($path in $project.mounts.Values) { $pending.Enqueue([IO.Path]::GetFullPath("$dir/$path")) }
    $sources = [Collections.Generic.List[string]]::new()
    $sources.Add($Checker)
    $sources.Add("$PSScriptRoot/../Stage0.ps1")
    $sources.Add("$PSScriptRoot/Stages.ps1")
    $sources.Add("$PSScriptRoot/SourceText.cs")
    while ($pending.Count) {
        $base = $pending.Dequeue()
        if (!$seen.Add($base)) { continue }
        $file = "$base/antt-project.json"
        $sources.Add($file)
        $config = Get-Content -Raw -LiteralPath $file | ConvertFrom-Json -AsHashtable
        if ($config.Contains('mounts')) {
            foreach ($path in $config.mounts.Values) {
                $pending.Enqueue([IO.Path]::GetFullPath("$base/$path"))
            }
        }
        foreach ($path in [IO.Directory]::EnumerateFiles("$base/src", '*.antt', [IO.SearchOption]::AllDirectories)) {
            $sources.Add($path)
        }
    }
    $sources.Sort([StringComparer]::Ordinal)
    $manifest = foreach ($path in $sources) {
        "$((Get-FileHash -LiteralPath $path).Hash) $path"
    }
    Get-StageKey ($manifest -join "`n")
}

function Restore-Stage([string]$Key, [string]$Destination) {
    foreach ($entry in [IO.Directory]::EnumerateFiles($cacheDir, "$Key.*.antt")) {
        $digest = [IO.Path]::GetFileNameWithoutExtension($entry).Split('.')[-1]
        if ((Get-FileHash -LiteralPath $entry).Hash -ceq $digest) {
            [IO.File]::Copy($entry,$Destination,$true)
            return $true
        }
    }
    $false
}

function Publish-Stage([string]$Key, [string]$Source) {
    $digest = (Get-FileHash -LiteralPath $Source).Hash
    $temp = "$cacheDir/$([guid]::NewGuid()).tmp"
    try {
        [IO.File]::Copy($Source,$temp)
        [IO.File]::Move($temp,"$cacheDir/$Key.$digest.antt",$true)
    } finally { [IO.File]::Delete($temp) }
}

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
from WinStage0 use Stage, Pending, Imported
'@
    foreach ($crate in $BatchSize.Keys) {
        if ($crate -cnotin $names -or $crate -in 'core','std','app' -or [int]$BatchSize[$crate] -lt 1) {
            throw "Expected a positive batch size for a library, got '$crate' with '$($BatchSize[$crate])'."
        }
    }
    foreach ($crate in $SplitNames) {
        if (!$BatchSize.ContainsKey($crate) -or $crate -cnotin $names) {
            throw "Supply an explicit batch size for each library in -SplitNames, got '$crate'."
        }
    }
    function Save-Stage([string]$Import, [string]$Expression, [string]$Type, [string]$Module, [string]$LogName) {
        $inputText = @"
$Import
$header
from WinStage0 use checkpoint, start, with_std, extend, resolve_stage, translate_stage, finish_stage, advance
from WinStage0 use prepare_names, resolve_imported, advance_imported

pub result : String × String × Option $Type
result = checkpoint ($Expression)
"@
        [IO.File]::WriteAllText($file, $inputText.ReplaceLineEndings("`n")+"`n")
        $log = "$dir/$LogName.log"
        $answer = & $Checker nf -j 1 --no-cache --whole @arenaFlags --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 $file result 2> $log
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
        # The item table dominates the cost of reloading large crates.
        # Keep signatures, MIR and the surrounding record exactly as printed.
        $beginTable = $state.IndexOf('items = record {platform = ', [StringComparison]::Ordinal)
        if ($Type -eq 'Imported') {
            $state = [WinStage0.SourceText]::Compact($state)
        } elseif ($beginTable -ge 0) {
            $endTable = $state.IndexOf('; definitions = ', $beginTable, [StringComparison]::Ordinal)
            if ($endTable -gt $beginTable) {
                $items = $state.Substring($beginTable, $endTable - $beginTable)
                $state = $state.Substring(0,$beginTable) + [WinStage0.SourceText]::Compact($items) + $state.Substring($endTable)
            }
        }
        $saved = "$header`nabbrev pub saved : $Type`nsaved = $state`n"
        [IO.File]::WriteAllText("$dir/src/$Module.antt", $saved.ReplaceLineEndings("`n"))
        if ($Type -eq 'Pending') {
            if ($state -cnotmatch '^record \{remaining = (\d+);') { throw "Missing item count for $label." }
            return [int]$Matches[1]
        }
    }
    if ($StageCache) {
        $cacheDir = [IO.Directory]::CreateDirectory([IO.Path]::GetFullPath($StageCache,$PWD.Path)).FullName
        $key = Get-StageEnvironmentKey
    }
    $prefix = ''
    $step = "start $platform $CoreText ($StdText)"
    $file = "$dir/src/Lib.antt"
    for ($i = 0; $i -le $Crates.Count; ++$i) {
        $label = if (!$i) { 'runtime' } else { $names[$i + 2] }
        $restored = $false
        $layer = "$dir/src/Layer$i.antt"
        # Stream a contiguous suffix. The first batched dependency and
        # every following one contribute fragments to the final executable.
        if ($StreamBatches -and $i -and $BatchSize.ContainsKey($label)) {
            $work = "Pending$i"
            $resolve = "resolve_stage Layer$($i - 1).saved ($visible) $($Crates[$i - 1])"
            $beforeNames = $prefix
            $prepare = "prepare_names Layer$($i - 1).saved.program.items ($visible) $($Crates[$i - 1])"
            $resume = "resolve_imported Layer$($i - 1).saved"
            while ($true) {
                $restored = $false
                $pendingFile = "$dir/src/$work.antt"
                if ($StageCache) {
                    # The exact request includes visibility, the next crate's
                    # sources and (on advance) all preceding batch signatures.
                    $key = Get-StageKey "pending $($label -cin $SplitNames)`n$key`n$resolve"
                    $restored = Restore-Stage $key $pendingFile
                }
                if ($restored) {
                    Write-Host "Restored $label in $work.antt"
                } else {
                    if ($label -cin $SplitNames) {
                        $imported = "Imported$i"
                        $path = "$dir/src/$imported.antt"
                        $loaded = $false
                        if ($StageCache) {
                            $importKey = Get-StageKey "imports $key"
                            $loaded = Restore-Stage $importKey $path
                        }
                        if (!$loaded) {
                            Save-Stage $beforeNames $prepare Imported $imported "stage-$i-imports"
                            if ($StageCache) { Publish-Stage $importKey $path }
                        }
                        $prefix += "`npub mod $imported"
                        $resolve = "$resume $imported.saved"
                    }
                    $null = Save-Stage $prefix $resolve Pending $work "stage-$i-names"
                    if ($StageCache) { Publish-Stage $key $pendingFile }
                }
                $size = if ($BatchSize.ContainsKey($label)) { [int]$BatchSize[$label] } else { 160 }
                $signatures = Get-FragmentSignatures $work $size
                $next = if ($i -lt $Crates.Count) { $names[$i + 3] } else { 'app' }
                $imports = if ($edges.ContainsKey($next)) { $edges[$next] } else { "$work.saved.stage.names" }
                if ($i -eq $Crates.Count) {
                    return New-FragmentInput $work $signatures $imports $AppText
                }
                $prefix = "pub mod $work"
                $resolve = "advance $work.saved ($signatures) ($imports) ($($Crates[$i]))"
                # Snapshot still holds the preceding crate's complete item
                # table. The import pass needs neither signatures nor MIR.
                if ($edges.ContainsKey($next)) {
                    $beforeNames = "pub mod Snapshot"
                    $prepare = "prepare_names Snapshot.items ($imports) ($($Crates[$i]))"
                } else {
                    $beforeNames = $prefix
                    $prepare = "prepare_names $work.saved.stage.program.items ($imports) ($($Crates[$i]))"
                }
                $resume = "advance_imported $work.saved ($signatures)"
                $label = $next
                $i++
                $work = "Pending$i"
            }
        }
        if ($StageCache) {
            $key = Get-StageKey "$key`n$($BatchSize[$label])`n$step"
            $restored = Restore-Stage $key $layer
        }
        if ($restored) {
            Write-Host "Restored $label in Layer$i.antt"
        } else {
            if (!$i -and $Collections) {
                # Avoid holding both core and std elaboration results live.
                # Layer0 and its cache key still cover the complete runtime.
                Save-Stage '' "start $platform $CoreText []" Stage RuntimeCore 'stage-0-core'
                $prefix = 'pub mod RuntimeCore'
                $step = "with_std RuntimeCore.saved ($StdText)"
            }
            if ($i -and $BatchSize.ContainsKey($label)) {
                $size = [int]$BatchSize[$label]
                $work = "Pending$i"
                $resolve = "resolve_stage Layer$($i - 1).saved ($visible) $($Crates[$i - 1])"
                $remaining = Save-Stage $prefix $resolve Pending $work "stage-$i-names"
                $prefix = "pub mod $work"
                while ($remaining -gt 0) {
                    Write-Host "$label has $remaining items left"
                    $before = $remaining
                    $remaining = Save-Stage $prefix "translate_stage $work.saved $size" Pending $work "stage-$i-$before"
                    if ($remaining -ge $before) { throw "No progress in $label." }
                }
                $step = "finish_stage $work.saved"
            }
            Save-Stage $prefix $step Stage "Layer$i" "stage-$i"
            Write-Host "Saved $label in Layer$i.antt"
            if ($StageCache) { Publish-Stage $key $layer }
        }
        $prefix = "pub mod Layer$i"
        $next = if ($i -lt $Crates.Count) { $names[$i + 3] } else { 'app' }
        $visible = if ($edges.ContainsKey($next)) { $edges[$next] } else { "Layer$i.saved.names" }
        if ($i -lt $Crates.Count) { $step = "extend Layer$i.saved ($visible) $($Crates[$i])" }
    }
    @"
$prefix
from WinStage0 use resume_llvm, StageOutput
from RattleIeee.Float use binary32, binary64
from RattleReference.Prelude use [], flat_map, text, ◌∷◌
use RattleLanguage.Syntax as M

pub result : StageOutput
result = resume_llvm Layer$($Crates.Count).saved ($visible) ($AppText)
"@
}
