function New-ItemSnapshot([string]$Source, [string]$Destination) {
    # The definition checker needs the resolved item table only. Leave both
    # earlier crates' MIR and any completed batches out of its term arena.
    $snapshot = [IO.File]::ReadAllText($Source)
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
    [IO.File]::WriteAllText($Destination, $items + [char]10)
    return $remaining
}

# All fields are printer-generated terms, with no free-form text between
# lists. Require the exact record shape before splicing any list tails.
function Read-StageRecord([string]$Answer, [string[]]$Fields) {
    $begin = '("ok", "", some record {'
    if (!$Answer.StartsWith($begin) -or !$Answer.EndsWith('})')) {
        throw "Unexpected translation result. $($Answer.Substring(0,[Math]::Min(250,$Answer.Length)))"
    }
    if ($Answer.Contains('‹out of reach ')) { throw 'Unresolved name in fragment.' }
    $start = $begin.Length
    $record = @{}
    for ($i = 0; $i -lt $Fields.Length; ++$i) {
        $prefix = "$($Fields[$i]) = "
        if ($Answer.Substring($start, $prefix.Length) -cne $prefix) { throw "Expected $prefix" }
        $start += $prefix.Length
        $end = if ($i + 1 -eq $Fields.Length) { $Answer.Length - 2 } else {
            $Answer.IndexOf("; $($Fields[$i+1]) = ",$start,[StringComparison]::Ordinal)
        }
        if ($end -le $start) { throw "Incomplete field $prefix" }
        $record[$Fields[$i]] = $Answer.Substring($start, $end - $start)
        $start = $end + 2
    }
    $record
}

function Add-StageList([Text.StringBuilder]$Text, [string]$Items) {
    if ($Items -ceq '[]') { return }
    if (!$Items.EndsWith(' ∷ []')) { throw 'Expected a list in the staged compiler result.' }
    [void]$Text.Append($Items,0,$Items.Length - 2)
}

function Get-FragmentSignatures([string]$Work, [int]$Size) {
    $remaining = New-ItemSnapshot "$dir/src/$Work.antt" "$dir/src/Snapshot.antt"
    $total = $remaining
    $cacheFlags = @('--no-cache')
    if ($ModuleCache) {
        [void][IO.Directory]::CreateDirectory($ModuleCache)
        $cacheFlags = @()
    }
    if ($StageCache) {
        # The parent key covers the checker and preceding libraries. Hash
        # the resolved table too, including the final library's visibility.
        $sourceHash = (Get-FileHash -LiteralPath "$dir/src/Snapshot.antt").Hash
        $readerHash = (Get-FileHash -LiteralPath $PSCommandPath).Hash
        $fragmentKey = Get-StageKey "fragment $key $readerHash $sourceHash $Size $ModuleCache"
        $cacheDir = [IO.Directory]::CreateDirectory("$cacheDir/fragments").FullName
    }
    # Search all batch sizes that a previous build could have used. A
    # lookahead checks only presence. Validate the digest before each use.
    function Find-Fragment([int]$Left, [string]$Destination) {
        $candidate = $Size
        while ($candidate -gt 0) {
            $fragmentId = Get-StageKey "$fragmentKey $Left $candidate"
            if ($Destination) {
                if (Restore-Stage $fragmentId $Destination) { return $candidate }
            } elseif ([IO.Directory]::GetFiles($cacheDir, "$fragmentId.*.antt").Length) {
                return $candidate
            }
            if ($candidate -eq 1 -or $Left -eq 1) { break }
            $candidate = [int][Math]::Ceiling([Math]::Min($candidate, $Left) / 2)
        }
        0
    }

    $answers = [Collections.Generic.Queue[string]]::new()
    $limit = $BatchesPerCheck
    $singleUntil = $total
    $signatures = [Text.StringBuilder]::new()
    $parts = [Collections.Generic.List[string]]::new()
    $count = $Size
    while ($remaining -gt 0) {
        Write-Host "$label has $remaining items left"
        $part = "$dir/stage-$i-$remaining"
        $hit = $false
        if ($StageCache) {
            # Consume a group in order, even if a concurrent publisher
            # completes the same work in the meantime.
            if (!$answers.Count) {
                $cached = Find-Fragment $remaining "$part.result"
                if ($cached) { $hit = $true; $count = $cached }
            }
            $id = Get-StageKey "$fragmentKey $remaining $count"
        }
        if ($hit) {
            $answer = [IO.File]::ReadAllText("$part.result")
            Write-Host "Restored $label at offset $($total - $remaining)"
        } elseif ($answers.Count) {
            $answer = $answers.Dequeue()
        } else {
            $inputText = @"
pub mod Snapshot
$header
from WinStage0 use checkpoint, translate_fragment, Fragment
"@
            $namesToPrint = [Collections.Generic.List[string]]::new()
            $left = $remaining
            while ($left -gt 0 -and $namesToPrint.Count -lt $limit) {
                # Stop before a cached range, including one previously split.
                if ($StageCache -and $left -ne $remaining -and (Find-Fragment $left)) { break }
                $resultName = "result_$left"
                $namesToPrint.Add($resultName)
                $inputText += @"

pub $resultName : String × String × Option Fragment
$resultName = checkpoint (translate_fragment Snapshot.items $left $count)
"@
                $left -= $count
            }
            [IO.File]::WriteAllText($file, $inputText.ReplaceLineEndings("`n")+"`n")
            # Only repeated fragment checks need the same parsed snapshot.
            # Keep name resolution and final assembly independent of this cache.
            $priorCache = $env:ANTT_CACHE_DIR
            try {
                if ($ModuleCache) { $env:ANTT_CACHE_DIR = $ModuleCache }
                $printed = @(& $Checker nf -j 1 @cacheFlags --whole @arenaFlags --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 $file @namesToPrint 2> "$part.log")
            } finally {
                if ($ModuleCache) { $env:ANTT_CACHE_DIR = $priorCache }
            }
            if ($LASTEXITCODE) {
                if ([IO.File]::ReadAllText("$part.log").Contains('not printed [ResourceLimit]')) {
                    # Discard partial output. Retry each batch alone before
                    # reducing an individual batch's item count.
                    if ($namesToPrint.Count -gt 1) {
                        [IO.File]::Move("$part.log", "$part-group.log", $true)
                        $singleUntil = $left
                        $limit = 1
                        continue
                    }
                    if ($count -gt 1 -and $remaining -gt 1) {
                        [IO.File]::Move("$part.log", "$part-$count.log", $true)
                        $count = [int][Math]::Ceiling([Math]::Min($count, $remaining) / 2)
                        $limit = 1
                        continue
                    }
                }
                throw "Fragment of $label failed at offset $($total - $remaining). See $part.log."
            }
            if ($printed.Count -ne $namesToPrint.Count) { throw "Incomplete fragment output in $part.log." }
            foreach ($line in $printed) { $answers.Enqueue($line) }
            $printed = $null
            $answer = $answers.Dequeue()
        }
        if ($answer.StartsWith('("invalid", ')) {
            throw "Reference front end rejected stage $label at offset $($total - $remaining). $answer"
        }
        $fields = Read-StageRecord $answer signatures,instructions,functions
        if ($StageCache) {
            if (!$hit) {
                [IO.File]::WriteAllText("$part.result", $answer)
                Publish-Stage $id "$part.result"
            }
            [IO.File]::Delete("$part.result")
        }
        Add-StageList $signatures ($fields.signatures -replace ' \{s = [^{}]*\}', '')
        [IO.File]::WriteAllText("$part.code", $fields.instructions)
        [IO.File]::WriteAllText("$part.mir", $fields.functions)
        $parts.Add($part)
        $remaining -= [Math]::Min($count,$remaining)
        $count = $Size
        if ($remaining -le $singleUntil) { $limit = $BatchesPerCheck }
    }
    # The reference prepends each complete crate in source order.
    $fragmentPaths.InsertRange(0, $parts)
    $signatures.Append('[]').ToString()
}

function New-FragmentInput([string]$Work, [string]$Signatures, [string]$DependenciesText, [string]$Application) {
    @"
pub mod $Work
$header
from WinStage0 use checkpoint, assemble, Assembly

pub result : String × String × Option Assembly
result = checkpoint (assemble $Work.saved ($Signatures) ($DependenciesText) ($Application))
"@
}

function Join-StageFragments([string]$Answer) {
    $output = Read-StageRecord $Answer target,first_code,first_mir,rest_code,rest_mir
    if ($output.target -cne ('"' + $Target + '"')) { throw "Unexpected platform $($output.target)" }
    $code = [Text.StringBuilder]::new()
    $mir = [Text.StringBuilder]::new()
    Add-StageList $code $output.first_code
    Add-StageList $mir $output.first_mir
    foreach ($part in $fragmentPaths) {
        Add-StageList $code ([IO.File]::ReadAllText("$part.code"))
        Add-StageList $mir ([IO.File]::ReadAllText("$part.mir"))
    }
    Add-StageList $code $output.rest_code
    Add-StageList $mir $output.rest_mir
    [pscustomobject]@{ Code=$code.Append('[]').ToString(); Mir=$mir.Append('[]').ToString() }
}
