# Lay the Windows library over a copy of upstream's. Needs stage0/BootstrapSources.ps1.
. "$PSScriptRoot/library/Edits.ps1"

function Get-TextHash([string]$Text) {
    [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($Text)))
}

# Two builds at once take turns at making what is at that path.
function Invoke-Alone([string]$Path, [scriptblock]$Work) {
    $turn = [Threading.Mutex]::new($false, "rattle-$(Get-TextHash ([IO.Path]::GetFullPath($Path)))")
    try {
        try { [void]$turn.WaitOne() } catch [Threading.AbandonedMutexException] { }
        try { & $Work } finally { $turn.ReleaseMutex() }
    } finally { $turn.Dispose() }
}

# Every file below a folder, by its path from there. Links count as what they point to.
function Read-Sources([string]$Folder) {
    $all = [ordered]@{}
    foreach ($file in Get-ChildItem -LiteralPath $Folder -Filter '*.rt' -File -Recurse -FollowSymlink | Sort-Object FullName) {
        $all[[IO.Path]::GetRelativePath($Folder, $file.FullName).Replace('\','/')] =
            [IO.File]::ReadAllText($file.FullName).ReplaceLineEndings("`n")
    }
    $all
}

# Upstream's version of each file that ours replaces is in upstream.txt with its hash,
# so that no change there goes unnoticed.
function Assert-Upstream([Collections.Specialized.OrderedDictionary]$Replaced, [string]$List) {
    $known = @{}
    foreach ($line in [IO.File]::ReadAllLines($List)) {
        $hash, $path = $line -split ' ', 2
        $known[$path] = $hash
    }
    foreach ($path in $Replaced.Keys) {
        if ($known[$path] -cne (Get-TextHash $Replaced[$path])) {
            throw "Upstream changed $path. Port the change to native/library, then update upstream.txt."
        }
    }
    foreach ($path in $known.Keys) {
        if (!$Replaced.Contains($path)) { throw "upstream.txt names $path, which nothing here replaces." }
    }
}

# Writes the files to a folder of their own and edits them there. Script holds the
# edits. An unchanged copy is used again.
function Write-Copy([string]$Destination, [Collections.Specialized.OrderedDictionary]$Files, [string]$Script, [scriptblock]$Edit) {
    $parts = @($Files.GetEnumerator() | ForEach-Object { "$($_.Key) $(Get-TextHash $_.Value)" }) +
        (Get-TextHash ([IO.File]::ReadAllText($Script)))
    $stamp = Get-TextHash ($parts -join "`n")
    Invoke-Alone $Destination {
        if (!(Test-Path "$Destination/stamp.txt") -or [IO.File]::ReadAllText("$Destination/stamp.txt") -cne $stamp) {
            if (Test-Path -LiteralPath $Destination) { Remove-Item -LiteralPath $Destination -Recurse -Force }
            foreach ($it in $Files.GetEnumerator()) {
                [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName("$Destination/$($it.Key)"))
                [IO.File]::WriteAllText("$Destination/$($it.Key)", $it.Value)
            }
            & $Edit
            [IO.File]::WriteAllText("$Destination/stamp.txt", $stamp)
        }
    }
}

# Returns the root of each crate in the copy, by its label.
function New-WindowsLibrary([string]$Destination) {
    $library = [IO.Path]::GetFullPath("$PSScriptRoot/../../library")
    $files = [ordered]@{}
    $replaced = [ordered]@{}
    foreach ($crate in 'os','std') {
        foreach ($it in (Read-Sources "$library/$crate/src").GetEnumerator()) { $files["$crate/$($it.Key)"] = $it.Value }
        foreach ($it in (Read-Sources "$PSScriptRoot/library/$crate").GetEnumerator()) {
            $path = "$crate/$($it.Key)"
            if ($files.Contains($path)) { $replaced[$path] = $files[$path] }
            $files[$path] = $it.Value
        }
    }
    Assert-Upstream $replaced "$PSScriptRoot/library/upstream.txt"
    Write-Copy $Destination $files "$PSScriptRoot/library/Edits.ps1" { Edit-Library "$Destination/os" "$Destination/std" }
    @{ 'library/os' = "$Destination/os/lib.rt"; 'library/std' = "$Destination/std/lib.rt" }
}
