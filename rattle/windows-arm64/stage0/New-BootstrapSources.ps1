#requires -Version 7.4
# Native counterpart of generate_sources in bootstrap/steps.sh.
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 4)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$rattle = (Resolve-Path "$win/..").Path
. "$PSScriptRoot/BootstrapGraph.ps1"
. "$win/Tools.ps1"
if (!$Checker) { $Checker = Get-PackagedTool antt }
if (!$Checker) { $Checker = "$rattle/../antt/target/release/antt.exe" }
$Checker = (Resolve-Path -LiteralPath $Checker).Path
$utf8 = [Text.UTF8Encoding]::new($false,$true)

function Get-ContentDigest([byte[]]$Bytes) {
    [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData($Bytes)).ToLowerInvariant()
}

# Reproduce the call-table modules in memory. Verify each body against
# model.lock before changing its namespace. License headers stay upstream.
function Get-CallTable {
    $modules = [Collections.Generic.Dictionary[string,string]]::new([StringComparer]::Ordinal)
    foreach ($line in Get-Content "$rattle/logic/linux/table/model.lock") {
        if ($line -cnotmatch '^([a-f0-9]{64})  ([^/]+/antt/[^/]+/([A-Za-z0-9_/]+\.antt))$') {
            throw "Malformed model.lock entry $line"
        }
        $digest, $path, $module = $Matches[1], $Matches[2], $Matches[3]
        $source = [IO.File]::ReadAllText("$rattle/../x86-model/$path", $utf8)
        $body = $source -creplace '\A-- Copyright [^\r\n]*\n(?:--(?: [^\r\n]*)?\n)*?-- (?:SPDX-License-Identifier: |Modified by )[^\r\n]*\n',''
        if ((Get-ContentDigest $utf8.GetBytes($body)) -cne $digest) { throw "Model lock mismatch for $path." }
        $modules.Add($module, ($body -creplace '\bX86(?:User)?\.([A-Z])','RattleCallTable.$1'))
    }
    foreach ($module in @($modules.Keys)) {
        $prefix = ''
        foreach ($part in ($module -creplace '\.antt$','').Split('/')) {
            if (!$modules.ContainsKey($prefix.TrimEnd('/') + '.antt')) {
                $lib = $prefix + 'Lib.antt'
                $decl = "pub mod $part`n"
                if (!$modules.ContainsKey($lib)) { $modules.Add($lib, '') }
                if (!$modules[$lib].Contains($decl)) { $modules[$lib] += $decl }
            }
            $prefix += "$part/"
        }
    }
    $files = @{}
    foreach ($path in $modules.Keys) { $files.Add($path, $utf8.GetBytes($modules[$path])) }
    $files
}

# bazel/hash_library.sh hashes an eight-byte length and the NUL-terminated
# contents in path order. Names are included separately in the manifest.
function Get-LogicLine([string]$Folder, [string]$Name) {
    $files = @{}
    if ($Folder -ceq 'logic/linux/table') {
        $files = Get-CallTable
    } else {
        $folder = switch -CaseSensitive ($Folder) {
            'antt:std'    { 'antt/lib' }
            'antt:native' { 'antt/lib/native' }
            'antt:reals'  { 'antt/lib/reals' }
            default       { $Folder -creplace '^antt:', 'antt/port/' }
        }
        $root = "$rattle/$folder/src"
        foreach ($path in [IO.Directory]::EnumerateFiles($root, '*.antt', [IO.SearchOption]::AllDirectories)) {
            $files.Add([IO.Path]::GetRelativePath($root, $path).Replace('\','/'), [IO.File]::ReadAllBytes($path))
        }
    }
    [string[]]$names = $files.Keys
    if (!$names.Count) { throw "No logic sources for $Name." }
    [Array]::Sort($names,[StringComparer]::Ordinal)
    $stream = [IO.MemoryStream]::new()
    try {
        $stream.Position = 8
        foreach ($path in $names) {
            $stream.Write($files[$path])
            $stream.WriteByte(0)
        }
        $stream.Position = 0
        $stream.Write([BitConverter]::GetBytes([long]($stream.Length - 8)))
        "$Name $(Get-ContentDigest $stream.ToArray()) $($names -join ' ')"
    } finally { $stream.Dispose() }
}

function Get-LogicHashes {
    $inside = $false
    foreach ($line in Get-Content "$rattle/bazel/BUILD.bazel") {
        if ($line -cmatch '^    name = "(compiler|stated)_logic",') { $inside = $true }
        if ($line -cmatch '^\)') { $inside = $false }
        if ($inside -and $line -cmatch '"//([^"]+)": "([^"]+)",') {
            Get-LogicLine $Matches[1] $Matches[2]
        }
    }
}

# Use Linux sha256sum's two spaces, regardless of the host. Git for Windows
# marks binary inputs with an asterisk. Generated files have logical paths.
function Get-CompilerHash([hashtable]$Generated) {
    $rows = foreach ($crate in Get-BootstrapGraph 'compiler/cli/rattle') {
        if ($crate.Name -ceq 'compiler_source') { continue }
        $folder = $crate.Label.Split(':')[0] + '/src'
        if ($Generated.ContainsKey($folder)) {
            "$(Get-ContentDigest $utf8.GetBytes($Generated[$folder]))  $folder/lib.rt"
            continue
        }
        if (!$crate.Root) { throw "Missing root for $($crate.Label)." }
        foreach ($path in [IO.Directory]::EnumerateFiles("$rattle/$folder", '*.rt', [IO.SearchOption]::AllDirectories)) {
            $relative = [IO.Path]::GetRelativePath($rattle, $path).Replace('\','/')
            "$(Get-ContentDigest ([IO.File]::ReadAllBytes($path)))  $relative"
        }
    }
    [Array]::Sort($rows,[StringComparer]::Ordinal)
    (Get-ContentDigest $utf8.GetBytes(($rows -join "`n") + "`n")).Substring(0,16)
}

$tables = 'compiler/backend/abi/tables'
$listings = & $Checker nf -j 1 --whole --no-cache --memory-limit "${MemoryGiB}GiB" "$rattle/$tables/assembly/src/Print.antt" text
if ($LASTEXITCODE -or $listings -cnotmatch '^"pub const COUNT: [^"\\]+"$') {
    throw 'Failed to generate table listings.'
}
$logic = @(Get-LogicHashes)
if (!$logic.Count) { throw 'No logic libraries found.' }
$generated = @{
    "$tables/listings/src" = [IO.File]::ReadAllText("$rattle/$tables/listings/line.rt",$utf8) + $listings.Trim('"') + "`n"
    'compiler/proving/logic-hashes/src' = "#![dialect(Rust)]`npub const HASHES: &str = `"$($logic -join "`n")`n`";`n"
}
$hash = Get-CompilerHash $generated
$generated['compiler/cli/source-hash/src'] = "#![dialect(Rust)]`npub const HASH: &[u8] = b`"$hash`";`n"
foreach ($folder in $generated.Keys) {
    $dir = [IO.Directory]::CreateDirectory("$rattle/build/$folder").FullName
    [IO.File]::WriteAllText("$dir/lib.rt",$generated[$folder],$utf8)
}
Write-Host "Generated $($generated.Count) crates from $($logic.Count) logic libraries. Compiler hash $hash"
