#requires -Version 7.4
# Inventory the upstream bootstrap and probe trusted sources through the Windows driver.
[CmdletBinding()]
param(
    [switch]$InventoryOnly,
    [switch]$Staged,
    [string]$StageCache,
    [string]$Probe = '*',
    [string]$Checker,
    [string]$Directory
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$rattle = (Resolve-Path "$win/..").Path
if (!$Directory) { $Directory = "$win/build/bootstrap" }
$out = [IO.Directory]::CreateDirectory([IO.Path]::GetFullPath($Directory, $PWD.Path)).FullName
$linux = '#![targets("x86_64-linux")]'
$windows = '#![targets("aarch64-windows")]'

. "$PSScriptRoot/BootstrapGraph.ps1"
. "$PSScriptRoot/BootstrapSources.ps1"

$stages = foreach ($entry in 'compiler/cli/bootstrap','compiler/cli/rattle') {
    $graph = @(Get-BootstrapGraph $entry)
    $missing = @($graph | Where-Object { !$_.Root } | ForEach-Object Label)
    $gated = @($graph | Where-Object { $_.Targets -ceq $linux }).Count
    $files = [int]($graph | Measure-Object Files -Sum).Sum
    Write-Host "$entry  $($graph.Count) crates, $files files, $gated Linux-only roots, $($missing.Count) missing roots"
    foreach ($label in $missing) { Write-Host "  Missing $label" }
    [pscustomobject]@{
        Entry=$entry; Crates=$graph.Count; Files=$files; LinuxOnly=$gated; Missing=$missing; Graph=$graph
    }
}
$stages | ConvertTo-Json -Depth 6 | Set-Content -LiteralPath "$out/inventory.json"
Write-Host "Inventory written to $out/inventory.json"
if ($InventoryOnly) { return }

# Keep each run separate so a failed attempt can never pick up old sources or MIR.
$work = [IO.Directory]::CreateDirectory("$out/run-$([guid]::NewGuid())").FullName
Write-Host "Probe directory $work"
function Copy-Crate($Crate, [string]$Destination) {
    $source = Split-Path "$rattle/$($Crate.Root)"
    Copy-Item -LiteralPath $source -Destination $Destination -Recurse
    if ($Crate.Targets -ceq $linux) {
        $path = Join-Path $Destination (Split-Path $Crate.Root -Leaf)
        [IO.File]::WriteAllText($path, [IO.File]::ReadAllText($path).Replace($linux, $windows))
    }
}

function Invoke-Probe {
    param([string]$Name, [string]$Main = 'fn main() -> u8 { 42 }', [string]$Library,
          $Entry, [switch]$Original, [string[]]$Module, [switch]$Native, [string[]]$ArgumentList)
    if ($Name -notlike $Probe) { return }
    # Resolve the larger graphs one crate at a time.
    $useStages = $Staged -or $Name -in 'base','encoding','walk','mir','parallel','object','types','stack','pool_single'
    $base = [IO.Directory]::CreateDirectory("$work/$Name").FullName
    $app = "$base/app"
    $libs = @()
    $edges = @{}
    $changed = @()
    if ($Name -eq 'pool_single') {
        [void][IO.Directory]::CreateDirectory($app)
        Set-Content -LiteralPath "$app/main.rt" -Value $Main
        $libs = @(New-SingleThreadPool "$base/pool")
        if ($useStages) { $edges = @{ pool=@('std'); app=@('std','pool') } }
    } elseif ($Entry) {
        # Entry probes deliberately omit the compiler graph to isolate target selection.
        if ($Original) { $app = Split-Path "$rattle/$($Entry.Root)" }
        else {
            Copy-Crate $Entry $app
            if ($Entry.Targets -ceq $linux) { $changed += $Entry.Label }
        }
    } else {
        [void][IO.Directory]::CreateDirectory($app)
        Set-Content -LiteralPath "$app/main.rt" -Value $Main
        foreach ($path in $Module) { Copy-Item -LiteralPath "$rattle/$path" -Destination $app -Recurse }
        if ($Library) {
            $ordered = @(Get-BootstrapGraph $Library)
            if ($Name -eq 'types') {
                # Keep the encoding and pool prefix identical to the object
                # build. Every library still sees only its declared imports.
                $first = [ordered]@{}
                foreach ($entryName in 'compiler/encoding','compiler/pool/parallel') {
                    foreach ($dep in Get-BootstrapGraph $entryName) { $first[$dep.Label] = $dep }
                }
                foreach ($dep in $ordered) { $first[$dep.Label] = $dep }
                $ordered = @($first.Values)
            }
            foreach ($crate in $ordered) {
                # Stage0 supplies its own core and std, including std's dependencies.
                if ($crate.Label -like 'library/*' -and $crate.Label -ne $Library) { continue }
                $dir = "$base/$($crate.Name)"
                if ($crate.Label -eq 'compiler/pool') {
                    $libs += New-SingleThreadPool $dir
                    $edges.pool = @('std')
                    continue
                }
                Copy-Crate $crate $dir
                $libs += $dir
                if ($useStages) {
                    $edges[$crate.Name] = @($crate.Dependencies | ForEach-Object {
                        if ($_ -notlike 'library/*' -or $_ -eq 'library/std') { ($_ -split '[:/]')[-1] }
                    })
                }
                if ($crate.Targets -ceq $linux) { $changed += $crate.Label }
            }
        }
        if ($useStages -and $Library) { $edges.app = @('std', ($Library -split '[:/]')[-1]) }
    }
    $options = @{
        Source=$app; Library=$libs; Backend='LLVM'; Runtime=$true; Checker=$Checker
        Staged=$useStages; Dependencies=$edges
        Directory="$base/output"; MemoryGiB=4; Run=$Native; MirOnly=(!$Native)
    }
    if ($Name -eq 'encoding') { $edges.app = @('std','base','encoding') }
    if ($Name -in 'parallel','object') { $edges.app = @('std','base','pool',$Name) }
    if ($Name -eq 'object') { $options.BatchSize = @{ object=300 } }
    if ($Name -in 'stack','encoding','walk','pool_single','parallel','object') {
        $options.Collections = $true
        $options.MemoryGiB = 6
    }
    if ($Name -eq 'types') {
        $options.Collections = $true
        $options.MemoryGiB = 8
        $options.ArenaNodes = 14000000
        $options.BatchSize = @{ types=160 }
        $options.StreamBatches = $true
    }
    if ($Name -eq 'mir') {
        $edges.app = @('std','encoding','mir')
        $options.Collections = $true
        $options.MemoryGiB = 8
        $options.BatchSize = @{ mir=320 }
        $options.StackReserveMiB = 32
        $options.Optimization = 0
    }
    if ($useStages) { $options.StageCache = $StageCache }
    if ($ArgumentList) { $options.ArgumentList = $ArgumentList }
    $detail = ''
    try {
        $build = & "$win/Stage0.ps1" @options
        if ($build.Target -cne 'aarch64-windows' -or !(Test-Path -LiteralPath $build.Mir)) {
            throw 'Unexpected Stage 0 result.'
        }
        $status = 'MIR'
        if ($Native) {
            if ($build.NativeExit -ne 42) { throw "Expected exit 42, got $($build.NativeExit)." }
            $status = 'Native'
            $detail = 'Exit 42'
        }
    } catch {
        $detail = $_.Exception.Message
        $status = 'Error'
        if ($detail -cmatch '^Reference front end rejected the source: \("invalid", \[\], "([^"]+)", \[\]\)$') {
            $detail = $Matches[1]
            if (!$Native) { $status = 'Rejected' }
        }
        if (!$Native -and $detail.StartsWith('Reference front end rejected stage ')) {
            $status = 'Rejected'
        }
    }
    Write-Host "$Name  $status  $detail"
    [pscustomobject]@{ Name=$Name; Retargeted=$changed; Status=$status; Detail=$detail }
}

$results = @(
    Invoke-Probe step -Module compiler/base/stack/src/step.rt -Native -Main @'
mod step;
fn main() -> u8 {
    let s: step::Step<u8, u8, u8> = step::Step::Call(40, 2);
    match s {
        step::Step::Call(a, b) => a + b,
        _ => 0,
    }
}
'@
    Invoke-Probe wide_limits -Library compiler/limits/optimizing:wide_limits -Native -Main 'fn main() -> u8 { (wide_limits::REGISTER_BITS * 2) as u8 }'
    foreach ($stage in $stages) {
        $cli = $stage.Graph[-1]
        Invoke-Probe $cli.Name -Entry $cli -Original
        Invoke-Probe "$($cli.Name)-windows" -Entry $cli
    }
    Invoke-Probe os -Library library/os
    $limitsTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/limits.rt" -Raw
    Invoke-Probe limits -Library compiler/limits -Native -Main $limitsTest
    $claimsTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/claims.rt" -Raw
    Invoke-Probe base -Library compiler/base -Main $claimsTest -Native
    $stackTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/stack.rt" -Raw
    Invoke-Probe stack -Library compiler/base/stack -Main $stackTest -Native
    $walkTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/walk.rt" -Raw
    Invoke-Probe walk -Library compiler/base/walk -Main $walkTest -Native
    $encodingTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/encoding.rt" -Raw
    Invoke-Probe encoding -Library compiler/encoding -Main $encodingTest -Native
    # Opt in to the 121-file inference graph separately from the smoke checks.
    if ($Probe -ceq 'types') {
        Invoke-Probe types -Library compiler/types -Main 'fn main() -> u8 { if types::IntTy::I32.is_signed() { 42 } else { 0 } }'
    }
    $mirTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/mir.rt" -Raw
    Invoke-Probe mir -Library compiler/mir -Main $mirTest -Native
    Invoke-Probe base_item -Library compiler/limits -Module @(
        'compiler/base/src/id.rt','compiler/base/src/name.rt',
        'compiler/base/src/item_index.rt','compiler/base/src/item_index',
        'compiler/base/src/item.rt','compiler/base/src/item'
    ) -Native -Main @'
mod id;
mod name;
mod item_index;
mod item;
pub use id::{IdVec, table_is_full};
pub use name::Name;
pub use item::{ItemId, ItemPath};
fn main() -> u8 {
    let path = ItemPath::root("app").child("main");
    if path.id() != ItemId::root("app").child("main") { return 1; }
    if path.names().len() != 2 { return 2; }
    42
}
'@
    $reportTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/reports.rt" -Raw
    Invoke-Probe base_reports -Module compiler/base/src/span.rt,compiler/base/src/diagnostics.rt -Native -Main $reportTest
    $sourceTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/source.rt" -Raw
    Invoke-Probe base_source -Library compiler/limits -Module compiler/base/src/span.rt,compiler/base/src/source.rt -Native -Main $sourceTest
    Invoke-Probe base_span -Module compiler/base/src/span.rt -Native -Main @'
mod span;
use span::Span;
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Pair(u32, u32);
fn main() -> u8 {
    let a = Span::new(40, 2);
    if a != a.clone() || a == Span::new(40, 3) || a == Span::new(41, 2) { return 1; }
    if format!("{:?}", a).as_str() != "Span { start: 40, len: 2 }" { return 2; }
    if Pair::default() != Pair(0, 0) { return 3; }
    if format!("{:?}", Pair(a.start(), a.len())).as_str() != "Pair(40, 2)" { return 4; }
    (a.start() + a.len()) as u8
}
'@
    Invoke-Probe machine -Library compiler/backend/x86/machine -Native -Main @'
use machine::{Reg, Width};
fn main() -> u8 {
    let n = Reg { n: 40 };
    let width = Width::W64;
    if width == Width::W32 || width.clone() != width { return 1; }
    (n.n + 2) as u8
}
'@
    $memoTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/memo.rt" -Raw
    Invoke-Probe memo -Library compiler/base/memo -Main $memoTest -Native
    $headerTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/file_header.rt" -Raw
    Invoke-Probe file_header -Library compiler/cli/header:file_header -Main $headerTest -Native
    $fileTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/files.rt" -Raw
    Invoke-Probe bootstrap_files -Library compiler/cli/header:file_header -Main $fileTest -Native `
        -ArgumentList "$win/examples/stage0.rt","$work/bootstrap_files/source.bin"
    $parallelTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/parallel.rt" -Raw
    Invoke-Probe parallel -Library compiler/pool/parallel -Main $parallelTest -Native
    $objectTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/object.rt" -Raw
    Invoke-Probe object -Library compiler/backend/object -Main $objectTest -Native
    $poolTest = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/pool.rt" -Raw
    Invoke-Probe pool_single -Main $poolTest -Native
    if ('base_index' -like $Probe) {
        Invoke-Probe base_index -Native -Main (Get-IndexProbe) `
            -Module compiler/base/src/item_index.rt,compiler/base/src/item_index,compiler/base/src/occurrences.rt
    }
    if ('base_filter' -like $Probe) {
        Invoke-Probe base_filter -Native -Main (Get-FilterProbe) -Module compiler/base/src/key_filter.rt
    }
    if ('base_values' -like $Probe) {
        Invoke-Probe base_values -Library compiler/limits -Native -Main (Get-BaseProbe) `
            -Module @(
                'compiler/base/src/id.rt','compiler/base/src/checked.rt','compiler/base/src/small_vec.rt',
                'compiler/base/src/boxed.rt','compiler/base/src/snapshot.rt','compiler/base/src/name.rt','compiler/base/src/buckets.rt'
            )
    }
    if ('bootstrap_arc' -like $Probe) {
        Invoke-Probe bootstrap_arc -Main ((Get-ArcProbe) + "`nfn main() -> u8 { check() }") -Native
    }
    if ('bootstrap_disk' -like $Probe) {
        $disk = "$work/bootstrap_disk"
        Invoke-Probe bootstrap_disk -Main (Get-DiskProbe) -Native -ArgumentList "$disk/partial.bin","$disk/result.bin",$disk
    }
    if ('bootstrap_diagnostics' -like $Probe) {
        Invoke-Probe bootstrap_diagnostics -Main (Get-DiagnosticsProbe) -Native
    }

    $argsTest = Get-Content -LiteralPath "$win/examples/arguments.rt" -Raw
    Invoke-Probe bootstrap_args -Main $argsTest -Native

    # Resolve each requirement separately because the reference reports only the first error.
    foreach ($item in 'process::ExitCode','fs::File','io::Write','sync::KeyedOnce','marker::Model','env::try_args') {
        Invoke-Probe ($item.Replace('::','-')) -Main "use std::$item; fn main() -> u8 { 42 }"
    }
    foreach ($trait in 'PartialEq','Eq','Debug') {
        $derives = if ($trait -eq 'Eq') { 'PartialEq, Eq' } else { $trait }
        Invoke-Probe "derive-$trait" -Main "#[derive($derives)] enum Width { W8, W16 } fn main() -> u8 { 42 }"
    }
    Invoke-Probe string -Main 'fn main() -> u8 { let s = String::from("a"); 42 }'
    Invoke-Probe split_at_checked -Main 'fn split(bytes: &[u8]) { let _ = bytes.split_at_checked(8); } fn main() -> u8 { 42 }'
)
if (!$results.Count) { throw "No probes matched $Probe." }
ConvertTo-Json -InputObject $results -Depth 4 | Set-Content -LiteralPath "$work/probes.json"
Write-Host "Probe results written to $work/probes.json"
if ($results.Status -contains 'Error') { throw 'A native control or probe failed. See probes.json.' }
