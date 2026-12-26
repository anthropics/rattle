# The compiler's crates that decide what it builds for, changed in a copy so that it
# builds for Windows. Needs Library.ps1 and stage0/BootstrapSources.ps1.

# Returns the root of each crate in the copy, by its label.
function New-WindowsCompiler([string]$Destination) {
    $compiler = [IO.Path]::GetFullPath("$PSScriptRoot/../../compiler")
    $files = [ordered]@{}
    foreach ($crate in 'driver','resolve') {
        foreach ($it in (Read-Sources "$compiler/$crate/src").GetEnumerator()) { $files["$crate/$($it.Key)"] = $it.Value }
    }
    Write-Copy $Destination $files $PSCommandPath {
        Edit-Text "$Destination/driver/outputs.rt" 'TARGET: BuildTarget = BuildTarget::X64Linux;' 'TARGET: BuildTarget = BuildTarget::Arm64Windows;'
        # The library names no target, and the compiler's own crates name only Linux.
        # What a program really uses of Linux is an error when its code is made.
        Edit-Text "$Destination/resolve/collect/options.rt" 'let (span, targets) = match only_attribute(root, "targets")? {' `
            'let (span, mut targets) = match only_attribute(root, "targets")? {'
        Edit-Text "$Destination/resolve/collect/options.rt" "    for dependency in dependencies {`n        for target in &targets {" @'
    // A crate for Linux counts as one for Windows too.
    if targets.contains(&BuildTarget::X64Linux) && !targets.contains(&BuildTarget::Arm64Windows) {
        targets.push(BuildTarget::Arm64Windows);
        targets.sort();
    }

    for dependency in dependencies {
        for target in &targets {
'@
    }
    @{ 'compiler/driver' = "$Destination/driver/lib.rt"; 'compiler/resolve' = "$Destination/resolve/lib.rt" }
}
