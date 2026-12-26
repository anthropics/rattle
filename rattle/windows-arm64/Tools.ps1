# The checker and the emitters write UTF-8. PowerShell decodes a program's output
# with the console's code page, which in a new console is not UTF-8.
[Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)

# A portable installation must never silently fall back to a Rust build.
function Get-PackagedTool([string]$Name) {
    $bin = "$PSScriptRoot/tools"
    if (Test-Path -LiteralPath $bin -PathType Container) {
        return (Resolve-Path -LiteralPath "$bin/$Name.exe" -ErrorAction Stop).Path
    }
}

function Get-AnTTChecker {
    $checker = Get-PackagedTool antt
    if ($checker) { return $checker }
    return (Resolve-Path -LiteralPath "$PSScriptRoot/../../antt/target/debug/antt.exe" -ErrorAction Stop).Path
}
