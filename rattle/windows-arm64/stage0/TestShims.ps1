#requires -Version 7.4
# Build as Rust what stands in for the standard library in Stage 0's build of
# the interpreter and the driver, and compare it with Rust's library.
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$root = [IO.Directory]::CreateDirectory("$PSScriptRoot/../build/stage0/shims $([guid]::NewGuid())").FullName
foreach ($name in 'interpreter/number','more/lib','interpreter/number_test','more/more_test') {
    $source = Get-ChildItem -Path "$PSScriptRoot/bootstrap/$name.*" | Select-Object -First 1
    $text = [IO.File]::ReadAllText($source.FullName).ReplaceLineEndings("`n")
    # Rattle has a bound for what can be dropped. In Rust, that is everything.
    $text = $text -creplace '(?m)^#!\[targets.*$|^#\[derive\(Drop\)\]$|^ +I::IntoIter: Drop,$', ''
    $text = $text.Replace(' + Drop','').Replace('T: Drop, E: Drop','T, E').Replace('A: Drop, B: Drop','A, B').Replace('<T: Drop>','<T>')
    $text = $text -creplace 'pub trait (\w+(?:<[^>]*>)?) \{', 'pub trait $1: Sized {'
    [IO.File]::WriteAllText("$root/$(Split-Path $name -Leaf)$($source.Extension)", $text)
}
foreach ($name in 'number_test','more_test') {
    & rustc --edition 2021 -O -C debug-assertions=on -o "$root/$name.exe" "$root/$name.rs"
    if ($LASTEXITCODE) { throw "Cannot build $name." }
    & "$root/$name.exe"
    if ($LASTEXITCODE) { throw "$name failed." }
}
