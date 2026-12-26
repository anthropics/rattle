# Mirror dependencies(), crates(), name() and root() in bootstrap/steps.sh.
# This intentionally reads the same line-oriented subset of BUILD.bazel.
# Replace gives a crate's dependencies when a Windows build supplies its
# sources. Its BUILD.bazel is then not read.
function Get-BootstrapGraph([string]$Entry, [hashtable]$Replace = @{}) {
    $ordered = [ordered]@{}
    $visiting = [Collections.Generic.HashSet[string]]::new()
    function Visit-Crate([string]$Label) {
        if ($ordered.Contains($Label)) { return }
        if (!$visiting.Add($Label)) { throw "Dependency cycle at $Label." }
        $folder = $Label.Split(':')[0]
        $deps = @(
            if ($Label -cne 'library/core') { 'library/core' }
            if ($Replace.ContainsKey($Label)) { $Replace[$Label] } else {
                foreach ($line in Get-Content -LiteralPath "$rattle/$folder/BUILD.bazel") {
                    if ($line -cmatch '^ *(?:deps = \[)?"//([^"]+)') { $Matches[1] }
                }
            }
        )
        foreach ($dep in $deps) { Visit-Crate $dep }
        [void]$visiting.Remove($Label)

        $roots = @("$folder/src/lib.rt", "$folder/src/main.rt", "build/$folder/src/lib.rt" |
            Where-Object { Test-Path -LiteralPath "$rattle/$_" -PathType Leaf })
        if ($roots.Count -gt 1) { throw "Ambiguous crate root for $Label." }
        $file = $null
        $target = $null
        $count = 0
        if ($roots.Count) {
            $file = $roots[0]
            $target = Get-Content -LiteralPath "$rattle/$file" |
                Where-Object { $_ -cmatch '^#!\[targets\(' } | Select-Object -First 1
            $count = @(Get-ChildItem -LiteralPath (Split-Path "$rattle/$file") -File -Recurse -Filter '*.rt').Count
        }
        $ordered[$Label] = [pscustomobject]@{
            Label=$Label; Name=($Label -split '[:/]')[-1]; Dependencies=$deps
            Root=$file; Files=$count; Targets=$target
        }
    }
    Visit-Crate $Entry
    $ordered.Values
}
