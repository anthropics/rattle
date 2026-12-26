# What changes in upstream's library, beside the files that ours replace. Os and
# Std are the folders of the copy. Each edit fails if its text isn't there once.
function Edit-Library([string]$Os, [string]$Std) {
    Update-CompilerText "$Os/lib.rt" "pub mod thread_local;`n" "pub mod thread_local;`npub mod windows;`n"
    Update-CompilerText "$Std/os.rt" "pub mod unix;`n" "pub mod unix;`npub mod windows;`n"
}
