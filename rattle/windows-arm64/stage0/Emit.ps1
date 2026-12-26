# Windows ARM64 scalar backend for the operations selected from typed MIR.
# The lists of block exits and conditional labels are separate. A MIR exit
# counts only enclosing block and loop statements.
function ConvertTo-StageAssembly([string]$Code) {
    $items = $Code -split ' ∷ '
    if ($items[-1] -cne '[]') { throw 'Malformed instruction list from AnTT.' }
    $program = foreach ($item in $items[0..($items.Length-2)]) {
        if ($item -cnotmatch '^\("([a-z_]+)", ([0-9]+), ([0-9]+)\)$') {
            throw "Malformed instruction from AnTT: $item"
        }
        [pscustomobject]@{ Op=$Matches[1]; A=[long]$Matches[2]; B=[long]$Matches[3] }
    }
    $signatures = @{}
    foreach ($ins in $program) {
        if ($ins.Op -eq 'function') {
            if ($ins.B -gt 8) { throw 'MIR calls support at most eight register arguments.' }
            $signatures.Add($ins.A,$ins.B)
        }
        if ($ins.Op -like 'bad_*' -or $ins.Op -eq 'escaped_pointer') {
            throw "Unsupported MIR: $($ins.Op) ($($ins.A)). See the saved MIR."
        }
    }
    $main = $program[0].A
    if ($program[0].Op -ne 'entry' -or $signatures[$main] -ne 0) { throw 'Missing MIR entry.' }
    $labels = [Collections.Generic.List[string]]::new()
    $choices = [Collections.Generic.Stack[int]]::new()
    $serial = 0
    '.text'
    '.globl entry'
    'entry:'
    "    b fn$main"
    foreach ($ins in $program) {
        $a = $ins.A
        $b = $ins.B
        switch ($ins.Op) {
            'entry' {}
            'function' {
                $id = $a
                $arity = $b
                ".seh_proc fn$id"
                "fn$($id):"
            }
            'frame' {
                $slots = $a
                # Both the pre-indexed STP and post-indexed LDP must encode this size.
                if ($slots -gt 120 -or $slots -lt $arity) { throw "Unsupported MIR frame: $slots locals." }
                $size = 16 + 16 * [int][Math]::Ceiling($slots / 4.0)
                "    stp x29, x30, [sp, #-$size]!"
                "    .seh_save_fplr_x $size"
                '    mov x29, sp'
                '    .seh_set_fp'
                '    .seh_endprologue'
                for ($i=0; $i -lt $arity; $i++) { "    str w$i, [sp, #$(16 + 4*$i)]" }
            }
            'imm' { "    movz w$a, #$b" }
            { $_ -in 'load','save' } {
                if ($b -ge $slots -or $a -ge 8) { throw "Invalid register or frame slot in fn$id." }
                $op = if ($ins.Op -eq 'load') { 'ldr' } else { 'str' }
                "    $op w$a, [sp, #$(16 + 4*$b)]"
            }
            { $_ -in 'add','sub','mul' } {
                "    $($ins.Op) w0, w1, w0"
                # A u8 subtraction that underflows is also above 255 as unsigned W0.
                '    cmp w0, #255'
                "    b.hi .Lfault$id"
            }
            { $_ -in 'eq','ne','lo','ls','hi','hs' } {
                $serial++
                '    cmp w1, w0'
                '    movz w0, #1'
                "    b.$($ins.Op) .Lcmp$serial"
                '    movz w0, #0'
                ".Lcmp$($serial):"
            }
            'call' {
                if ($signatures[$a] -ne $b) { throw "Unresolved MIR call to fn$a with $b arguments." }
                "    bl fn$a"
            }
            'if' {
                $serial++
                $choices.Push($serial)
                "    cbz w0, .Lelse$serial"
            }
            'else' {
                "    b .Lfi$($choices.Peek())"
                ".Lelse$($choices.Peek()):"
            }
            'fi' { ".Lfi$($choices.Pop()):" }
            'block' { $serial++; $labels.Add(".Lend$serial") }
            'loop' {
                $serial++
                $labels.Add(".Lloop$serial")
                "$($labels[-1]):"
            }
            'exit' {
                if ($a -ge $labels.Count) { throw 'Invalid MIR exit depth.' }
                "    b $($labels[$labels.Count-1-$a])"
            }
            'repeat' {
                "    b $($labels[-1])"
                $labels.RemoveAt($labels.Count-1)
            }
            'end' {
                "$($labels[-1]):"
                $labels.RemoveAt($labels.Count-1)
            }
            'return' { "    b .Lret$id" }
            'trap' { '    brk #1' }
            'finish' {
                if ($labels.Count -or $choices.Count) { throw 'Unclosed MIR control structure.' }
                ".Lfault$($id):"
                '    brk #1'
                ".Lret$($id):"
                '    .seh_startepilogue'
                "    ldp x29, x30, [sp], #$size"
                "    .seh_save_fplr_x $size"
                '    .seh_endepilogue'
                '    ret'
                '    .seh_endproc'
            }
            default { throw "Unknown instruction from AnTT: $($ins.Op)" }
        }
    }
}
