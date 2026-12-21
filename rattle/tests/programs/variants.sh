#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that each broken variant fails for its own reason, and that a harmless edit beside it still proves.
# Bazel can't run inside a test, so this runs the compiler's steps on a copy, as bazel/ would.
set -euo pipefail

work=$1
shift
logic=(--untracked --logic-hashes "$LOGIC_HASHES")
while (($#)); do
    logic+=(--logic "$1=$2")
    shift 2
done

here=$work/programs
out=$work/out
mkdir -p "$out"
cp -rL "$(dirname "$0")" "$here"
cp -rL "$(dirname "$0")"/../../library/{access,alloc,arena,bump,core,global,heap,os,std} "$here"
cp -rL "$(dirname "$0")"/../library/promised "$here"
chmod -R u+w "$here"

# A variant that changes a claim has to fail at its proof, and not at the test of what is claimed.
for test in $(find "$here" -path '*/proofs/Guarantee.antt'); do
    rm "$test"
    sed -i '/^mod Guarantee$/d' "$(dirname "$test")/Lib.antt"
done
edited=()
theorem_options=()
verdict_options=()

# Each crate's one dependency besides the library's crates.
declare -A depends_on=(
    [quadratic]=quadratic/roots [quadratic/solve]=quadratic/roots
    [vec/app]=vec/vec [writers]=vec/vec
    [allocator/app]=allocator/allocator [allocator/dyn_app]=allocator/allocator [boxes]=arena [arena/tests/local]=arena [arena/tests/quiet]=arena
    [destructors/layers/app]=destructors/layers/mid [destructors/layers/mid]=destructors/layers/low
    [destructors/uses/buffer]=destructors/uses/pool [arena/tests/given]=arena
    [families/app]=families/store [lending/reader]=lending/lend
    [queue/app]=queue/tree [queue/tree]=queue/tasks
    [separate/c]=separate/b [separate/b]=separate/a
    [impl_trait/game]=impl_trait/cards
    [keyed/app]=keyed/pairs [keyed/counting]=keyed/channel
    [assuming]=assuming/numbers
    [shapes/app]=shapes/shape
    [later/app]=later/delays [set/app]=set/tree
)
declare -A unproved
for name in core alloc std; do
    unproved[$name]=$(tr -d ' \n' < "$here/$name/BUILD.bazel" |
        sed -n 's/.*,unproved=\[\([^]]*\)\].*/\1/p' | sed 's/"\([^"]*\)",\?/--unproved-module \1 /g')
done

# No crate passes on these crates' contracts.
standard=core,os,access,heap,global,alloc,std

# The library's crates that its build file names.
library() {
    [[ $1 == core ]] || echo core $(grep -oP '"//library/\K\w+' "$here/$1/BUILD.bazel" | sort -u)
}

# The names of the crates below this one, in link order.
below() {
    local next
    for next in $(library $1) ${depends_on[$1]:-}; do
        below $next
        echo ${next##*/}
    done | awk '!seen[$0]++'
}

# outputs STEP OPTION NAME...
outputs() {
    for name in "${@:3}"; do echo $2 "$out/$name.$1"; done
}

# antt_files FOLDER OPTION
antt_files() {
    [[ ! -d $here/$1 ]] || find "$here/$1" -name '*.antt' -printf "$2 %P=%p\n" | sort
}

# step STEP FOLDER ARGUMENT...
step() {
    "$RATTLE" $1 --library-crates $standard \
        --crate-name ${2##*/} --threads 8 --output "$out/${2##*/}.$1" ${unproved[$2]:-} "${@:3}"
}

proving_step() {
    step "$@" "${logic[@]}" --checked-logic "$out/core.logic"
}

build_crate() {
    local dependency=${depends_on[$1]:-} root=$(ls "$here/$1"/src/{lib,main}.rt 2> /dev/null)
    [[ -z $dependency ]] || build_crate $dependency || return

    local name=${1##*/} direct="$(library $1) ${dependency##*/}"
    local layouts=$(outputs codegen-interface --codegen-interface $direct)
    local source="$(outputs interface --interface $direct) $layouts $root"

    step interface $1 $source &&
        step codegen-interface $1 $source || return

    local read=$({ below $1 | grep -xE "${standard//,/|}"; printf '%s\n' $direct; } | awk '!seen[$0]++')
    local contracts=$(outputs contracts --contracts $read) proofs=$(antt_files $1/proofs --antt)
    local impls=$(sed -n 's#^--antt Impls#--antt ../proofs/Impls#p' <<< "$proofs")
    if [[ $root == */main.rt ]]; then
        proving_step theorem $1 "${theorem_options[@]}" $source $contracts $(antt_files $1/specs --spec) $proofs
    else
        proving_step contracts $1 $source $contracts $(antt_files $1/specs --antt) $impls &&
            proving_step theorem $1 $source $contracts --contracts "$out/$name.contracts" $proofs &&
            proving_step typing $1 $(outputs contracts --contracts $(below $1)) "$out/$name.theorem"
    fi
}

build() {
    local name=${1##*/}

    build_crate $1 &&
        proving_step verdict $1 "${verdict_options[@]}" $(outputs typing "" $(below $1)) "$out/$name.theorem"
}

restore() {
    for file in "${edited[@]}"; do
        cp "$work/original/$file" "$here/$file"
    done
    edited=()
}

# edit FILE OLD NEW
edit() {
    local text=$(< "$here/$1")
    [[ $text == *"$2"* ]] || { echo "$1 doesn't have: $2"; return 1; }

    edited+=("$1")
    printf '%s\n' "${text//"$2"/"$3"}" > "$here/$1"
}

# proves PROGRAM TITLE
proves() {
    build $1 2> "$work/errors" || { cat "$work/errors"; return 1; }
    echo "$1 proves: $2"
    restore
}

# fails PROGRAM TITLE REASON... Each reason is text that the first error must have.
fails() {
    if build $1 2> "$work/errors"; then
        echo "$1 proves, and shouldn't: $2"
        return 1
    fi

    local first=$(awk '/^error/ { count++ } count == 1' "$work/errors")
    for reason in "${@:3}"; do
        [[ $first == *"$reason"* ]] || { cat "$work/errors"; echo "expected: $reason"; return 1; }
    done
    echo "$1 fails:  $2"
    restore
}

check_quadratic() {
    local source=quadratic/roots/src/lib.rt proof=quadratic/roots/proofs/Root.antt

    # A fact is named after its condition, so these rename it in the proof too.
    edit $source 'if discriminant < 0.0' 'let least = 0.0; if discriminant < least'
    edit $proof discriminant-lt0 discriminant-least
    proves quadratic 'naming the least discriminant'

    edit $source 'if discriminant < 0.0' 'let least = -1.0; if discriminant < least'
    edit $proof discriminant-lt0 discriminant-least
    fails quadratic 'the square root of a number that may be negative' not_negative

    edit $source '(value.to_bits() >> 52)' 'let _other = value.to_bits(); (value.to_bits() >> 52)'
    proves quadratic "reading a NaN's bits twice"

    edit $source '& 2047' '& 4095'
    fails quadratic "assuming that a NaN's sign is clear" nan_exponent '`4095` (expected)' '`2047` (found)'

    edit quadratic/solve/src/main.rt '(a != 0.0)' '!(a == 0.0)'
    proves quadratic/solve 'another test that a is not 0'

    edit quadratic/solve/src/main.rt ' & (a != 0.0)' ''
    edit quadratic/solve/specs/Lib.antt ' && not (eq a zero)' ''
    fails quadratic/solve 'letting a be 0' 'asks for `IsNonzero a`'

    edit quadratic/solve/src/bytes.rt 'OUTPUT: u32 = 1' 'OUTPUT: u32 = 0x1'
    proves quadratic/solve 'another spelling of its output file'

    edit quadratic/solve/src/bytes.rt 'OUTPUT: u32 = 1' 'OUTPUT: u32 = 2'
    fails quadratic/solve 'writing to another file' is_writing

    edit quadratic/roots/specs/Lib.antt 'four = fin false 1 (pos 2)' 'four = let two = pos 2 in fin false 1 two'
    proves quadratic/solve 'another spelling of 4 in the specs'

    edit quadratic/roots/specs/Lib.antt 'four = fin false 1 (pos 2)' 'four = fin false 1 (pos 1)'
    fails quadratic/solve 'claiming b² - 2ac' not_negative

    # A known limit: with the same contract, a solve that only runs out of memory is proved.
    local solve=$here/quadratic/solve
    edited+=(quadratic/solve/{src/main.rt,proofs/{Bytes,Events,Lib}.antt})
    rm "$solve"/proofs/{Bytes,Events}.antt
    sed -i -n '/^#\[never_panics\]$/,/^{$/p' "$solve/src/main.rt"
    cat >> "$solve/src/main.rt" << 'END'
    let mut all = std::vec::from_elem(0u8, !0);
    all.push(0);
    let _count = all.len();
    0
}
END
    cat > "$solve/proofs/Lib.antt" << 'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
from Prim.Native.Nat use ◌+◌, ◌-◌
use Rattle.solve.crate.needs as needs
from RattleLanguage.Target use address_space
from native.List use length, length-append
from std.List use [], ◌∷◌
from std.Path use ap, ◌∙◌, ◌≡◌

pub main {𝓁} : needs.main-needs {𝓁}
main = record {
  returns = λ known.
      let all = known.from_elem-all in
      let count = known.len-_count in
      let full : length all.result ≡ address_space known.target - 1 - 0 = all.ensures.len in
      let more : count.result ≡ length all.result + 1 =
        count.ensures.value ∙ ap length known.push.ensures.value ∙ length-append all.result [ 0 ] in
      let fits = count.range in
      absurd (omega only (full, more, fits));
}
END
    proves quadratic/solve 'running out of memory before it reads anything'

    edit quadratic/src/main.rt 'result ≡ 3' 'result ≡ 1 + 2'
    proves quadratic 'another spelling of its status'

    edit quadratic/src/main.rt 'result ≡ 3' 'result ≡ 4'
    fails quadratic 'claiming another status' main-ensures-as-written TypeMismatch

    edit $source '#[total]' '#[never_panics]'
    fails quadratic "claiming to end, when its callees' contracts don't" 'missing field' root-ends
}

# push is proved by hand, so a new statement needs a new step in the proof.
check_vec() {
    local source=vec/vec/src/lib.rt proof=vec/vec/proofs/Methods.antt
    local next=$'\n              '
    local load="loading _ _ \"buffer\" refl itself$next" store="storing \"buffer\" refl (points_room _ _ _)$next"

    edit $source 'self.buffer = buffer;' 'self.buffer = buffer; self.buffer = self.buffer;'
    edit $proof "$store" "$store$load$store"
    proves vec/app 'storing the new buffer twice'

    edit $source 'self.buffer = buffer;' 'self.buffer = self.buffer;'
    edit $proof "past_copies refl$next$store" "$load$store"
    fails vec/app 'keeping the old buffer after growing' Methods.antt

    edit $source 'impl<T: Send> Send' 'impl<T> Send'
    fails vec/vec 'sending it with no bound' Sending.antt 'nothing proves' Vec-threads-rule

    edit $source 'impl<T: Send> Send for Vec<T>' 'impl<T> Send for Vec<Option<T>>'
    fails vec/vec 'or with a parameter inside its argument' Sending.antt 'nothing proves' Vec-threads-rule

    edit vec/vec/proofs/Agrees.antt 'Vec-agrees-by_hand' 'unused'
    edit vec/vec/proofs/Lib.antt 'use Vec-agrees-by_hand' 'use unused'
    fails vec/vec 'no proof that a type may recur through it' "proofs/ doesn't answer" Vec-agrees-by_hand

    edit vec/vec/proofs/Agrees.antt 'from RattleStatements.Proofs.Reader use lists_agree' 'from Rattle.vec.contracts use Vec-agrees-Hidden'
    edit vec/vec/proofs/Agrees.antt ': goals' ': ⦃assumed : Vec-agrees-Hidden {𝓁}⦄ → goals'
    edit vec/vec/proofs/Agrees.antt '_ _ _ _ _ _ each_agrees = lists_agree {𝓁} each_agrees' '⦃assumed⦄ = assumed.it'
    fails vec/vec 'proving that from itself' 'nothing here can pass' Vec-agrees-Hidden
}

# in_debt RESULT adds a partial function that only a thread in debt can call, and that claims to return 3.
in_debt() {
    cat >> "$here/endless/src/main.rt" << END
fn in_debt() -> u8
    spec {
        λ run. partial_triple (λ _ _. any_effects) (λ account _. account.owes ≢ []) run
          λ account _ result account_after. (result ≡ 3) × (account ≡ account_after)
    }
{ $1 }
END
    edited+=(endless/src/main.rt)
    edit endless/proofs/Lib.antt 'pub main {𝓁} :' 'pub in_debt {𝓁} : needs.in_debt-needs {𝓁}
in_debt = record { returns = λ _. (refl, refl) }
pub main {𝓁} :'
}

check_endless() {
    edit endless/src/main.rt 'fn main' '#[total] fn main'
    fails endless 'a total main, which promises that every thread returns' start_worker-ends

    edit endless/src/main.rt 'fn main' '#[total] fn detach() { thread::spawn_detached(|| total_if { ⊥ } { serve() }); } fn main'
    fails endless 'a total spawn_detached of work that may not end' spawn_detached-ends

    in_debt 3
    proves endless 'a partial triple for a thread in debt'

    in_debt 7
    fails endless 'a false partial triple for a thread in debt' in_debt
}

# reorder CALL ACCESS ORDERING NUMBER changes one access's ordering, in the source and in its proof.
reorder() {
    edit dekker/src/main.rt "$1Ordering::SeqCst" "$1Ordering::$3"
    edit dekker/proofs/Visiting.antt "(in_seq_cst $2)" "(record (in_seq_cst $2) { order = $4; is_order = omega })"
}

check_dekker() {
    local store=('store(1, ' '(stores 1) (κ 0) mine_at') load=('load(' 'loads (κ 1) other_at')

    reorder "${store[@]}" SeqCst 4
    reorder "${load[@]}" SeqCst 4
    proves dekker 'the same edits to the proof, with SeqCst'

    reorder "${store[@]}" Release 1
    fails dekker 'a release store' only_seq_cst 'false ≡ true'

    reorder "${load[@]}" Acquire 2
    fails dekker 'an acquire load' only_seq_cst 'false ≡ true'

    local impl='unsafe impl Sync for Flag {}' unanswered="proofs/ doesn't answer"
    local differs="doesn't show that every thread reads it alike"

    edit dekker/proofs/Sync.antt 'Flag-threads-by_hand' 'unused'
    edit dekker/proofs/Lib.antt 'Flag-threads-by_hand' 'unused'
    fails dekker 'an impl of Sync with no proof' "$differs" Flag-threads-by_hand

    edit dekker/specs/Lib.antt 'Model use Model' 'Model use Model, number
pub from RattleOwnership.Formula use fhere'
    edit dekker/src/main.rt "$impl" "$impl
        struct Local {}
        unsafe impl Owns for Local {
            ghost Value = { Unit };
            ghost decode = { λ _ _. tt };
            ghost definition = {
                let it = specs.ticket_definition in
                record it { owned = λ _ v. specs.fhere λ home. it.owned (specs.number home) v }
            };
        }
        unsafe impl Send for Local {}"
    fails dekker 'one that nothing uses, for a type that names its thread' "$differs" Local-threads-by_hand

    edit dekker/src/main.rt "$impl" "$impl
        #[derive(Clone, Copy)] struct Twin {}
        unsafe impl Owns for Twin {
            ghost Value = { Unit };
            ghost decode = { λ _ _. tt };
            ghost definition = { specs.ticket_definition };
        }"
    fails dekker 'a ticket that can be copied' "$unanswered" Twin-impl-Copy-by_hand
}

check_queue() {
    local source=queue/tree/src/lib.rt proof=queue/tree/proofs/Lib.antt

    edit $source 'visit(queue, right' 'core::mem::forget(below.clone()); visit(queue, right'
    proves queue/app 'forgetting a spare label'

    # The proof loses that call's goals, and keeps what is known of the right subtree.
    edit $source 'visit(queue, right, below, step);' 'core::mem::forget(below);'
    edit queue/tree/proofs/Invariants.antt '; visit-in-Node-ghosts = outer' ''
    edit $proof '  visit-in-Node-' '  -- '
    edit $proof 'it.deref_mut-right.ensures.unnamed-2' 'it.end-right in'
    edit $proof '∙ it.visit-in-Node' '--'
    edit $proof '∙ ap (specs.scan f it.step-below.result)' '--'
    fails queue/app "forgetting the right subtree's task" 'the other has `it.in-Node.field-2`'
}

# resize SIZE changes the buffer, and not the contracts' bound.
resize() {
    edit cat/src/main.rt '[0; 4096]' "[0; $1]"
    edit cat/proofs/Events.antt 'size ≡ 4096' "size ≡ $1"
    edit cat/proofs/Invariants.antt 'buffer ≡ 4096' "buffer ≡ $1"
    edit cat/proofs/Lib.antt 'replicate 4096' "replicate $1"
}

# copies STATUS TARGET COMMANDS: runs `cp` on the files that those commands make.
copies() (
    cd "$(mktemp -d -p "$work")"
    eval "$3"

    local status=0
    "$out/cp.verdict" || status=$?
    [[ $status == "$1" && $(< out) == "$2" ]] || { echo "cp is wrong after: $3"; exit 1; }
)

check_cp() {
    edit cp/src/main.rt '4096' '2048'
    proves cp 'a smaller buffer'

    copies 0 new 'echo new > in; echo longer > out'
    copies 1 kept 'echo kept > in; ln in out'
    copies 1 kept 'mkdir in; echo kept > out'

    edit cp/src/main.rt '!is_same && ' '(is_same || !is_same) && '
    fails cp 'copying a file onto itself' can_copy

    edit cp/src/main.rt 'to.close()?;' 'to.close()?; to.write(&[1])?;'
    fails cp 'a use after close' 'may have been moved'

    edit cp/src/main.rt 'to.close()?;' 'to.close()?; to.close()?;'
    fails cp 'two closes' 'may have been moved'

    edit cp/src/main.rt 'fn copy_all(' 'fn patch(to: &File) -> io::Result<()> { std::os::unix::fs::FileExt::write_all_at(to, &[1], 0) } fn copy_all('
    fails cp 'a write that the claim would miss' 'may do any IO'

    edit cp/src/main.rt 'copy_all(&mut from, &mut to)' 'copy_all(&mut to, &mut from)'
    fails cp 'swapping the files' 'right after `JustOpened`'

    edit cp/src/main.rt 'open("out")' 'open("in")'
    fails cp 'writing to the source' IsOpenBy

    edit cp/src/main.rt 'split_at(written)' 'split_at(bytes.len())'
    fails cp 'ignoring a short write' '`known.in_ok-written.field-0` (found)'

    edit cp/src/main.rt 'open("in")' 'open("i\0n")'
    edit cp/specs/Claim.antt '[ 105, 110, 0 ]' '[ 105, 0, 110, 0 ]'
    fails cp 'a path with a zero byte' '`false ≡ true`'

    edit cp/src/main.rt 'to.close()?;' 'to.close()?; std::mem::forget(from);'
    fails cp 'leaving the source open' 'has no field `drop-from`'

    edit cp/src/main.rt 'ensures io { specs.Finished' 'ensures io { 0 < this-call.lock_limit → specs.Finished'
    fails cp 'a lock limit after the call' 'lock_limit'
}

check_replace() {
    edit replace/src/main.rt 'return Ok(1)' 'return Ok(2)'
    proves replace 'another status for a short write'

    edit replace/src/main.rt 'let _closed = file.close()?;' ''
    edit replace/src/main.rt '"out")?;' '"out")?; let _closed = file.close()?;'
    fails replace 'renaming before the close' 'has no field `close-_closed`'

    edit replace/src/main.rt 'rename("new", "out")' 'rename("out", "new")'
    fails replace 'renaming the other way' 'IsRename'

    edit replace/src/main.rt 'remove("new")' 'remove("out")'
    fails replace 'removing the target' 'IsRemoval'

    local closed='returns-in_err-_closed = λ _. record { plain = tt; io = tt };'
    local renamed=${closed/_closed/rename}
    edit replace/durable/src/main.rt $'    File::rename("new", "out")\n' $'    File::rename("new", "out")?;\n    Ok(())\n'
    edit replace/durable/proofs/Lib.antt "$closed" "$closed $renamed"
    proves replace/durable 'passing on the error of the rename'

    edit replace/durable/src/main.rt 'Logged::sync_all(&mut file)?;' 'File::rename("new", "out")?; Logged::sync_all(&mut file)?;'
    edit replace/durable/src/main.rt $'    File::rename("new", "out")\n' $'    Ok(())\n'
    edit replace/durable/proofs/Lib.antt "$closed" "$closed $renamed"
    fails replace/durable 'renaming before the sync' 'has no field `sync_all`'

    edit replace/durable/src/main.rt 'Logged::sync_all(&mut file)?;' 'drop(Logged::sync_all(&mut file));'
    edit replace/durable/proofs/Lib.antt "${closed/_closed/sync_all}" ''
    fails replace/durable 'ignoring a failed sync' 'has no field `in_ok-sync_all`'
}

check_cat() {
    resize 2048
    proves cat 'a smaller buffer'

    resize 0
    fails cat 'stopping at an empty read' 'read-count-requires'

    resize 8192
    fails cat 'holding back more than 4,096 bytes' '`length (bytes_read it.call)` = 4097'

    edit cat/src/main.rt 'bytes = bytes.split_at' 'let _all = bytes.len(); bytes = bytes.split_at'
    proves cat "reading the slice's length again"

    edit cat/src/main.rt 'split_at(written)' 'split_at(bytes.len())'
    fails cat 'ignoring a short write' 'do not join `drop count'

    edit cat/src/main.rt 'Err(_) => 1' 'Err(_) => abort()'
    fails cat 'aborting after an error' 'abort-allowed'

    edit cat/vectored/src/main.rt 'split_at(written)' 'split_at(bytes.len())'
    fails cat/vectored 'ignoring a short write' 'known.len-2.result'

    edit cat/vectored/src/main.rt 'IoSlice::new(piece)' 'IoSlice::new(rest)'
    fails cat/vectored 'listing the wrong buffer' 'split_at-ensures-front'

    edit cat/vectored/src/main.rt '0; 8192' '0; 8193'
    fails cat/vectored 'holding back more than 8,192 bytes' 'buffer` = 8193'
}

check_cancel() {
    edit cancel/src/main.rt 'let second =' '*next = *next; let second ='
    proves cancel 'writing the old value between the awaits'

    edit cancel/src/main.rt 'let second =' '*next = copy; let second ='
    fails cancel 'writing the new value between the awaits' await-second-canceled known.args.next.old

    edit cancel/src/main.rt '/// Is pending once' "async fn idle() {}
        #[never_panics] fn late(context: &mut Context<'_>) {
            let mut future = idle();
            if let Poll::Ready(_) = future.poll(context) { let _again = future.poll(context); }
        } /// Is pending once"
    fails cancel 'polling a future after it was ready' poll-_again-allowed
}

check_later() {
    local source=later/delays/src/lib.rt

    edit $source 'set(&mut first, second).await;' 'let moved = second; set(&mut first, moved).await;'
    proves later/app 'keeping one more T in the frame'

    edit $source 'canceled { (target.new ≡ target.old)' 'canceled { (target.new ≡ value)'
    fails later/delays 'claiming that a canceled set wrote its value' known.args.value
}

check_separate() {
    local larger='specs.larger (T-Score.value x.now) (T-Score.value y.now)'

    edit separate/a/src/lib.rt "result ≡ $larger" "$larger ≡ result"
    proves separate/c "turning best's equation around"

    edit separate/a/src/lib.rt "result ≡ $larger" 'T-Score.value x.now ≤ result'
    fails separate/c "weakening best's contract" separate/b/proofs 'the goal fails' score-ensures-as-written

    edit separate/c/src/main.rt 'use core::marker::Model;' 'use core::marker::Model; fn keep(data: u8) requires { «data» ≡ 1 } {}'
    proves separate/c "a word that antt reserves, between marks"

    edit separate/c/src/main.rt 'use core::marker::Model;' 'use core::marker::Model; fn keep(data: u8) requires { data ≡ 1 } {}'
    fails separate/c "a word that antt reserves" 'write `«data»`'
}

# change_key SIGNATURE_AND_BODY adds a function, whose proof is that the invariant held before.
change_key() {
    edit set/tree/src/lib.rt 'use core::mem;' "use core::mem; pub fn change(tree: &mut Tree, key: u8) $1"
    edit set/tree/proofs/Lib.antt 'mod Sets' 'from Rattle.tree.crate.needs use change-needs
mod Sets
pub change {𝓁} : change-needs {𝓁}
change = record { invariant_of-tree = λ known. known.invariant_of-tree }'
}

check_set() {
    local source=set/tree/src/lib.rt

    change_key '{ tree.key = tree.key; }'
    proves set/app 'writing the key that it has'

    change_key '{ tree.key = key; }'
    fails set/app 'writing another key' 'Tree-invariant-Tree' known.args.key

    change_key '-> &mut u8 { &mut tree.key }'
    fails set/app 'returning a &mut to the key' 'Tree-invariant-Tree' known.borrow-key.new

    edit $source 'use core::mem;' 'use core::mem; fn twice(key: u8) -> Tree { Tree { key, left: Some(Box::new(Tree::new(key))), right: None } }'
    fails set/app 'building a tree that is out of order' 'goal invariant_of-result'

    build set/app
    cp "$out/tree.contracts" "$work/tree.contracts"
    edit $source '    key: u8,' '    key: u8, is_red: bool,'
    edit $source 'Tree { key, left' 'Tree { key, is_red: true, left'
    edit $source 'λ key left' 'λ key _ left'
    edit $source '(k : ℕ) → (specs.keys left).has k ≡ true → k < key' '(j : ℕ) → (specs.keys left).has j ≡ true → j < key'
    proves set/app 'a new private field, and another spelling of the invariant'
    cmp "$out/tree.contracts" "$work/tree.contracts"
}

check_lending() {
    local reader=lending/reader/src/main.rt lend=lending/lend/src/lib.rt

    edit $lend 'V::view(&byte)' 'V::view(&{ byte })'
    proves lending/reader 'viewing a copy'

    edit $lend 'V::view(&byte)' 'V::view(&(byte / 2))'
    fails lending/reader 'viewing another byte' weigh_as

    edit $reader 'Held { byte }' 'Held { byte: &0 }'
    fails lending/reader "an impl that breaks a clause about its type's bound" impl-View-for-Halves-view
}

# add_half TYPE VALUE adds a method that requires a ghost member, which has that value for that type.
add_half() {
    local app=shapes/app/src/main.rt half='fn half(&self) -> Self'

    edit shapes/shape/src/lib.rt 'fn children' "ghost is_whole: { Bool } = { true }; $half requires { is_whole ≡ true }; fn children"
    edit $app 'fn children' "$half { self.clone() } fn children"
    edit $app "for $1 {" "for $1 { ghost is_whole = { $2 };"
}

add_locked() {
    local head='pub fn locked(mutex: &std::lang::rust::native::sync::Mutex<u8, std::lang::rust::native::sync::Leveled>, shape: &dyn Shape)'

    edit shapes/shape/src/lib.rt 'pub fn child_sides' "$head { let twin = shape.clone(); let guard = mutex.lock(); $1 } pub fn child_sides"
}

check_shapes() {
    local shape=shapes/shape/src/lib.rt

    edit $shape 'let twin = shape.clone();' 'let twin = shape.clone().clone();'
    proves shapes/app 'a clone of a clone'

    edit $shape 'ensures { result ≤ 8 };' 'ensures { result ≤ 9 };'
    fails shapes/app "claiming more of a clone than its trait ensures" twin_sides

    edit $shape 'return twin.sides();' 'return twin.sides().wrapping_add(1);'
    fails shapes/app 'a wrong result from inside two scopes' last_piece
