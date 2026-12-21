# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that break the library's own bodies.

# What each error is about: a function with open goals, or an answer in proofs/.
refused() {
    grep -oP '^error: `\K[^`]+(?=` has goals)' "$work/errors" || true
    grep -oP '^ *--> \K[^:]+\.antt:\d+' "$work/errors" | while IFS=: read file line; do
        head -n $line "$file" | grep -oP '^ {0,2}pub \K\S+' | tail -n 1
    done
}

# refuses CRATE NAME... These functions or answers fail, and no other. A large crate takes minutes, so one build has them all.
refuses() {
    if build_crate $1 2> "$work/errors"; then
        echo "$1 proves, and shouldn't"
        return 1
    fi

    diff <(refused | sort -u) <(printf '%s\n' "${@:2}" | sort)
    [[ $(grep -c '^error' "$work/errors") == $(refused | wc -l) ]] || { cat "$work/errors"; return 1; }
    printf "$1 fails:  %s\n" "${@:2}"
    restore
}

check_options() {
    local option=core/src/option.rt result=core/src/result.rt

    edit $option 'Some(*value)' '{ let copy = *value; Some(copy) }'
    edit $option 'mem::replace(self, Some(value))' 'Some(value)'
    edit $option 'if self.is_none()' 'if true'
    edit $option 'Some(_value) => other' 'Some(value) => { mem::forget(value); other }'
    edit $option 'None => other' 'None => None'
    edit $option 'if keep(&value)' 'if !keep(&value)'
    edit $result $'drop(f);\n                false' $'drop(f);\n                true'
    edit $result 'Err(_error) => other' 'Err(error) => { mem::forget(error); other }'
    edit core/src/ops.rt $'dropped it }\n    {\n        false' $'dropped it }\n    {\n        true'
    edit core/src/mem.rt '!T::drops_nothing()' 'false'
    refuses core ops-Drop-drops_nothing mem-needs_drop \
        option-impl-Option-T-{replace,4-get_or_insert_with,4-and,4-or,4-filter} \
        result-impl-Result-T-E-{is_ok_and,is_err_and,2-or}
}

check_unchecked() {
    local source=core/tests/unchecked/src/lib.rt

    edit $source 'index < items' 'index <= items'
    edit $source 'place < items' 'place <= items'
    edit $source 'text.is_char_boundary(len)' 'len <= text.len()'
    edit $source is_some is_none
    edit $source is_ok is_err
    edit $source '< 0xd800' '<= 0xd800'
    edit $source '% 2' '% 3'
    edit $source '% 10' '% 11'
    refuses core/tests/unchecked element clear start content success character is_odd digit
}

check_keyed_cell() {
    local source=core/tests/keyed_cell/src/lib.rt first='pub fn dropped'
    local loud='pub struct Loud; impl Drop for Loud { fn drop(&mut self) {} }'

    # Nothing limits what this value's drop does.
    edit $source "$first" "$loud impl HasKey for Loud { ghost Key = { ℕ }; ghost key = { λ _. 0 }; } $first"
    edit $source $'serial: 1 })\n}' $'serial: 1 });\n    let _loud = KeyedCell::new(Loud);\n    ticket\n}'
    refuses core/tests/keyed_cell dropped
}

check_slices() {
    local ends=core/src/slice/ends.rt index=core/src/slice/index.rt

    edit $ends 'Some(&self[0])' 'Some(&self[self.len() - 1])'
    edit $ends 'self.split_at(last).0' 'self.split_at(last).1'
    edit $ends 'self.len() < middle' 'self.len() <= middle'
    edit $ends 'index_mut(self, len - 1)' 'index_mut(self, 0)'
    edit $index $'Option<&\'a mut T> {\n        if self >= slice.len() {' $'Option<&\'a mut T> {\n        if self >= slice.len() { slice.reverse();'
    edit $index '  between(slice, if self.is_exhausted { end } else { self.start }, end)' '  between(slice, self.start, end)'
    edit core/src/slice/back_chunks.rt 'if len < size { 0 } else { len - size }' 'if len < size { len } else { len - size }'
    edit core/src/slice/back_chunks.rt 'if size == 0 { len } else { len % size }' 'if size == 0 { len } else { 0 }'
    edit core/src/slice/iter.rt 'round_down(len - 1, self.size)' 'round_down(len, self.size)'
    edit core/src/slice/parts.rt 'chunk_count(self.len, self.size)' 'self.len'
    edit core/src/slice/ascii.rt 'self.split_at(start).1' 'self.split_at(start).0'
    edit core/src/option/deref.rt 'Some(ToTarget::to_target(self.as_ref()?))' 'None'
    refuses core \
        slice-back_chunks-{before_last,left_over} slice-ascii-impl-RefSlice-a-u8-trim_ascii_start-returns \
        slice-iter-impl-DoubleEndedIterator-for-Chunks-a-T-next_back \
        slice-parts-impl-ExactSizeIterator-for-ChunksMut-a-T-len option-deref-impl-Option-T-as_deref \
        slice-ends-impl-RefSlice-a-T-{first,split_last-returns,split_at_checked} \
        slice-ends-impl-MutSlice-a-T-last_mut \
        slice-index-impl-SliceIndex-a-{mut-T-for-usize-get,T-for-RangeInclusive-usize-index}
}

check_moves() {
    local edit=core/src/slice/edit.rt iter=core/src/slice/iter.rt moves=core/src/slice/moves.rt parts=core/src/slice/parts.rt

    edit $edit 'if len > 0 {' 'if len > 1 {'
    edit $edit 'items[last] = value;' ''
    edit $moves 'rest.reverse();' ''
    edit $moves 'mem::swap(&mut self[index], &mut other[index]);' ''
    edit $parts 'Bound::Included(last) => after(*last, all.end)' 'Bound::Included(last) => *last'
    edit $parts 'if front == prefix' 'if front != prefix'
    edit $parts 'Some(patterns::split_last_mut(self))' 'Some(patterns::split_first_mut(self))'
    edit $parts 'split_at_most_mut(all, self.size)' 'split_at_most_mut(all, 1)'
    edit $iter 'self.rest = rest.split_at(1).1' 'self.rest = rest.split_at(size).1'
    edit core/src/slice/search.rt 'near) = (1, if' 'near) = (2, if'
    edit core/src/ops/bounds.rt 'if self.is_exhausted {' 'if false {'
    refuses core \
        slice-edit-{impl-MutSlice-a-T-copy_from_slice,fill_each} \
        slice-moves-impl-MutSlice-a-T-{rotate_left,swap_each_with} \
        slice-parts-{range,impl-RefSlice-a-T-strip_prefix,impl-MutSlice-a-T-split_last_mut} \
        slice-parts-impl-Iterator-for-ChunksMut-a-T-next slice-iter-impl-Iterator-for-Windows-a-T-next \
        slice-search-impl-RefSlice-a-T-is_sorted ops-bounds-impl-RangeBounds-T-for-RangeInclusive-T-{,2-}end_bound
}

check_iterators() {
    local iter=core/src/iter

    edit $iter/counting.rt 'self.count -= 1;' ''
    edit $iter/counting.rt 'replace(&mut self.count, 0)' 'self.count'
    edit $iter/counting.rt 'after_next % step' 'after_next / step'
    edit $iter/filtering.rt $'self.is_done = true;\n        None' 'None'
    edit $iter/filtering.rt '*is_done || !(' '!('
    edit $iter/joining.rt 'B::next(second)' 'None'
    edit $iter/joining.rt 'return next_or_clear(back)' 'return None'
    edit $iter/order.rt 'Some(None) => None' 'Some(None) => self.iter.next_back()'
    edit $iter/sources.rt 'self.next = (' '('
    edit $iter/iterator.rt 'wrapping_add(count, 1)' 'wrapping_add(count, 2)'
    edit $iter/iterator.rt 'if !predicate(item)' 'if predicate(item)'
    edit $iter/iterator.rt 'return Ordering::Greater' 'return Ordering::Less'
    edit $iter/iterator.rt 'Ordering::Less | Ordering::Equal = Ord' 'Ordering::Less = Ord'
    edit $iter/traits.rt 'so_far = function(so_far, item);' 'so_far = function(so_far, item); break;'
    refuses core \
        iter-counting-impl-{Iterator-for-{Take,Skip}-I-next,StepBy-I-remaining} \
        iter-filtering-impl-Iterator-for-{Take,Skip}While-I-P-next \
        iter-joining-impl-Iterator-for-{Chain-A-B,Flatten-I-U}-next \
        iter-order-impl-DoubleEndedIterator-for-Peeking-I-T-next_back \
        iter-sources-impl-Iterator-for-Successors-T-F-next \
        iter-iterator-Iterator-{count,all,cmp,max} iter-traits-DoubleEndedIterator-rfold
}

check_dangling() {
    local source=std/tests/dangling/src/main.rt first='fn one_element'
    local reads="Drop for Part<'a> { fn drop(&mut self) { println!(\"{self:?}\"); } } $first"

    edit $source "$first" "impl<'a> $reads"
    fails std/tests/dangling 'a drop that reads what has been dropped' 'dropped while it is borrowed'

    edit $source "$first" "unsafe impl<#[may_dangle] 'a> $reads"
    fails std/tests/dangling "the same, claiming that it doesn't" impl-Drop-for-Part-a-drop 'uses a lifetime which it marks'
}

check_exit_status() {
    local source=std/tests/exit_status/src/main.rt

    edit $source 'result ≡ 3 }' 'result ≡ 4 }'
    fails std/tests/exit_status 'claiming another status' main

    edit $source 'cond is_ok 0 1' '0'
    fails std/tests/exit_status 'claiming success for an error' reported
}

check_vectors() {
    local editing=alloc/src/vec/editing.rt

    edit $editing '.last_mut().unwrap()' '.first_mut().unwrap()'
    edit $editing 'self.remove_at(index)' 'self.remove_at(0)'
    edit $editing 'self.replace(index, last)' 'let carried = self.replace(index, last); self.replace(index, carried)'
    edit $editing 'move_tail(self, start, &mut rest)' 'move_tail(self, len, &mut rest)'
    edit $editing 'move_tail(other, 0, self)' 'move_tail(self, 0, other)'
    edit alloc/src/vec/removing.rt 'let is_kept = keep(gap.first());' 'let is_kept = !keep(gap.first());'
    edit $editing 'self.push(make());' 'make(); self.push(make());'
    edit alloc/src/vec.rt 'copy.extend_from_slice(elements);' ''
    edit alloc/src/vec.rt '  from_array(array)' '  let mut it = from_array(array); it.deref_mut().reverse(); it'
    edit alloc/src/vec/bounds.rt 'checked_index(self, index)' 'checked_index(self, usize::MAX)'
    edit alloc/src/vec/bounds.rt 'checked_index_mut(self, index)' 'checked_index_mut(self, usize::MAX)'
    edit alloc/src/vec/growing.rt 'checked_mul(N)' 'checked_sub(N)'
    edit alloc/src/vec/replacing.rt 'extract_first(&mut self.gap, &mut self.is_chosen)' 'Some(extract_first(&mut self.gap, &mut self.is_chosen).unwrap())'
    edit alloc/src/lang/rust.rt 'self.dedup_by(|later, earlier| T' 'self.first().unwrap(); self.dedup_by(|later, earlier| T'
    edit alloc/src/vec/removing.rt 'T::eq(gap.first(), gap.last_kept())' 'T::eq(gap.first(), gap.first())'
    edit alloc/src/vec/growing.rt 'extended_within(all, start, end)' 'extended_within(all, start - start, end)'
    edit alloc/src/vec/drain.rt 'self.gap.drop_middle();' ''
    edit alloc/src/vec/extending.rt 'elements.push(C::element_of(item))' 'elements.insert(0, C::element_of(item))'
    edit alloc/src/vec/removing.rt '{ self.pop() } else { None }' '{ None } else { self.pop() }'
    edit $editing 'additional <= capacity - len' 'additional <= capacity'
    edit alloc/src/vec/growing.rt 'self.set_capacity(needed)' 'self.set_capacity(len)'
    edit alloc/src/vec/copying.rt 'self.resize(len, value);' 'self.truncate(len);'
    edit alloc/src/vec/growing.rt 'self.as_mut_slice(), index)' 'self.as_mut_slice(), 0)'
    edit alloc/src/vec/raw_parts.rt '(*header).len = len' '(*header).len = 0'
    edit alloc/src/vec/raw_parts.rt 'capacity, len }' 'capacity: len, len }'
    refuses alloc vec-impl-From-{a-T,T-N}-for-Vec-T-from \
        vec-raw_parts-impl-Vec-T-{A-set_len,from_raw_parts}-by_hand \
        vec-editing-impl-Vec-T-A-try_reserve vec-growing-impl-Vec-T-A-{insert_mut,try_reserve_exact} \
        vec-copying-impl-Vec-T-resize_with_copies \
        vec-removing-{deduped,retained-loose-preserved} vec-growing-impl-Vec-T-A-extend_from_within-closure-1-FnOnce-call_once \
        vec-removing-impl-Vec-T-A-pop_if vec-drain-impl-Drop-for-Drain-a-T-drop \
        vec-extending-extended{,-loop-items-preserved} \
        vec-editing-impl-Vec-T-A-{push_mut-returns{,-clause-writes_back},remove,swap_remove-returns{,-clause-rest}} \
        vec-editing-impl-Vec-T-A-{split_off,append} \
        vec-bounds-impl-{Index-usize-for-Vec-T-index,IndexMut-usize-for-Vec-T-index_mut} vec-growing-impl-Vec-T-N-into_flattened \
        vec-replacing-impl-Iterator-for-ExtractIf-a-T-F-next lang-rust-impl-Vec-T-A-dedup \
        vec-editing-impl-Vec-T-A-resize_with-loop-missing-preserved
}

# Two threads could then share a cell. The answer is adapted, so that only the missing `T: Sync` fails.
check_sending() {
    edit std/src/sync/arc.rt '<T: Send + Sync> Send for Arc' '<T: Send> Send for Arc'
    edit std/proofs/Concurrency/Threads.antt '(λ is_send is_sync. arc_owns is_send is_sync' '(λ is_send. arc_owns is_send (hlevel by_shape)'
    if build_crate std 2> "$work/errors"; then
        echo "std proves, and shouldn't"
        return 1
    fi

    [[ $(refused) == *sync-arc-Arc-threads-by_hand* ]] && grep -q 'nothing proves.*IsSync' "$work/errors" ||
        { cat "$work/errors"; return 1; }
    echo 'std fails:  sending an Arc of a type that is only Send'
    restore
}

check_waits() {
    edit std/src/sync/once_lock.rt $'        }\n        self.wait()' $'        }\n        self.get().unwrap()'
    edit std/src/sync/once_lock.rt $'        result\n' $'        core::assert!(result.is_ok());\n        result\n'
    edit std/src/thread/scoped/handle.rt 'joiner: Some(child)' 'joiner: None'
    edit std/src/thread/orphans.rt 'let _ = cell.set(joiner);' 'cell.set(joiner).ok().unwrap();'
    refuses std sync-once_lock-impl-OnceLock-T-{set,2-initialize} \
        thread-scoped-handle-impl-ScopedJoinHandle-env-T-started thread-orphans-impl-Held-T-release
}

check_strs() {
    local ascii=core/src/char/ascii.rt search=core/src/str/search.rt

    edit $ascii "is_within(b'0', b'9', *self)" "is_within(b'0', b'8', *self)"
    edit core/src/char.rt 'if radix > 10 {' 'if radix > 11 {'
    edit core/src/str/index.rt 'Some(text.cut_at(self.start).1)' 'Some(text.cut_at(self.start).0)'
    edit core/src/str/edges.rt 'found -= 1;' 'found = 0;'
    edit core/src/str/pattern.rt 'len_if(first == *self, first)' 'len_if(first >= *self, first)'
    edit $search '(&mut pattern, 0)?.before.len()' '(&mut pattern, 1)?.before.len()'
    edit $search 'Some(self.cut_back(pattern.suffix_len(self)?).0)' 'Some(self.cut(pattern.suffix_len(self)?).1)'
    edit $search 'self.trim_start().trim_end()' 'self.trim_start()'
    refuses core char-ascii-impl-u8-is_ascii_digit char-impl-char-to_digit \
        str-index-impl-SliceIndex-a-str-for-RangeFrom-usize-get str-edges-impl-RefStr-a-floor_char_boundary \
        str-pattern-impl-Pattern-for-char-prefix_len str-search-impl-RefStr-a-{find,strip_suffix,trim}
}

check_strings() {
    local string=std/src/string.rt

    edit $string 'replace_between(position, position, text)' 'replace_between(position, position, "")'
    edit $string 'replace_between(position, end, "")' 'replace_between(end, end, "")'
    edit $string 'owned.push_str(text);' ''
    edit std/src/string/from_str.rt 'self.as_bytes(), count)' 'self.as_bytes(), count / 2)'
    edit std/src/string/from_str.rt 'as_bytes().to_ascii_lowercase()' 'as_bytes().to_ascii_uppercase()'
    edit std/src/string/drain.rt 'self.unread.end -= last.len_utf8();' 'last.len_utf8(); self.unread.end -= 1;'
    edit std/src/string/splicing.rt 'if keep(character) {' "if keep('a') {"
    edit std/src/shared.rt '$Pointer::new(BoxStr::from(text))' '$Pointer::new(BoxStr::from(""))'
    edit std/src/borrow/cow.rt 'Cow::Borrowed(text.as_str())' 'Cow::Borrowed("")'
    edit std/src/slice/copies.rt 'all.push(T::clone(element))' '{}'
