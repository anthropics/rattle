# heap

An allocator with a heap for each thread, from which any thread may free. Read `src/` from `lib.rt` through `local.rt`, `recent.rt`, `run.rt`, `lent.rt`, `abandoned.rt`, `segment.rt`, `page.rt` and `vacant.rt`, and then `specs/`. `Heap`, in `alloc.rt`, is the `Allocator`, and maps pages for a block that is too large for those.

## Big ideas

- **The right to free a block is opaque.** `may_free` owns the rest of the block and a share of its page's and segment's headers, under the name of a private type. So only `allocate` makes one, for one address, size and alignment.
- **A free from another thread doesn't wait for the owner.** It swaps the head of the page's list, and then writes its link. The page's owner may spin until then, which counts as waiting for a lock at level 0. So may a free that goes on to look at an abandoned segment.
- **A thread keeps a few of the blocks that would be slow to free.** These are up to 8 of each size up to 1 KiB, from full pages and other heaps' pages, which still count them as used. It reuses them when a page runs out. So replacing a few blocks in full pages takes no atomic operation. A ninth free gives them all back, and the thread keeps no more of that size until its pages run short.
- **A growing heap looks for pages that other threads have emptied.** It does so after 8 new pages, and one more for every 4 pages in its bins.
- **The heaps learn how many empty segments to keep.** They share these, keep one more each time that a segment is needed after one was given up, and give up those that then go unused.
- **A heap that fills its segments gets huge pages.** A segment is as large as one, and `map_pages` asks for huge pages if a size is exactly that. A segment's last 16 bytes are unused, so leaving them out declines. A heap declines for its first segments of small pages, two if it is the first or second heap, and four if it is a later one.
- **A few large blocks of many sizes share a segment.** For blocks over 8 KiB, a size's first page is a medium one, a quarter of a segment. Later pages are whole segments, which decline huge pages. A medium page that has filled is used again only once it is empty, another thread has freed to it, or the heap trims. So is a first page that was lent empty. Only the first two heaps ask for huge pages for medium ones, once they have four segments of small pages. That may cost them 10 MiB each.
- **New pages are zeros.** A page knows whether its unused end is still as the host gave it. A zeroed block over 8 KiB is cut from there without being written, unless a freed one is ready.
- **When a thread ends, its segments with live blocks stay behind and lend their pages.** Each waits on one of 4,096 stacks, which its address tells. Marks say what a stack has: room for a size, a free page, a page that was emptied or handed back. A heap that needs a page is lent one, and hands it back once it is empty or the thread ends. It keeps some empty ones for reuse. Ending is `ENDING`'s destructor, and `allocate`, `deallocate` and `trim` need `ENDING` alive.
- **Larger blocks that stay gather in few pages.** Above 8 KiB, room that only frees made is lent after room that a heap gave up, so new blocks don't pin a table that is being dropped.
- **A page names its heap.** A heap that reads its own id there has the page in a queue. That word, and the list that other threads free to, last from the page's start until it is empty again.
- **A page with no heap counts the blocks that are out,** in the word that heads its list. The free that brings the count to 0 frees the page without reading its links, and unmaps the segment if that was its last page. Neighboring small frees go as one.
- **A call uses its thread's heap in place.** Its proof holds the thread's key for stage 0 meanwhile, so nothing that it calls can reach the heap. No thread local has that stage.
- **`Heap` is the allocator for any size.** A small block is resized where it is, if its bin's size allows and half of it isn't left over. A larger block has pages of its own, in a mapping of a multiple of 512 KiB, and is copied to a smaller one if it shrinks to under a quarter of that. Otherwise it keeps all of its pages. Freed ones of up to 64 MiB stay resident for reuse, at most 880 MiB, or 415 if none had shrunk or taken extra room, until the host refuses memory.

## Limits

- When the host refuses a new segment, a heap trims and tries once more. Then it gives null. A refused large block, as from `try_reserve`, trims too. It never aborts for lack of memory.
- In a thread's heap, a size and its alignment add up to at most 256 KiB.
