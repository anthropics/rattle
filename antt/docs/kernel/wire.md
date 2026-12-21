# The wire between an elaborator and the kernel

A caller of `antt-judge` sends one frame for what is to be admitted or judged, and gets one answer.

## The calls

```rust
impl Kernel {            // Send + Sync; one for a session; it holds Prim.Fiber, Prim.IsContr and Prim.Equiv
    pub fn open() -> Kernel;
    pub fn connect(&self) -> Door;      // Send; may outlive the borrow
}
impl Door {
    /// Runs on the caller's thread, and does not go below the address `floor` of its stack (0: no limit).
    /// `false`: the bytes are no frame, or `answer` holds the words `the kernel broke` or `the kernel has no room left`; the door is not used again. It never unwinds.
    pub fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool;
}
```
Doors exchange at the same time. What an answer has said yes to is seen by every frame that is sent after it. No door is in use while a `bind` is sent.

## Bytes

Numbers are unsigned LEB128. `text` is a length and UTF-8. `[x]` is a count, then that many x.

```
frame = steps bytes part…         the limits of each task in it: steps (2^64 − 1: none), and bytes of values
part  = 0 id text                 definition id is the built-in one of that name
      | 1 id def | 2 id data | 3 id record          check it and add it
      | 17 id def | 18 id data | 19 id record       add it on trust (scope and shape alone; it may be read when first needed)
      | 4 id nodes t              check t against the type of id, which has no body yet, and give it
      | 20 id nodes t             the same on trust
      | 8 id                      no body comes: from now on it is an axiom
      | 9 id nodes t              check t against the type of id, which was checked as a definition of kind 5, and is not among the reads; t names only what was added before id. Nothing stays
      | 5 nodes [id] [text] kind t t (t)            judge; the definitions to unfold first (a hint); level names
                                  kind 0: ty tm;  1: a b, as types;  2: a b ty.  Each side is typed first. Nothing stays
                                  kind 3: ty tm, with the reads of a definition of kind 5 and of part 9, and the cost of the dearer; no definitions to unfold first
      | 6 text id                 literals of the extension (nat, char, string) inhabit the one sort of data id
      | 7 text k id               its operation number k (antt-native's OPS) answers for definition id
def   = nodes [text] rank kind t (t)                level names; rank: a number up to 2^128, the higher unfolds first
        kind 0: type body;  1: type, an axiom;  2: type, sealed;  3: bound, a symbol;  4: type, with no body yet;
        5: the same, of what is to hold the body of a seal
data  = nodes [text] level tele [tele] [con]        level names, universe, parameters, each sort's indices, constructors
con   = [field] sort [t] [text] [t]                 fields, target sort and indices, dimensions, boundary as face, term, face, term…
field = 0 text t | 1 text tele sort [t]
record = nodes [text] level tele tele               level names, universe, parameters, fields
tele  = [text t]
nodes = [node]                    t: a node's number among them
