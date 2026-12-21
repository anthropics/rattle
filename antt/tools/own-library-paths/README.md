# own-library-paths

`own_library_paths.py` writes the paths of the `use` and `from` lines of AnTT's texts whole, so that each begins with a library's name.
In a file below its library's root, `from Top use T` becomes `from c.Top use T`, where `c` is the file's own library.
Its docstring lists its options.
It needs Python 3.8 or later, and no antt.

## Why

The rule is Rust's.
Under that rule a path's first name is looked up in the scope of the module that writes it: its `mod` children, what its `use` lines bring, its declarations.
After those come the libraries: the file's own, by its name, and the declared dependencies.

Until that rule was built (stage C of the decision), a first name that was no library's meant a module at the top of the file's own library, from whatever file.
Under the rule such a path is refused below the root, or means something nearer.
A whole path, `from c.Top use T`, is read alike before and after.
So the texts were rewritten first, in ordinary changes, and the change of rule broke nothing that was in the tree.
The tool stays for a project that still has texts of the old form. It changes `use` and `from` lines alone: a path in a TERM whose first name is both a library's and a `mod` child of the file, `store.X.s` beside `mod store`, meant the library before the rule and means the child under it, and the tool says nothing of it.

## How to run it

```
python3 tools/own-library-paths/own_library_paths.py --beside port/cubical cubical port/cubical/overrides .
python3 tools/own-library-paths/own_library_paths.py --check --beside port/cubical cubical port/cubical/overrides .
```

The first rewrites every text of every library under AnTT's folder.
The second changes nothing, prints each line that the first would change, and exits 1 if there is one; `devloop.sh` runs it.
A line that it prints is mended by the first command, or by hand as the line says.
For another project, name its folder in place of `.`: the tool goes by the `antt-project.json` files that it finds there.
Name the folder that holds the project file, not a library's own folder of texts.
A run that finds no folder of texts to look at exits 2, and so does one that is sent to a folder of texts that is not there.

A project file may mount a library of another tree, by `..` or through a link, as `port/seplogic` mounts `port/collections`.
The tool touches only what lies in the folders that it was given, links resolved.
Such a library's name counts as a library in reach, and its texts are not looked at.

`--beside` is for texts that lie in no library's folder and are read as modules of one.
`tools/agda2antt` splices the hand-written texts under `port/cubical/overrides` into modules of `cubical`, with their `use` lines.

`--project FILE` is for libraries that a program makes up, so that no `antt-project.json` lists them.
FILE has that file's form.
Its own folder counts as given, so the texts lie there or in a folder that is named as well.

## What it writes

For each `use` or `from` line the tool works out what the former rule answers, from the project file and the `mod` lines of the library's root:

| the path's first name | means | the tool |
| --- | --- | --- |
| the file's own library's name, or a declared dependency's | that library | leaves it |
| `Prim` | the prelude | leaves it |
| anything else, in the root, `src/Lib.antt` | a child of the root, which is in the root's scope | leaves it |
| a module at the top of the file's own library, below the root | that module | puts the library's name in front |
| anything else, below the root | nothing: AnTT refuses the line today | leaves it, and says so |

Behind `use package.` the next name is judged in the same way, in a root too: there it will be read among the libraries alone.

The last row is for texts that are meant to be refused, such as `from other.K use x` where `other` is a library that the file's own does not declare.
Under the new rule such a first name may come to mean a child of the file, or a name that another leaf brings, so a fixture for today's refusal may then be admitted.
A reserved word that stands alone and unescaped, `from in use T` or `from package.in use T`, is in that row too, whatever the root declares.
A module at a library's top that no `mod` line declares, because a plug-in states it, is named in the library's entry of a `--project` file: `"top-modules": ["proofs"]`.

The tool reads a text's header by the grammar of `docs/packaging.md` §1.1: marks, groups and lists over several lines, arguments, `as`, `syntax` leaves, escapes `«…»`, both kinds of comment.
