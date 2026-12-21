# call-twins

Twins, made by program, of right AnTT texts with a recursive call, and what holds two programs together over them. What they are for: `fixtures/calls/README.md`.

```
python3 tools/call-twins/twins.py OUT fixtures/surface/accept          # the twins, and OUT/MANIFEST.tsv
python3 tools/call-twins/table.py PATH/TO/antt before.tsv OUT           # a row a declaration: status, kinds, steps, hash, notes, panic, who asked, blanks left unsolved
python3 tools/call-twins/table.py PATH/TO/OTHER/antt after.tsv OUT
python3 tools/call-twins/compare.py before.tsv after.tsv                # what moved, by class; exit status 1 if a bar is broken
```
