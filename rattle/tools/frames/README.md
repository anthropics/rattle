# Inlined frames

`perf` charges inlined code to its caller. This tool says which inlined function each instruction of an O3 build came from, and leaves the code as it is.

1. **Build the recording compiler.** It is the compiler with `hooks/` in place of `compiler/backend/hooks`, whose functions are empty.
2. **Build the program and its libraries with it, at O3.** It writes the same code as the usual compiler, and prints a record of each function. Keep its standard output.
3. **Run `frames`.** It prints a copy of the executable, with the records as DWARF after its end. It leaves out a function whose bytes aren't those recorded.
4. **Profile the copy.**

None of this is proved, so run every command below in a sandbox. That includes `report.sh`, and anything else that parses the copy, such as `perf report` or `tests/check.sh`.

In a copy of the checkout, this leaves the recording compiler as `build/rattle`:

```sh
rm -r compiler/backend/hooks && cp -r tools/frames/hooks compiler/backend
./bootstrap.sh PATH/TO/rattle &> log    # Its last stages print records.
```

Then, with `frames` from `//tools/frames/cli:frames`:

```sh
build/rattle build --unproved -O3 --output app .. > records
frames app records > app.frames && chmod +x app.frames
perf record --no-buildid ./app.frames
tools/frames/report.sh perf.data app.frames
