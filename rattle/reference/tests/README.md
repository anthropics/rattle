# The reference's tests

Run these after a change to the reference, the grammar or the library. A change to `core` alone can make the reference miscompile, and `../check.sh` doesn't see that.

```sh
RUN_UNDER=COMMAND reference/tests/run.sh
```
