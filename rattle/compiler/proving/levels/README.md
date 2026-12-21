# Levels in bodies

Headers say at which universe levels their types and bounds stand. This crate infers the levels in bodies, after type checking, which ignores them. It isn't trusted: AnTT checks each term that cites a level.

## Rules

1. **Each position has an unknown,** unless the source writes its level. That covers the types of variables, each call, and each witness.
2. **Types that meet have equal levels,** and a witness has those of the bound that it meets. No type is lifted to a higher level.
