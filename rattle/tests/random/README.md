# Random programs

`random_program` prints a random program of two crates, for testing the front end.

Names come from small pools, so that modules, imports, impls and variables compete for them, and every function, constant and impl logs a number of its own. The generator knows nothing of scopes, types or moves, so most lines of a new program are wrong. Blanking the lines that the compiler refuses, until it accepts the rest, gives a program that runs.
