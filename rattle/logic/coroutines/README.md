# Coroutines

A coroutine's body is proved from top to bottom, as any other body is. Each label is a place where that proof could also have started. So one theorem, `coroutine_implements`, gives the contracts of the functions that resume and drop it.

| File | What it has |
|---|---|
| `Types` | What a coroutine's type owns |
