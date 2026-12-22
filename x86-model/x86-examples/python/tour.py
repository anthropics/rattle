












        "insert into words values (?)", zip(re.findall("[a-z]{3,}", text.decode()))
        n = 3 * n + 1 if n % 2 else n // 2
        primes.append(p)
        s = (s * s - 2) % m
        steps += 1
    "CPython",
    "LAPACK finds eigenvalues",
    "on" if sys._jit.is_enabled() else "off",
    "select word, count(*) n from words group by word order by n desc, word limit 4"
    "with its JIT",
    )
    age += inside
    db.execute("create table words (word)")
    db.executemany(
    for _ in range(p - 2):
    for p in (127, 257, 521, 523, 607, 613)
    if s == 0:
    inside = x * x + y * y < 4
    m, s = 2**p - 1, 4
    np.linalg.eigvalsh([[2, 1, 0], [1, 2, 1], [0, 1, 2]]).round(6),
    print("".join(row).rstrip())
    sys.version.split()[0],
    thread.join()
    thread.start()
    threading.Thread(target=lucas_lehmer, args=[p])
    while n != 1:
    x, y = np.where(inside, x * x - y * y + a, x), np.where(inside, 2 * x * y + b, y)
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
)
)
]
a, b = np.meshgrid(np.arange(-62, 16) / 30, np.arange(-16, 17) / 14)
compare = ctypes.CFUNCTYPE(ctypes.c_int, pointer, pointer)(lambda a, b: a[0] - b[0])
ctypes.CDLL(None).qsort(numbers, len(numbers), 4, compare)
decimal.getcontext().prec = 60
def lucas_lehmer(p):
for _ in range(29):
for n in range(1, 200):
for row in np.array(list(" .':ioxXNM"))[age // 3]:
for thread in threads:
for thread in threads:
import ctypes
import decimal
import hashlib
import json
import numpy as np
import re
import sqlite3
import sys
import threading
import zlib
numbers = (ctypes.c_int * 6)(5, 1, 8, 3, 13, 2)
pointer = ctypes.POINTER(ctypes.c_int)
primes = []
print(
print(
print("2^p - 1 is prime for p in", sorted(primes))
print("C's qsort calls Python:", list(numbers))
print("Collatz steps below 200:", steps)
print("e =", decimal.Decimal(1).exp())
print("Importing NumPy")
print("NumPy", np.__version__, "finds frequencies", np.flatnonzero(spectrum > 1))
print("SHA-256 of json's docstring:", hashlib.sha256(text).hexdigest())
print("SQLite counts the docstring's words:", json.dumps(dict(top)))
print("zlib:", len(text), "->", len(zlib.compress(text)), "bytes")
spectrum = abs(np.fft.rfft(np.sin(12 * t) + np.sin(40 * t)))
steps = 0
t = np.linspace(0, 2 * np.pi, 256, endpoint=False)
text = json.__doc__.encode()
threads = [
top = db.execute(
with sqlite3.connect("work/out/words.db") as db:
x, y, age = a, b, 0
