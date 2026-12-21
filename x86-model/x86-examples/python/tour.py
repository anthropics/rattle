# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
import ctypes
import decimal
import hashlib
import json
import re
import sqlite3
import sys
import threading
import zlib

print(
    "CPython",
    sys.version.split()[0],
    "with its JIT",
    "on" if sys._jit.is_enabled() else "off",
)


def lucas_lehmer(p):
    m, s = 2**p - 1, 4
    for _ in range(p - 2):
        s = (s * s - 2) % m
    if s == 0:
        primes.append(p)


primes = []
threads = [
    threading.Thread(target=lucas_lehmer, args=[p])
    for p in (127, 257, 521, 523, 607, 613)
]
for thread in threads:
    thread.start()
for thread in threads:
    thread.join()
print("2^p - 1 is prime for p in", sorted(primes))

steps = 0
for n in range(1, 200):
    while n != 1:
        n = 3 * n + 1 if n % 2 else n // 2
        steps += 1
