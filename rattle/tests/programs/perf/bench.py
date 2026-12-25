#!/usr/bin/env python3
"""Run each benchmark N times through ./measure and summarize wall/CPU/RSS."""

import statistics
import subprocess
import sys


def run(cmd, n):
    rows = []
    for _ in range(n):
        out = subprocess.run(["./measure"] + cmd, capture_output=True, text=True, check=True)
        wall, user, sys_, rss, status, minflt, majflt = out.stdout.strip().splitlines()[-1].split()
        rows.append((float(wall), float(user), float(sys_), int(rss), int(status), int(minflt), int(majflt)))
    return rows


def summarize(name, rows):
    def med(key):
        return statistics.median([r[key] for r in rows])

    def lo(key):
        return min(r[key] for r in rows)

    print(
        f"{name:22s} "
        f"wall {med(0):7.1f} / {lo(0):7.1f} ms  "
        f"cpu {med(1) + med(2):7.1f} / {lo(1) + lo(2):7.1f} ms  "
        f"user {med(1):7.1f}  sys {med(2):6.1f}  "
        f"rss {int(med(3)):8d} / {lo(3):8d} KB  "
        f"minflt {int(med(5)):7d}  majflt {int(med(6)):4d}"
    )


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    cases = [
        ("rattle null", ["./bin/null"]),
        ("rust null (O3)", ["./rs/null_rs"]),
        ("rattle cpu (dev)", ["./bin/cpu"]),
        ("rattle cpu (O3)", ["./bin/cpu_o3"]),
        ("rust cpu (O3)", ["./rs/cpu_rs"]),
        ("rust cpu (O0)", ["./rs/cpu_rs_o0"]),
        ("rattle scan 1MiB", ["./bin/cpu2"]),
        ("rust scan 1MiB (O3)", ["./rs/cpu2_rs"]),
        ("rust scan 1MiB (O0)", ["./rs/cpu2_rs_o0"]),
        ("rattle mem (dev)", ["./bin/mem"]),
        ("rust mem (O3)", ["./rs/mem_rs"]),
    ]
    print(f"{'case':22s} {'wall med/min':>20s} {'cpu med/min':>20s} {'user':>8s} {'sys':>8s} {'rss med/min':>18s}")
    for name, cmd in cases:
        summarize(name, run(cmd, n))


if __name__ == "__main__":
    main()
