
        miss.append(f + '/' + k)
    c[v] += 1
    f, g, a, k = l.rstrip('\n').split('\t')
    if v == 'CONVERT':
    p = l.rstrip('\n').split('\t')
    seen[(p[0].split('/')[0], p[2])] = p[3]
    v = seen.get((f, k), 'MUTANT NOT IN A PAIR')
    want[(f, k)] = a
# Copyright 2026 Anthropic PBC
# plantm.sh LABEL BIN N [VAR=VAL ...]: mutants of pairs that convert under LABEL (after score.sh LABEL): how many does the comparer see?
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
c = collections.Counter()
E
for (f, k), a in want.items():
for l in open(O + '/pairs-plantm-%s.tsv' % L, encoding='utf8'):
for l in open(O + '/plantm-list.tsv', encoding='utf8'):
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:?the folder that holds the sets}; O=$ROOT/mutants
import sys, os, collections
L=$1; B=$2; N=$3; shift 3
miss = []
mkdir -p "$O"
O, L = sys.argv[1:3]
open(O + '/plantm-missed-%s.txt' % L, 'w').write('\n'.join(miss) + '\n')
print('mutants by verdict', dict(c))
python3 "$H"/conv.py "$O" "$L" plantm | tail -n 4
python3 "$H"/mkconv.py "$O" "$L" plantm
python3 "$H"/plantm.py "$ROOT" "$L" "$O" "$N"
python3 "$H"/run.py "$O" plantm "$L" "$B" "$@"
python3 "$H"/run.py "$O" plantm.conv."$L" "$L" "$B" "$@"
python3 "$H"/verdicts.py "$O" "$L" plantm
python3 - "$O" "$L" <<'E'
seen = {}
set -u
want = {}
