#!/usr/bin/env python3
"""Computational part of EXCESS-TWO-RU.md and EXCESS-THREE-RU.md:
3w - n = 2 is impossible for n = 22 and 40, 3w - n = 3 for n = 24.

    python3 check.py                     n = 22: rows, patterns, stored refutations
    python3 check.py --n 24              the same for n = 24
    python3 check.py --n 40 --search     n = 40: find refutations, then check them
    python3 check.py --export DIR        also write DIMACS CNF and DRUP text files

Needs Python >= 3.10, a C++17 compiler (g++) and the package python-sat.
A solver is called only with --search. Otherwise MiniSat is used for unit
propagation alone. Refutations are kept in refutations/<n>/.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from formula import formula, pack, replay, unpack_proof
from patterns import SIZES, families, patterns, profiles, text
from windows import verify

HERE = Path(__file__).resolve().parent
# Patterns per formula at n = 40. Otherwise every family is a single formula.
CHUNK = {'I': 16, 'II': 16, 'III': 528, 'IV': 64}
# Q, |R|: graphs, windows, sets of rows in use.
ROWS = {(4, 6): (4, 4, 2), (6, 8): (0, 0, 0), (8, 10): (70, 18, 66),
        (6, 6): (425, 29, 11), (10, 12): (78, 26, 0)}


def check_rows(kinds):
    """Lemma 4.4 of EXCESS-TWO-RU.md, Lemmas 4.2 and 5.3 of EXCESS-THREE-RU.md.
    The tables of pairs and singles are checked as a by-product."""
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'maps'
        subprocess.run(['g++', '-std=c++17', '-O3', HERE/'maps.cpp', '-o', exe], check=True)
        for q, r in kinds:
            run = subprocess.run([exe, str(q), str(r)], text=True, capture_output=True, check=True)
            stats, names = verify(run.stdout.splitlines(), q, r)
            print(f'Q={q} |R|={r}: {stats["maps"]} graphs, {stats["window"]} windows, '
                  f'{len(names)} sets of rows', flush=True)
            assert (stats['maps'], stats['window'], len(names)) == ROWS[q, r]
            if r == 12:
                print('  excluded:', {k: stats[k] for k in ('antipode', 'tip', 'repeat', 'partner')})
                assert sum(stats.values()) == stats['maps']+2*stats['window']


def excess(n):
    return {4: 2, 6: 3}[n % 18]


def tasks(n):
    w = (n+excess(n))//3
    # (6,8) is excluded by Proposition 3.1 of STRICT-BOUND-RU.md, (10,12) by Section 4
    # of EXCESS-THREE-RU.md, see also check_rows().
    left = {p for p in profiles(n, w) if not {(6, 8), (10, 12)} & set(p)}
    assert left == {tuple(sorted(SIZES[t] for t in x)) for x in families(n).values()}
    result = {}
    for name, tiles in families(n).items():
        texts = [text(n, b) for b in patterns(n, tiles)]
        assert len(texts) == len(set(texts))
        size = CHUNK[name] if n == 40 else len(texts)
        parts = range(0, len(texts), size)
        print(f'n={n} {name}: {len(texts)} patterns, {len(parts)} formulas', flush=True)
        for i in parts:
            key = name if len(parts) == 1 else f'{name}-{i//size:02}'
            result[key] = texts[i:i+size]
    return result


def check(job):
    n, name, texts, search, export = job
    clauses, ids = formula(texts)
    path = HERE/'refutations'/str(n)/(name+'.rup.xz')
    if search:
        from pysat.solvers import Solver
        with Solver(name='g4', bootstrap_with=clauses, with_proof=True) as solver:
            assert not solver.solve(), name
            data = pack(solver.get_proof())
    else:
        data = path.read_bytes()
    steps = replay(clauses, unpack_proof(data, len(ids)))
    if search:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    if export:
        out = Path(export)
        out.mkdir(parents=True, exist_ok=True)
        with open(out/f'{n}-{name}.cnf', 'w') as f:
            f.write(f'p cnf {len(ids)} {len(clauses)}\n')
            f.writelines(' '.join(map(str, c))+' 0\n' for c in clauses)
        with open(out/f'{n}-{name}.drup', 'w') as f:
            f.writelines(' '.join(map(str, [*c, 0]))+'\n' for c in unpack_proof(data, len(ids)))
    info = dict(patterns=len(texts), input=sha256(''.join(texts).encode()).hexdigest(),
                variables=len(ids), clauses=len(clauses), steps=steps,
                sha256=sha256(data).hexdigest())
    print(f'n={n} {name}: refuted, {steps} steps', flush=True)
    return name, info


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--n', type=int, default=22, choices=(22, 24, 40))
    parser.add_argument('--search', action='store_true')
    parser.add_argument('--export', metavar='DIR')
    parser.add_argument('--jobs', type=int, default=1, help='for n = 40 about 1.5 GB each')
    args = parser.parse_args()
    summary = HERE/'refutations'/f'{args.n}.json'
    if not args.search and not summary.exists():
        parser.error(f'no stored refutations for n = {args.n}, use --search')
    check_rows([k for k in ROWS if args.n == 24 or k not in ((6, 6), (10, 12))])
    todo = tasks(args.n)
    with ProcessPoolExecutor(args.jobs, max_tasks_per_child=1) as pool:
        result = dict(pool.map(check, [(args.n, k, v, args.search, args.export)
                                       for k, v in todo.items()]))
    if args.search:
        summary.write_text(json.dumps(result, indent=2)+'\n')
    else:
        assert result == json.loads(summary.read_text())
    d = excess(args.n)
    a3 = (args.n*(3*args.n-7)-d)//9-1
    print(f'OK: {len(result)} formulas, {sum(x["steps"] for x in result.values())} steps. '
          f'3w - n = {d} is impossible, a3 <= {a3} at n = {args.n}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
