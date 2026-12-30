#!/usr/bin/env python3
"""Computation of CLASSIFICATION-RU.md: all arrangements with 3w = n+4 for n = 32 (316 triangles) or n = 14 (54).

    python3 check.py --n 14 [--jobs J] [--sorter SORTER]           a test of all programs, about a minute
    python3 check.py --jobs 20 --out DIR [--sorter SORTER]         n = 32, hours; the same command continues a run

SORTER is built from https://github.com/parpalak/nonsimple-arrangements/commit/6f382849388e1815f2a1cc7762f1f738ec9e853a
It compares the E-classes of the words found with the published ones. Without it the words are only written to DIR/words.txt.
With --sets, only the requested sets are run. Records are shared with a full run,
but the output names are words-SETS.txt and summary-SETS.txt (e.g. summary-7-9.txt).
DIR/summary.txt does not depend on the computer; it is compared with ../data/summary-N.txt if that file exists.
The last lines say which comparisons were made. Exit code 0 means that the search is complete, all leaves are correct
and no comparison that was made failed.
Needs Python 3.9 and g++ with C++17.
"""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from multiprocessing import Pool
from multiprocessing.pool import ThreadPool
from pathlib import Path

import skeletons
import words

HERE = Path(__file__).resolve().parent
PUBLISHED = {32: HERE.parents[1]/'counterexamples'/'32.txt', 14: HERE.parent/'data'/'known-14.txt'}
FIRST = [10, 1, 8, 3, 2, 12]                                # the longest inputs first
PARTS = 32                                                  # the sweep for two rays is divided


def run(command, text=''):
    """Lines of the output and the numbers of the last line 'end A B'. An interrupted program has no such line."""
    out = subprocess.run(command, input=text, capture_output=True, text=True)
    lines = out.stdout.splitlines()
    if out.returncode or not lines or not lines[-1].startswith('end '):
        raise RuntimeError(f'{command}: exit code {out.returncode} {out.stderr}')
    return lines[:-1], *map(int, lines[-1].split()[1:])


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def sweep(task):
    command, charge, rays, part, parts = task
    lines, nodes, count = run([*command, str(charge), hex(rays), str(part), str(parts)])
    assert len(lines) == count
    return charge, rays, nodes, [[(tuple(map(int, v.split(':')[0].split(','))), int(v.split(':')[1]))
                                  for v in line.split()] for line in lines]


def search(task):
    command, key, text = task
    start = time.time(); leaves, nodes, count = run(command, text); assert len(leaves) == count
    return key, dict(input=digest(text), nodes=nodes, leaves=leaves, seconds=round(time.time()-start, 1))


def classes(sorter, files):
    """Number of E-classes in the union of files of words."""
    with tempfile.NamedTemporaryFile('w', suffix='.txt') as f:
        f.write(''.join(f') {w}\n' for p in files for w in Path(p).read_text().splitlines())); f.flush()
        result = subprocess.run([sorter, '-i', f.name, '--uniq', 'E', '-p', 'eid', ')', 'gens'],
                                capture_output=True, text=True, check=True)
        if 'skipped_invalid_input' in result.stderr:
            raise ValueError(result.stderr)
    return sum(')' in line for line in result.stdout.splitlines())


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--n', type=int, choices=(14, 32), default=32)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--out', help='directory for records, required for n = 32')
    p.add_argument('--sorter')
    p.add_argument('--sets', type=lambda s: set(map(int, s.split(','))), help='only these sets, for tests')
    a = p.parse_args(); n = a.n; triangles = (n*(3*n-7)-4)//9
    if n == 32 and not a.out:
        p.error('--out is required')
    if not __debug__:
        p.error('assertions are required')
    bags = {i: b for i, b in skeletons.sets(n).items() if all(q+3 < n for q, _ in b)}
    suffix = ''
    if a.sets:
        missing = a.sets - bags.keys()
        if missing:
            p.error(f'unavailable sets for n = {n}: {sorted(missing)}')
        bags = {i: b for i, b in bags.items() if i in a.sets}
        suffix = '-' + '-'.join(map(str, sorted(bags)))
    if a.jobs < 1:
        p.error('--jobs must be positive')
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(a.out).expanduser() if a.out else Path(tmp)/'out'; out.mkdir(parents=True, exist_ok=True)
        version = hashlib.sha256(b''.join((HERE/f).read_bytes() for f in ('rows.cpp', 'window.cpp', 'skeletons.py', 'check.py'))).hexdigest()
        version = f'n = {n}, {triangles} triangles, programs {version}\n'
        stamp = out/'version.txt'
        if stamp.exists() and stamp.read_text() != version:
            sys.exit(f'{out} was made for another n or by another version of the programs')
        if not stamp.exists() and (out/'records.jsonl').exists():
            sys.exit(f'{out} has records without version.txt')
        if not stamp.exists():
            stamp.write_text(version)
        for name in ('rows', 'window'):
            subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', HERE/f'{name}.cpp', '-o', f'{tmp}/{name}'], check=True)
        rows = [f'{tmp}/rows', str(n), str(triangles)]; start = time.time()

        with Pool(a.jobs) as pool:
            # Section 5: initial parts of the rows for the windows (10,12) and (12,14)
            long = sorted({q for b in bags.values() for q, r in b if q >= 10})
            tasks = [([f'{tmp}/window', str(n)], q, rays, i, parts) for q in long for j, rays in enumerate(skeletons.ray_sets(q+2))
                     for parts in [1 if j else PARTS] for i in range(parts)]
            fillings = {q: defaultdict(list) for q in long}; swept = dict.fromkeys(long, 0)
            for q, rays, nodes, found in pool.imap_unordered(sweep, tasks, 1):
                fillings[q][rays] += found; swept[q] += nodes
            for q in long:
                assert set(fillings[q]) == set(skeletons.ray_sets(q+2))
                for f in fillings[q].values():
                    f.sort(); assert all(x != y for x, y in zip(f, f[1:]))
                print(f'windows ({q},{q+2}): nodes {swept[q]}, fillings {sum(map(len, fillings[q].values()))}', flush=True)

            # Section 3: skeletons and inputs of the search
            inputs = {}; count = {}
            for i, bag in bags.items():
                S = [skeletons.skeleton(c) for c in skeletons.circles(n, bag)]; count[i] = len(S)
                charge = max(q for q, _ in bag)
                for j, sk in enumerate(S):
                    for k, x in enumerate(skeletons.filled(sk, charge, fillings[charge]) if charge in long else [sk]):
                        inputs[i, j, k] = skeletons.text(x)

            # Section 4: the search; finished inputs are kept in records.jsonl
            log = out/'records.jsonl'; records = {}
            if log.exists():
                text = log.read_bytes()
                whole = text[:text.rfind(b'\n')+1]
                if whole != text:
                    # Only the trailing incomplete record can be lost, even on a second interruption.
                    with log.open('r+b') as f:
                        f.truncate(len(whole))
                for line in whole.splitlines():
                    x = json.loads(line); key = tuple(x.pop('key')); assert key not in records
                    if key in inputs:
                        assert x['input'] == digest(inputs[key]), f'record {key} belongs to another input'
                        records[key] = x
                    else:
                        assert a.sets, f'unknown record {key}'
            order = sorted((k for k in inputs if k not in records), key=lambda k: FIRST.index(k[0]) if k[0] in FIRST else 99)
            print(f'skeletons {sum(count.values())}, inputs {len(inputs)}, finished before {len(records)}', flush=True)
            shown = time.time()
            with log.open('a') as f:
                for done, (key, x) in enumerate(pool.imap_unordered(search, ((rows, k, inputs[k]) for k in order), 1), 1):
                    records[key] = x; f.write(json.dumps(dict(key=key, **x))+'\n'); f.flush()
                    if time.time()-shown > 60:
                        shown = time.time(); print(f'{done} of {len(order)}, {shown-start:.0f} s', flush=True)

            # Section 6: leaves
            keys = sorted(records); assert keys == sorted(inputs)
            leaves = [(k, leaf) for k in keys for leaf in records[k]['leaves']]
            found = pool.starmap(words.verify, [(leaf, n, triangles, bags[k[0]]) for k, leaf in leaves])

        summary = 'set skeletons inputs nodes leaves sha256\n'
        for i in bags:
            part = [k for k in keys if k[0] == i]
            total = digest('\n'.join(json.dumps([k, inputs[k], records[k]['nodes'], records[k]['leaves']]) for k in part))
            summary += (f"{i} {count[i]} {len(part)} {sum(records[k]['nodes'] for k in part)} "
                        f"{sum(len(records[k]['leaves']) for k in part)} {total}\n")
        (out/f'summary{suffix}.txt').write_text(summary)
        (out/f'words{suffix}.txt').write_text(''.join(w+'\n' for w in found))
        print(summary+f'{len(found)} leaves, all are arrangements with {triangles} triangles; '
              f'{sum(x["seconds"] for x in records.values()):.0f} s in rows, {time.time()-start:.0f} s in all')
        print('search: complete for sets', ','.join(map(str, bags)))
        ok = True
        if a.sorter and not a.sets:
            with ThreadPool(3) as three:
                mine, theirs, both = three.starmap(classes, [(a.sorter, x) for x in (
                    [out/'words.txt'], [PUBLISHED[n]], [out/'words.txt', PUBLISHED[n]])])
            expected = {14: 44, 32: 248}[n]
            ok = mine == theirs == both == expected
            print(f'E-classes: found {mine}, published {theirs}, together {both}:', 'EQUAL' if ok else 'DIFFERENT')
        else:
            print('E-classes: not compared')
        reference = HERE.parent/'data'/f'summary-{n}.txt'
        if reference.exists() and not a.sets:
            same = reference.read_text() == summary; ok = ok and same
            print('summary:', 'equal to' if same else 'DIFFERS from', reference.name)
        else:
            print('summary: not compared')
    sys.exit(not ok)


if __name__ == '__main__':
    main()
