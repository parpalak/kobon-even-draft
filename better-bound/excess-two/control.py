"""Positive control: the words with a3 = 501 at n = 40 and a3 = 555 at n = 42.

    python3 control.py [--n 40|42]

The placement of the word (3 pairs and 11 braces for 40, 6 pairs and 3 braces
for 42, where 3w - n = 3) goes through the same patterns and the
same formula. The signs of all triples and all triangles are fixed to those of
the word. The formula must accept it, and reject it once any single triangle is
dropped.
"""
import argparse
from collections import defaultdict
import itertools
from pathlib import Path

from pysat.solvers import Solver

from formula import formula
from patterns import SIZES, canonical, expected, text

KIND = {(4, 6): 'A', (2, 2): 'F'}


def simulate(word, n):
    pos = list(range(n))
    cross = []
    for i, m in word:
        wires = pos[i:i + m]
        cross.append((i, i + m - 1, tuple(wires)))
        pos[i:i + m] = wires[::-1]
    return cross, pos


def faces(cross, n):
    """Bounded faces of the wiring diagram: gap k between two consecutive
    vertices whose position range covers both k and k+1."""
    res = []
    for k in range(n - 1):
        events = [c for c, (i, j, _) in enumerate(cross) if i <= k < j]
        for a, b in zip(events, events[1:]):
            vs = [a, b] + [c for c in range(a + 1, b)
                           if cross[c][1] == k or cross[c][0] == k + 1]
            res.append((k, a, b, vs))
    return res


def analyse(word, n):
    """Own seam computation: a3, profile of nontrivial boundary components."""
    cross, final = simulate(word, n)
    tri = {(k, a, b) for k, a, b, vs in faces(cross, n) if len(vs) == 3}
    path = defaultdict(list)
    pos = list(range(n))
    after = {}
    for c, (i, j, wires) in enumerate(cross):
        for w in wires:
            path[w].append(c)
        pos[i:j + 1] = list(wires[::-1])
        for p in range(i, j + 1):
            after[c, pos[p]] = p
    gapev = {k: [c for c, (i, j, _) in enumerate(cross) if i <= k < j] for k in range(n - 1)}

    def face_at(k, t0, t1):
        if not 0 <= k <= n - 2:
            return None
        prev = [e for e in gapev[k] if e <= t0]
        nxt = [e for e in gapev[k] if e >= t1]
        return (k, prev[-1], nxt[0]) if prev and nxt else None

    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        parent[find(a)] = find(b)

    segs, seam = [], set()
    for w in range(n):
        for c0, c1 in zip(path[w], path[w][1:]):
            p = after[c0, w]
            k = sum(f in tri for f in (face_at(p - 1, c0, c1), face_at(p, c0, c1)))
            segs.append((c0, c1, k))
            if k != 1:
                union(('v', c0), ('v', c1))
                seam.update((c0, c1))
    circ = {(p, 'L'): p for p in range(n)}
    circ.update({(w, 'R'): 2 * n - 1 - p for p, w in enumerate(final)})
    ends = {}
    for w in range(n):
        ends[w] = (circ[w, 'L'], circ[w, 'R'])
        union(('e', circ[w, 'L']), ('v', path[w][0]))
        union(('e', circ[w, 'R']), ('v', path[w][-1]))
        seam.update((path[w][0], path[w][-1]))
    comps = defaultdict(lambda: dict(u=0, d=0, V=set(), E=set()))
    for c0, c1, k in segs:
        if k != 1:
            comps[find(('v', c0))]['u' if k == 0 else 'd'] += 1
    for c in seam:
        comps[find(('v', c))]['V'].add(c)
    for e in circ.values():
        comps[find(('e', e))]['E'].add(e)
    mult = {c: len(x[2]) for c, x in enumerate(cross)}
    prof, internal = [], []
    for C in comps.values():
        t = sum(mult[c] == 3 for c in C['V'])
        Q = 2 * C['u'] - 2 * C['d'] + 6 * t
        C['Q'] = Q
        if not C['E']:
            internal.append(Q)
            continue
        R = set()
        for w, (x, y) in ends.items():
            lo, hi = sorted((x, y))
            if x in C['E'] or y in C['E'] or sum(lo < e < hi for e in C['E']) % 2:
                R.add(w)
        C['r'] = len(R)
        C['short'] = (len(C['V']) == 1 and C['u'] == C['d'] == 0
                      and mult[next(iter(C['V']))] == 2)
        if not C['short']:
            prof.append((Q, len(R)))
    off = sum(mult[c] == 3 and c not in seam for c in mult)
    w_ = n * (n - 2) - 3 * len(tri)
    assert sum(q for q, r in prof) + sum(internal) + 6 * off == 2 * w_   # A.(6.8)
    return dict(a3=len(tri), prof=sorted(prof), internal=internal, off=off,
                comps=list(comps.values()))


def resolutions(word):
    """All 2^t resolutions of triple crossings into three transpositions."""
    stars = [k for k, (i, m) in enumerate(word) if m == 3]
    for bits in itertools.product((0, 1), repeat=len(stars)):
        b = dict(zip(stars, bits))
        out = []
        for k, (i, m) in enumerate(word):
            if m == 2:
                out.append((i, 2))
            else:
                j = i + b[k]
                out += [(j, 2), (2 * i + 1 - j, 2), (j, 2)]
        yield out


def labelled(word, n, f):
    """Simple word, boundary map f. Signs of Section 6 and triangles."""
    cross, final = simulate(word, n)
    lab, forward = {}, {}
    for w in range(n):
        a, b = f(w), f(2 * n - 1 - final.index(w))
        assert (a - b) % (2 * n) == n
        lab[w], forward[w] = min(a, b), a < n
    order = defaultdict(list)
    for _, _, (x, y) in cross:
        order[x].append(lab[y])
        order[y].append(lab[x])
    rank = {}
    for w in range(n):
        seq = order[w] if forward[w] else order[w][::-1]
        rank[lab[w]] = {x: k for k, x in enumerate(seq)}
    sign = {}
    for a, b, c in itertools.combinations(range(n), 3):
        s = rank[a][b] < rank[a][c]
        assert (rank[b][a] < rank[b][c]) == s == (rank[c][a] < rank[c][b])
        sign[a, b, c] = s
    tris = set()
    for k, a, b, vs in faces(cross, n):
        if len(vs) == 3:
            ws = {x for v in vs for x in cross[v][2]}
            tris.add(tuple(sorted(lab[x] for x in ws)))
    return sign, tris


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--n', type=int, default=40, choices=(40, 42))
    N = parser.parse_args().n
    word = [(int(t.rstrip('*')), 3 if t.endswith('*') else 2)
            for t in (Path(__file__).parents[2]/'counterexamples'/f'{N}.txt').read_text().split()]
    info = analyse(word, N)
    assert info['a3'] == {40: 501, 42: 555}[N] and not info['internal'] and not info['off']
    parts = []
    for c in info['comps']:
        if c['short']:
            continue
        kind, ends = KIND[c['Q'], c['r']], c['E']
        start, = [a for a in ends if {(x-a) % (2*N) for x in ends} >= {0, SIZES[kind][1]-1}
                  and max((x-a) % (2*N) for x in ends) == SIZES[kind][1]-1]
        parts.append((kind, start))
    print(sorted(parts))
    target = canonical(N, tuple(parts))
    shift, = [a for _, a in parts
              if tuple(sorted((t, (x-a) % (2*N)) for t, x in parts)) == target]
    clauses, ids = formula([text(N, b) for b in sorted(set(expected(N, target, {})))])
    accepted, dropped = 0, 0
    with Solver(name='m22', bootstrap_with=clauses) as solver:
        for simple in resolutions(word):
            sign, triangles = labelled(simple, N, lambda x: (x-shift) % (2*N))

            def admitted(tris):
                fixed = []
                for key, s in sign.items():
                    t = key in tris
                    fixed += [ids['s', *key]*(1 if s else -1),
                              ids['t', *key]*(1 if t and s else -1),
                              ids['u', *key]*(1 if t and not s else -1)]
                return solver.solve(assumptions=fixed)

            if admitted(triangles):
                accepted += 1
                for x in sorted(triangles):
                    assert not admitted(triangles-{x}), x
                    dropped += 1
    assert accepted
    print('accepted resolutions', accepted, 'rejected with one triangle dropped', dropped)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
