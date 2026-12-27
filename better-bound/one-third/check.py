#!/usr/bin/env python3
"""Finite data and rules of ONE-THIRD-RU.md.

    python3 check.py            data of Lemmas 3.1 and 5.1, short tests
    python3 check.py --long     another test: a full word on 2432 pseudolines
                                (about a minute, several GB of memory)

Only the first two checks (base, cover) are used in the proof. The others
execute the rules of the text on actual words. Needs Python >= 3.10.
"""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
# Section 3. Letter i reverses positions i, i+1; i* reverses i, i+1, i+2.
M = '1 3 2 3 1 4 0 7 9 8 9 7 10 6 5 3* 1* 0 3 2 4 6* 8* 10 7 8 6'
PRICE = 140             # both edges, 60 wires
# Lemma 3.1: the bundles as permutations, even and odd.
PI = tuple(tuple(map(int, x.split())) for x in (
    '12 21 4 6 7 5 15 16 17 1 2 3 0 9 24 10 11 23 25 26 13 27 18 19 20 14 22 28 29 8',
    '7 12 1 4 2 0 5 6 3 13 14 16 8 9 10 17 11 25 26 28 29 27 18 19 22 23 20 21 24 15',
))


class Word:
    """A word with all its vertices. No pair may meet twice."""
    def __init__(self, n):
        self.n = n
        self.p = list(range(n))
        self.met = bytearray(n*n)
        self.pairs = 0
        self.groups = []                    # wires of every vertex
        self.next = []                      # {wire: next vertex on it}
        self.last = [None]*n

    def put(self, i, k=2):
        g = self.p[i:i+k]
        assert i >= 0 and len(g) == k
        for x, y in combinations(g, 2):
            t = x*self.n+y if x < y else y*self.n+x
            assert not self.met[t], 'a pair meets twice'
            self.met[t] = 1
            self.pairs += 1
        v = len(self.groups)
        for x in g:
            if self.last[x] is not None:
                self.next[self.last[x]][x] = v
            self.last[x] = v
        self.groups.append(g)
        self.next.append({})
        self.p[i:i+k] = g[::-1]

    def K(self, h):
        for i in (h, h-1, h+1):
            self.put(i)

    def ready(self, start, stop):
        return all(self.last[x] == self.last[y] is not None
                   and len(self.groups[self.last[x]]) == 2
                   for x, y in zip(self.p[start:stop:2], self.p[start+1:stop:2]))

    def order(self, start, target):
        """Sort a segment to the given order by adjacent exchanges."""
        for i, x in enumerate(target, start):
            for j in range(self.p.index(x, i, start+len(target))-1, i-1, -1):
                self.put(j)

    def triangles(self):
        count = 0
        for v, step in enumerate(self.next):
            # v is the first vertex: v -> a on x, v -> b on y, a -> b or b -> a
            for (x, a), (y, b) in combinations(step.items(), 2):
                if a == b:
                    continue
                if a > b:
                    a, b = b, a
                count += b in self.next[a].values()
        return count

    def price(self):
        return 2*self.pairs-3*self.triangles()


# Section 3: the two edges at q = 30 -------------------------------------------

def edge(m, side, opening):
    """side 0 is F, side 1 is H; extra wires m, m+1."""
    w = Word(m+2)
    for t in range(0, m, 12):
        if (t % 60 < 36) != bool(side):
            for x in M.split():
                w.put(t+int(x.strip('*')), 2+x.endswith('*'))
        else:
            for i in range(t, t+12, 2):
                w.put(i)
    assert w.ready(0, m)
    for h in range(5, m-1, 6):
        w.K(h)
    if side:
        w.put(m)
    for i in reversed(range(m)):
        w.put(i)
    for i in range(4, m-3, 2):
        w.put(i)
    for t in range(66+30*side, m-60, 60):
        assert w.ready(t, t+60)
        for h in opening[side]:
            assert 0 <= h <= 56 and h % 2 == 0
            w.K(t+h+1)
        assert w.ready(t, t+60)
    return w


def ranks(f, h, wires):
    """Order of a list on F, positions counted in the reversed order on H."""
    back = sorted(wires, key=h.p.index, reverse=True)
    return [back.index(x) for x in wires]


def base():
    opening = [list(map(int, r.split()))
               for r in (HERE/'opening.txt').read_text().splitlines()]
    data, prices = set(), []
    for m in (480, 540, 600):
        f, h = edge(m, 0, opening), edge(m, 1, opening)
        assert not any(a & b for a, b in zip(f.met, h.met))
        prices.append(f.price()+h.price())
        for w in (f, h):
            # A pair of old wires which has met differs by less than 120.
            assert all(y-x < 120 for x in range(m) for y in range(x+1, m)
                       if w.met[x*w.n+y])
        for t in range(126, m-120, 60):
            x1, x0 = f.p[t:t+60:2], f.p[t+1:t+60:2]
            assert set(x0) == set(h.p[t-30:t+30:2])
            assert set(x1) == set(h.p[t+31:t+90:2])
            assert [x+60 for x in f.p[t:t+60]] == f.p[t+60:t+120]
            data.add((tuple(ranks(f, h, x0)), tuple(ranks(f, h, x1))))
    assert len(data) == 1
    assert prices[2]-prices[1] == prices[1]-prices[0] == PRICE
    p0, p1 = data.pop()
    assert (p0, p1) == PI
    print('base: price', PRICE, 'on 60 wires')
    for p in (p0, p1):
        print('  ', *p, '| free pairs', sum(x > y for x, y in combinations(p, 2)))
    return opening, p0, p1


def path(p):
    """Exchange the leftmost descent until the permutation is sorted."""
    p = list(p)
    res = []
    while any(x > y for x, y in zip(p, p[1:])):
        i = next(i for i in range(len(p)-1) if p[i] > p[i+1])
        p[i], p[i+1] = p[i+1], p[i]
        res.append(i)
    return res


# Section 5: the fractional cover ------------------------------------------------

def cover(p0, p1):
    paths = [path(p0), path(p1)]
    lengths = [len(p) for p in paths]
    assert lengths == [134, 93]
    rows = '0', '1'
    for _ in range(2):
        rows = rows[1]+rows[0]*2, rows[1]*2+rows[0]
    assert rows == ('110100100', '110110100')
    classes = [(r, int(x)) for r in range(9)
               for x in sorted({rows[0][r], rows[1][r]}, reverse=True)]
    assert len(classes) == 10
    demand = Counter()
    for x, (r, kind) in enumerate(classes):
        for i in paths[kind]:
            demand[x, i] += 1 if r == 4 else 2                      # 18 mu
    head, *lines = (HERE/'cover.txt').read_text().splitlines()
    den, supply = int(head), Counter()
    assert den > 0
    for line in lines:
        x, i, y, j, z, h, t, weight = map(int, line.split())
        rx, ry, rz = (classes[u][0] for u in (x, y, z))
        assert weight > 0 and t in (0, 2) and (rx, ry, rz).count(4) <= 1
        assert (30*rx+i+30*ry+j+t-30*rz-h) % 270 == 0
        for slot in ((x, i), (y, j), (z, h)):
            assert slot in demand
            supply[slot] += weight
    assert supply == Counter({k: den*v for k, v in demand.items()})
    print(f'cover: {len(lines)} triples, {sum(demand.values())} exchanges covered')


# Section 2: lattices with modified cells ---------------------------------------

def cell(w, pos, free=None, target=None):
    """G_30 at pos; one free square (i, j, t), or any order inside the blocks."""
    if target is not None:
        b, c, low, high = target
        goal = [x for k in range(30) for x in (low[k], c[k])]
        goal += [x for k in range(30) for x in (b[k], high[k])]
        w.order(pos, goal)
        for i in range(pos, pos+120, 2):
            w.put(i)
        return
    todo = [(i, j) for j in range(30) for i in reversed(range(30))]
    if free:
        a, b, t = free
        square = {(i, j) for i in (a, a+1) for j in (b, b+1)}
        first = [x for x in todo if x[0] >= a and x[1] <= b+1 and x not in square]
        for i, j in first:
            w.K(pos+2*(i+j)+1)
        for h in ((5, 3, 1, 3, 5) if t else (1, 3, 5, 3, 1)):
            w.K(pos+2*(a+b)+h)
        done = square.union(first)
        todo = [x for x in todo if x not in done]
    for i, j in todo:
        w.K(pos+2*(i+j)+1)


def lattice(w, pos, q, free={}, target=lambda x: x, paid=()):
    s = q//30
    for J in range(s):
        for I in reversed(range(s)):
            at = pos+60*(I+J)
            if (I, J) in paid:
                low, b = w.p[at:at+60:2], w.p[at+1:at+60:2]
                c, high = w.p[at+60:at+120:2], w.p[at+61:at+120:2]
                todo = paid[I, J]
                cell(w, at, target=[target(x) if name in todo else x for name, x in
                                    (('b', b), ('c', c), ('low', low), ('high', high))])
            else:
                cell(w, at, free.get((I, J)))


# Section 4: tripling on wires ---------------------------------------------------

def descent(block, where):
    """Next exchange of a block: leftmost pair in the same order on F and H."""
    return next((i for i in range(29) if where[block[i]] < where[block[i+1]]), None)


def triple(f, h, q, start, stop, origin, mode, rng):
    """One tripling of all full groups between start and stop.

    mode: 'plain'; 'start' - random stages, 'finish' - all blocks sorted, both
    in cells of Section 6; 'free' - free squares in the first command.
    """
    s = q//30
    where = {x: i for i, x in enumerate(h.p)}
    seed, squares, paid_cells = rng.random(), 0, 0

    def groups(shift):
        t = origin+shift-6*q*((origin+shift-start)//(6*q))
        return range(t, stop-6*q+1, 6*q)

    for t in groups(0):
        assert f.ready(t, t+6*q)
        local = Random(seed)                        # the same in every group

        def advance(block):
            block = list(block)
            steps = local.randrange(60) if mode == 'start' else 10**9
            while steps and (i := descent(block, where)) is not None:
                block[i], block[i+1] = block[i+1], block[i]
                steps -= 1
            return block

        paid = [{}, {}]
        free = {}
        if mode in ('start', 'finish'):
            for z in range(s):
                for k, key, name in ((0, (z, 0), 'b'), (0, (0, z), 'c'),
                                     (0, (z, 0), 'low'), (0, (s-1, z), 'high'),
                                     (1, (0, z), 'c'), (1, (s-1, z), 'high')):
                    paid[k].setdefault(key, set()).add(name)
        if mode == 'free':
            row = [f.p[t+i:t+i+2*q:2] for i in (0, 1, 2*q, 2*q+1)]     # a b c d
            blocks = [[r[30*z:30*z+30] for z in range(s)] for r in row]
            diagonal = [descent(x, where) for x in blocks[0]+blocks[3]]
            diagonal = [None if i is None else blk for blk, i in
                        zip(blocks[0]+blocks[3], diagonal)]
            used = set()
            cells = [(I, J) for I in range(s) for J in range(s)]
            local.shuffle(cells)
            for I, J in cells:
                i, j = descent(blocks[1][I], where), descent(blocks[2][J], where)
                if i is None or j is None or used & {('b', I), ('c', J)}:
                    continue
                for tt in (0, 2):
                    e, x = divmod(i+j+tt, 30)
                    blk = diagonal[I+J+e] if I+J+e < 2*s else None
                    if (blk and x < 29 and where[blk[x]] < where[blk[x+1]]
                            and ('L', I+J+e) not in used):
                        free[I, J] = i, j, tt
                        used |= {('b', I), ('c', J), ('L', I+J+e)}
                        break
        lattice(f, t, q, free, advance, paid[0])
        lattice(f, t+2*q, q, {}, advance, paid[1])
        assert f.ready(t, t+6*q)
        squares, paid_cells = len(free), len(paid[0])+len(paid[1])
    for t in groups(3*q):
        lattice(h, t, q)
        lattice(h, t+2*q, q)
        assert h.ready(t, t+6*q)
    return squares, paid_cells


# Section 7: source, restriction, gluing -----------------------------------------

def source(t):
    """N = 3^t wires: commands r > 0 (K at 2r) and one 0, after the pairing."""
    m, word = 1, [0]
    for _ in range(t-1):
        side = [x+3*g for g in range(m) for x in (2, 3)]
        inner = []
        for r in word:
            inner += [1, 2, 1, 0, 3, 2, 1] if r == 0 else \
                [1+3*r+i-j for i in range(3) for j in range(3)]
        m, word = 3*m+1, side+inner+side
    w = Word(2*m+1)
    for i in range(1, 2*m, 2):
        w.put(i)
    for r in word:
        if r:
            w.K(2*r)
        else:
            w.put(0)
            w.put(1)
    n = 2*m+1
    assert w.p == list(range(n))[::-1] and w.pairs == n*(n-1)//2 and word.count(0) == 1
    return word


def restrict(w, keep):
    """Events (position, size) of the diagram on the wires in keep."""
    rank = {x: i for i, x in enumerate(sorted(keep))}
    order, events = list(range(len(keep))), []
    place = list(range(len(keep)))
    for g in w.groups:
        g = [rank[x] for x in g if x in rank]
        if len(g) > 1:
            i = place[g[0]]
            assert order[i:i+len(g)] == g
            order[i:i+len(g)] = g[::-1]
            for j in range(i, i+len(g)):
                place[order[j]] = j
            events.append((i, len(g)))
    return events


def assemble(opening, modes, t, seed):
    """Full word on N*Q+2 wires, Q = 30*3^len(modes), N = 3^t."""
    rng = Random(seed)
    Q, N = 30*3**len(modes), 3**t
    m = 60*((6+(N+8)*Q)//60+3)
    f, h = edge(m, 0, opening), edge(m, 1, opening)
    origin = 126+60*(2*Q//60)
    q = 30
    for mode in modes:
        squares, paid = triple(f, h, q, 126, m-120, origin, mode, rng)
        print(f'  {q} -> {3*q}, {mode}: {squares} free squares, {paid} paid cells per group')
        q *= 3
    assert not any(a & b for a, b in zip(f.met, h.met))
    keep = f.p[origin:origin+2*Q:2]+f.p[origin+2*Q:origin+(N+1)*Q]
    where = {x: i for i, x in enumerate(h.p)}
    for k in range(N):
        x = keep[:Q] if k == 0 else keep[Q+(k-1)//2*2*Q:][k % 2:2*Q:2]
        assert all(where[a] > where[b] for a, b in zip(x, x[1:])), 'not sorted'
    keep = set(keep) | {m, m+1}
    n = N*Q+2
    assert len(keep) == n
    left, right = restrict(f, keep), restrict(h, keep)
    del f, h
    w = Word(n)
    for i, k in left:
        w.put(i, k)
    for r in source(t):
        if r:
            pos = 1+Q*(2*r-1)
            for j in range(Q):
                for i in reversed(range(Q)):
                    w.K(pos+2*(i+j)+1)
        else:
            x, b, c = w.p[1:1+Q], w.p[1+Q:1+3*Q:2], w.p[2+Q:1+3*Q:2]
            w.order(1, b+[y for pair in zip(x, c) for y in pair])
            for i in range(1+Q, 1+3*Q, 2):
                w.put(i)
    last = {}
    for k, (i, size) in enumerate(right):
        for j in range(i, i+size):
            last[j] = k
    drop = {last[j] for j in range(1, 1+(N-1)*Q)}
    assert all(right[last[j]] == (j, 2) for j in range(1, 1+(N-1)*Q, 2))
    for k in reversed(range(len(right))):
        if k not in drop:
            i, size = right[k]
            w.put(n-i-size, size)
    assert w.p == list(range(n))[::-1] and w.pairs == n*(n-1)//2
    a3 = w.triangles()
    waste = n*(n-2)-3*a3
    assert waste == w.price()-n and 3*waste >= n+2
    print(f'  n = {n}: every pair meets once, a3 = {a3}, w = {waste}')


def prices(opening):
    """A free tripling multiplies the price of a period by 3."""
    def period(modes, size):
        res = []
        for m in (3*size+720, 4*size+720, 5*size+720):
            f, h = edge(m, 0, opening), edge(m, 1, opening)
            q, rng = 30, Random(5)
            for mode in modes:
                squares, _ = triple(f, h, q, 126, m-120, 126+size, mode, rng)
                q *= 3
            res.append(f.price()+h.price())
        assert res[2]-res[1] == res[1]-res[0]
        return res[1]-res[0], squares

    for mode in ('plain', 'free'):
        price, squares = period([mode], 180)
        assert price == 3*PRICE
        print(f'30 -> 90, {mode}: {squares} free squares, price {price} on 180 wires')
    old, _ = period(['start'], 180)
    new, squares = period(['start', 'free'], 540)
    assert new == 3*old
    print(f'30 -> 90 -> 270, start and free: {squares} free squares, price {old} -> {new}')


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    args = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument('--long', action='store_true')
    args = args.parse_args()
    opening, p0, p1 = base()
    if args.long:
        return assemble(opening, ['start', 'free', 'finish'], 1, 1)
    cover(p0, p1)
    for t in range(1, 6):
        source(t)
    print('source: N = 3, 9, 27, 81, 243')
    prices(opening)
    assemble(opening, ['finish'], 2, 1)


if __name__ == '__main__':
    main()
