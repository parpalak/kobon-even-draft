"""Leaves of rows.cpp as words of wiring diagrams: Section 6 of CLASSIFICATION-RU.md. Independent of the search."""
from collections import Counter
from itertools import combinations


def rows_of_leaf(leaf):
    """For every line the vertices from left to right as (lines, word of sectors)."""
    parts = leaf.split(';'); assert parts.pop() == ''
    rows = []
    for x, part in enumerate(parts):
        row = []
        for item in part.split():
            partners, word = item.split(':'); row.append((tuple(sorted({x, *map(int, partners.split(','))})), int(word)))
        rows.append(row)
    return rows


def sweep(rows):
    """Reverse the first block of neighbouring lines that have the same next vertex, as long as there is one."""
    n = len(rows); order = list(range(n)); at = [0]*n; met = set(); word = []
    while any(at[x] < len(rows[x]) for x in order):
        for g in range(n-1):
            x = order[g]
            if at[x] < len(rows[x]):
                v = rows[x][at[x]]; m = len(v[0])
                if tuple(order[g:g+m]) == v[0] and all(at[y] < len(rows[y]) and rows[y][at[y]] == v for y in v[0]):
                    break
        else:
            raise ValueError('no block of neighbours is ready')
        for pair in combinations(v[0], 2):
            assert pair not in met; met.add(pair)
        for y in v[0]:
            at[y] += 1
        order[g:g+m] = order[g:g+m][::-1]; word.append((g, m))
    assert order == list(range(n))[::-1] and len(met) == n*(n-1)//2
    return word


def rows_of_word(n, word):
    """Rows with words of sectors and the number of bounded triangles, computed from the faces of the wiring diagram."""
    order = list(range(n)); face = [None]*(n+1); inner = {}; met = []
    for g, m in word:                                       # face[i] is the face between slots i-1 and i, None if unbounded
        block = tuple(order[g:g+m]); assert list(block) == sorted(block); order[g:g+m] = block[::-1]
        for i in (g, g+m):
            if face[i] is not None:
                inner[face[i]] += 1
        west = face[g+1:g+m]; east = [len(inner)+i for i in range(m-1)]
        inner.update((f, 0) for f in east); face[g+1:g+m] = east
        met.append((block, [*east, face[g+m], *west[::-1], face[g]]))
    assert order == list(range(n))[::-1]
    triangles = {f for f, c in inner.items() if c == 1}-set(face)
    rows = [[] for _ in range(n)]
    for block, sectors in met:
        for x in block:
            rows[x].append((block, sum((f in triangles) << i for i, f in enumerate(sectors))))
    return rows, len(triangles)


def components(rows):
    """The multiset of (Q, |R|) of the nontrivial components of the seam; None if there is an inner component."""
    n = len(rows); words = {v: w for row in rows for v, w in row}
    kind = {(v, h): (w >> h & 1)+(w >> (h-1) % (2*len(v)) & 1) for v, w in words.items() for h in range(2*len(v))}
    half = lambda v, x, d: d*len(v)+len(v)-1-v.index(x)
    seam = {v: v for v in words if len(v) == 3 or any(kind[v, h] != 1 for h in range(2*len(v)))}

    def root(v):
        while seam[v] != v:
            v = seam[v]
        return v
    segments = []
    for x, row in enumerate(rows):
        for (v, _), (u, _) in zip(row, row[1:]):
            a = kind[v, half(v, x, 0)]; assert a == kind[u, half(u, x, 1)]
            if a != 1:
                segments.append((v, 2-2*a)); seam[root(v)] = root(u)
    charge = Counter(); ends = {}
    for v, a in segments:
        charge[root(v)] += 2 if a == 2 else -2              # Q = 2u-2d+6t
    for v in seam:
        ends.setdefault(root(v), set()); charge[root(v)] += 6*(len(v) == 3)
    for x, row in enumerate(rows):
        ends[root(row[0][0])].add(x); ends[root(row[-1][0])].add(x+n)
    result = []
    for v, e in ends.items():
        if not e:
            return None
        if charge[v]:
            result.append((charge[v], sum(x in e or x+n in e or sum(x < y < x+n for y in e) % 2 for x in range(n))))
    return tuple(sorted(result))


def parse(text):
    return [(int(t.rstrip('*')), 2+t.count('*')) for t in text.split()]


def verify(leaf, n, k, bag):
    """The word of a leaf. Checks that it has the same rows and sectors, k triangles and the components of the bag."""
    rows = rows_of_leaf(leaf); word = sweep(rows); again, triangles = rows_of_word(n, word)
    assert again == rows and triangles == k and components(rows) == bag
    return ' '.join(str(g)+'*'*(m-2) for g, m in word)
