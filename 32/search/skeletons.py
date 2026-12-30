"""Seam skeletons for D = 4: Sections 2 and 3 of CLASSIFICATION-RU.md.

A skeleton is (components, owners, corners):
  components   (Q, |R|, number of rays) of every nontrivial component;
  owners       for every line the components of its right and left ray, -1 for a short corner;
  corners      (line, end, other line, -1, word) for both lines of every short corner, end 0 right, 1 left.
Ends 0..n-1 are the left ends of lines 0..n-1, ends n..2n-1 the right ones.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, product

BLOCK, CLAMP = (4, 6), (2, 2)


def sets(n):
    """The fifteen sets of Theorem 4 of EXCESS-FOUR-RU.md in the order of its table: {number: ((Q, |R|), ...)}."""
    q, rest = divmod(n-2, 6)
    assert rest == 0 and n % 18 == 14
    table = [([CLAMP]*4, q-1), ([CLAMP]*2+[(8, 10)], q-2), ([CLAMP]*2+[(4, 4)], q-1), ([(8, 10)]*2, q-3),
             ([(8, 10), (4, 4)], q-2), ([(4, 4)]*2, q-1), ([CLAMP, (10, 12)], q-2), ([CLAMP, (6, 6)], q-1),
             ([(12, 14)], q-2), ([(8, 8)], q-1), ([(4, 2)], q),
             ([CLAMP]*2, q), ([(8, 10)], q-1), ([(4, 4)], q), ([], q+1)]
    return {i: tuple(sorted(a+[BLOCK]*b)) for i, (a, b) in enumerate(table, 1) if b >= 0}


# A tile is (width, covered positions as a bit mask, ((Q, |R|, positions of rays), ...)): a window with everything
# inside it, or a short corner, which has Q = 0. Positions are counted from the beginning of the tile.
CORNER = (2, 0, ((0, 0, (0, 1)),))


def shift(events, i):
    return tuple((q, r, tuple(x+i for x in rays)) for q, r, rays in events)


def tiles(bag, limit):
    """Tiles of width at most limit made of components from the bag, with the rest of the bag."""
    yield CORNER, bag
    for q, r in sorted(set(bag)):
        i = bag.index((q, r)); rest = bag[:i]+bag[i+1:]
        for k in range(r, min(limit, q+2)+1, 2):
            for v in range(2, min(k, 2 if (q, r) == BLOCK else q)+1, 2):
                for middle in combinations(range(1, k-1), v-2):
                    rays = (0, *middle, k-1); gaps = [(a+1, b-a-1) for a, b in zip(rays, rays[1:])]
                    mask = sum((1 << b+1)-(1 << a) for a, b in zip(rays[::2], rays[1::2]))
                    if any(g % 2 for _, g in gaps) or bin(mask).count('1') != r:
                        continue
                    for inside, events, left in fill(gaps, rest):
                        yield (k, mask | inside, ((q, r, rays), *events)), left


def fill(gaps, bag):
    """All ways to fill the intervals (start, length) with tiles: covered positions, components, rest of the bag."""
    if not gaps:
        yield 0, (), bag
        return
    (start, g), *tail = gaps
    if not g:
        yield from fill(tail, bag)
        return
    for (k, mask, events), rest in tiles(bag, g):
        for more, others, left in fill([(start+k, g-k)]+tail, rest):
            yield mask << start | more, shift(events, start)+others, left


@cache
def mirror(tile):
    k, mask, events = tile
    return k, int(f'{mask:0{k}b}'[::-1], 2), tuple(sorted(
        ((q, r, tuple(k-1-x for x in reversed(rays))) for q, r, rays in events), key=lambda e: e[2]))


def canonical(circle):
    """The least of the rotations and reflections that begin with a widest window."""
    width = max(t[0] for t in circle if t != CORNER)
    return min(a[i:]+a[:i] for a in (circle, tuple(map(mirror, reversed(circle))))
               for i, t in enumerate(a) if t[0] == width and t != CORNER)


def circles(n, bag):
    """One sequence of tiles from every orbit of rotations and reflections of the circle of 2n ends."""
    assert all(q+3 < n for q, _ in bag)

    @cache
    def groups(left):
        d = defaultdict(list)
        for (k, mask, events), rest in tiles(left, n):
            d[k, mask, rest].append((k, mask, events))
        return d

    def extend(i, left, holes, first, choices):
        if i == 2*n:
            if not left:
                yield from (c for c in product(*choices) if c == canonical(c))
            return
        for (k, mask, rest), options in groups(left).items():
            if i+k > 2*n or (options[0] == CORNER and not i) or (options[0] != CORNER and k > first):
                continue
            now = holes | ((1 << k)-1-mask) << i
            if now & now >> n:                              # a line without ends in the covered positions
                continue
            yield from extend(i+k, rest, now, first if i else k, choices+(options,))
    yield from extend(0, bag, 0, n, ())


def skeleton(circle):
    n = sum(t[0] for t in circle)//2; components = []; owners = [[-1, -1] for _ in range(n)]; corners = []; i = 0
    for k, _, events in circle:
        for q, r, rays in shift(events, i):
            if q:
                for x in rays:
                    owners[x % n][int(x < n)] = len(components)
                components.append((q, r, len(rays)))
            else:
                a, b = rays                                # the triangle lies opposite to the unbounded sector
                word = 8 if a == n-1 else 1 if a < n else 4
                corners += [(x % n, int(x < n), y % n, -1, word) for x, y in ((a, b), (b, a))]
        i += k
    return tuple(components), tuple(map(tuple, owners)), tuple(corners)


# ---- windows with |R| = Q+2 filled in advance (Section 5) ----
def ray_sets(r):
    """Rays of a window of width r = Q+2: pieces ray, corners, ray of even widths, not all of width 2."""
    m = r//2
    for b in range((1 << m-1)-1):
        cut = [0, *(i for i in range(1, m) if b >> i-1 & 1), m]
        yield sum(1 << 2*x | 1 << 2*y-1 for x, y in zip(cut, cut[1:]))


def rename(vertex, word, line, turned):
    """A vertex after renaming its lines and reversing some of them."""
    k = len(vertex); names = sorted(line[i] for i in vertex)
    half = [(line[i], d ^ turned[i]) for d in (0, 1) for i in reversed(vertex)]; j = half.index((names[-1], 0))
    assert half[j:]+half[:j] == [(y, d) for d in (0, 1) for y in reversed(names)]
    return names, sum((word >> (j+i) % (2*k) & 1) << i for i in range(2*k))


def filled(sk, charge, fillings):
    """The skeleton with every filling {rays: [[(lines, word), ...], ...]} of its window (charge, charge+2)."""
    components, owners, corners = sk; n = len(owners); r = charge+2
    (w,) = [i for i, c in enumerate(components) if c[:2] == (charge, r)]
    ends = [x for x in range(n) if owners[x][1] == w]+[x+n for x in range(n) if owners[x][0] == w]
    (start,) = [e for i, e in enumerate(ends) if (ends[i-1]-e) % (2*n) == r-1]
    rays = {(e-start) % (2*n) for e in ends}; pair = {}
    for x, left, y, _, _ in corners:
        a = x if left else x+n; pair[a] = next(b for b in (y, y+n) if (a-b) % (2*n) in (1, 2*n-1))
    other = [i for i in range(r) if i not in rays]          # the hypotheses of Section 5
    for i, j in [*zip(other[::2], other[1::2]), *((n+i, n+i+1) for i in range(0, r, 2))]:
        assert pair[(start+i) % (2*n)] == (start+j) % (2*n)
    for f in fillings[sum(1 << i for i in rays)]:
        for extra in range(r, n) if any(r in v for v, _ in f) else [r]:
            place = [(start+i) % (2*n) for i in (*range(r), extra)]
            line = [x % n for x in place]; turned = [x >= n for x in place]; events = []
            for v, word in f:
                names, new = rename(v, word, line, turned)
                for i in v:
                    if i < r:
                        y, z = ([y for y in names if y != line[i]]+[-1])[:2]
                        events.append((line[i], int(not turned[i]), y, z, new))
            yield components, owners, corners+tuple(events)


def text(sk):
    components, owners, vertices = sk
    return '\n'.join(' '.join(map(str, x)) for x in ((len(components),), *components, *owners, *vertices))+'\n'
