"""Windows and rows of the components listed by maps.cpp.

Section 4.4 of EXCESS-TWO-RU.md, Sections 4 and 5 of EXCESS-THREE-RU.md.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path


# Rows of Section 4.3. A = pair, B = single, F = brace, G = double brace.
# Lines of the window:
#   A: 0..5 = A1, d2, C1, C2, d1, A2,  x = base B
#   B: 0..5 = A, V1, P1, P2, V2, E
#   F: 0, 1 = f, g,  x;    G: 0..3 = g', f, g, f'
# A marked row ends with an NT segment, the base of A also starts with one.
ROWS = {
    "A": (("end", 0, "42x53", True), ("end", 5, "13x02", True),
          ("chain", 1, "35x", True), ("chain", 4, "20x", True),
          ("chain", 2, "40x5", True), ("chain", 3, "15x0", True),
          ("chain", "x", "135024", True)),
    "B": (("end", 0, "21435", True), ("chain", 1, "2043", True),
          ("chain", 2, "104", True), ("chain", 3, "401", True),
          ("chain", 4, "3012", True), ("end", 5, "0", False)),
    "F": (("end", 0, "x", False), ("end", 1, "x", False),
          ("chain", "x", "01", True)),
    "G": (("end", 0, "2", False), ("end", 1, "23", True),
          ("end", 2, "10", True), ("end", 3, "1", False)),
}

LIBRARY = {(8, 10): 'long_rows.json', (6, 6): 'neutral_rows.json'}


class Map:
    def __init__(self, line):
        self.port, self.edge, self.degree = {}, {}, {}
        for v, vertex in enumerate(line.split()):
            word, *links = vertex.split(',')
            self.degree[v] = len(word)
            for i, (p, dest) in enumerate(zip(word, links, strict=True)):
                self.port[6*v+i], self.edge[6*v+i] = p, int(dest)
        self.stars = [v for v, d in self.degree.items() if d == 6]
        self.tips = {}
        self.corners = []
        self.rays = []
        for a, b in self.edge.items():
            if b == -2:
                self.rays.append(a)
            if b < 0:
                continue
            assert self.edge[b] == a and self.port[b] == self.port[a]
            if self.port[a] != 'D':
                continue
            # Take only the left face of each directed D.
            c, d = self.turn(a, 1), self.turn(b, -1)
            e, f = self.edge[c], self.edge[d]
            face = [(a, c), (d, b)]
            if self.port[c] == self.port[d] == 'S':
                assert e == f == -1
                self.tips[c], self.tips[d] = d, c
            else:
                assert e >= 0 and f >= 0 and self.turn(e, 1) == f
                face.append((e, f))
            self.corners.append(face)

    def turn(self, a, k=None):
        d = self.degree[a//6]
        return 6*(a//6) + (a % 6 + (d//2 if k is None else k)) % d

    def boundary(self, start):
        h, slots = start, []
        while True:
            b = self.edge[h]
            if b < 0:
                slots.append(h)
            h = self.turn(h if b < 0 else b, 1)
            if h == start:
                assert set(slots) == {a for a in self.edge if self.edge[a] < 0}
                return slots

    def carriers(self, slots, join, r):
        label, paths = {}, []
        for start in slots:
            if start in label:
                continue
            strands = [[]]
            a = start
            while True:
                b = self.turn(a)
                assert a not in label and b not in label
                label[a] = label[b] = len(paths)
                strands[-1].append(a)
                if b in join:
                    a = join[b]
                    strands.append([])
                elif self.edge[b] < 0:
                    break
                else:
                    a = self.edge[b]
            paths.append(strands)
        if len(label) < len(self.port) or [label[h] for h in slots[:r]] != list(range(r)):
            return
        hits = {}
        for v, d in self.degree.items():
            for a, b in combinations([label[6*v+j] for j in range(d//2)], 2):
                key = tuple(sorted((a, b)))
                if a == b or key in hits:
                    return
                hits[key] = v
        extra = {}
        for a, b in self.tips.items():
            if a > b:
                continue
            key = tuple(sorted((label[a], label[b])))
            if key[0] == key[1]:
                return
            if key in hits:
                if not all(x in join and join[x]//6 == hits[key] for x in (a, b)):
                    return
            if key in extra and {join.get(a), join.get(b)} != extra[key]:
                return
            extra[key] = {a, b}
        assert hits.keys().isdisjoint(extra) and len(extra)*2 == len(self.tips)
        return paths, label, hits, extra

    def resolve(self, paths, label, phase):
        live = set()
        for face in self.corners:
            if all(a//6 not in phase or a%2 == phase[a//6] for a, b in face):
                live.update(x for pair in face for x in pair)
        for path in paths:
            for strand in path:
                a = strand[0]
                seq, nt = [], []
                if a in self.tips:
                    seq.append(label[self.tips[a]])
                    nt.append(int(a not in live))
                for j, h in enumerate(strand):
                    if j:
                        nt.append(int(h not in live))
                    if h//6 in phase:
                        s = 1 if h%2 == phase[h//6] else -1
                        seq.extend((label[self.turn(h, s)], label[self.turn(h, 2*s)]))
                        nt.append(0)
                    else:
                        seq.append(label[self.turn(h, 1)])
                b = self.turn(strand[-1])
                if b in self.tips:
                    seq.append(label[self.tips[b]])
                    nt.append(int(b not in live))
                assert len(nt) == len(seq)-1
                yield (label[a], a in self.rays, tuple(seq), tuple(nt))


def pairings(slots, rays, count):
    # Free ends or pairs in a single gap. No planarity assumed for pairs.
    yield {}
    if not count:
        return
    for i, a in enumerate(slots):
        if a in rays:
            continue
        for j in range(i+1, len(slots)):
            b = slots[j]
            if b in rays:
                break
            for rest in pairings(slots[i+1:j]+slots[j+1:], rays, count-1):
                yield {**rest, a:b, b:a}


def windows(m, r, stats):
    for start in m.rays:
        rim = m.boundary(start)
        for join in pairings(rim, m.rays, len(rim)//2-r):
            slots = [h for h in rim if h not in join]
            rays = [i for i, h in enumerate(slots) if h in m.rays]
            if rays[-1] != r-1 or any((b-a)%2 == 0 or (j%2 and b-a != 1)
                                     for j, (a,b) in enumerate(zip(rays, rays[1:]))):
                continue
            test = m.carriers(slots, join, r)
            if not test:
                continue
            paths, lab, hits, extra = test
            stats['window'] += 1
            if r == 10:
                assert not join
            yield paths, lab, slots, rays, hits, extra



def key(rows, order):
    # Normalize internal free labels and orientation of a whole free wire.
    n = len(order)
    fixed = set(order)
    def encode(extra):
        rank = {x:i for i,x in enumerate((*order,*extra))}
        chains = defaultdict(list)
        for a, end, seq, marks in rows:
            chains[rank[a]].append((end,tuple(rank[x] for x in seq),tuple(marks)))
        for a in range(n,len(rank)):
            rev = [(end,row[::-1],nt[::-1]) for end,row,nt in chains[a]]
            chains[a] = min(chains[a],rev)
        return tuple(tuple(chains[i]) for i in range(len(rank)))
    return min(encode(extra) for extra in permutations({a for a,*_ in rows}-fixed))


def read_entry(item):
    r = item['k']
    order = tuple(f'a{i}' for i in range(r))
    rows = [(car, op=='end', seq, flags) for op,car,seq,flags in item['rows']]
    return key(rows,order)


def consistent(rows, r, corners):
    # Compare all pairs on each known string after restriction to the window.
    # "end" can be a left or right prefix, according to the corner.
    by_triple = defaultdict(set)
    def compare(a,b,c):
        by_triple[tuple(sorted((a,b,c)))].add(b<c)
    for a,end,seq,_ in rows:
        if a>=r:
            continue
        subseq = [x for x in seq if x<r]
        if len(set(seq)) != len(seq) or a in seq:
            return False
        for b,c in combinations(subseq,2):
            compare(a,b,c)
        if end:
            for b in subseq:
                for c in set(range(r))-{a}-set(subseq):
                    compare(a,b,c)
    for i,j,back in corners:
        for a,b in ((i,j),(j,i)):
            for c in set(range(r))-{a,b}:
                compare(a,c,b) if back else compare(a,b,c)
    return all(len(values)==1 for values in by_triple.values())


def orders(rays, slots, hits, extra, r):
    rules = []
    if r==10:
        for i,j in combinations(range(r),2):
            if (i,j) in hits:
                rules.append((i,j))
            elif (i,j) in extra:
                rules.append((j,i) if extra[i,j]=={slots[i],slots[j]} else (i,j))
    groups = [permutations(range(i+1,j)) for i,j in zip(rays,rays[1:])]
    for gaps in product(*groups):
        order = [0]
        for gap,ray in zip(gaps,rays[1:]):
            order.extend((*gap,ray))
        rank = {a:i for i,a in enumerate(order)}
        if all(rank[i]<rank[j] for i,j in rules):
            yield order


def resolutions(m, paths, lab):
    phases = {}
    for path in paths:
        for strand in path:
            for h in strand:
                v=h//6
                if v not in m.stars or v in phases:
                    continue
                # Recover isolated T exactly from the cyclic D/S/U word.
                bits=[]
                for start in (0,1):
                    w=[start]
                    for i in range(1,7):
                        w.append("USD".index(m.port[6*v+i%6])-w[-1])
                    if w[0]==w[-1] and set(w)<={0,1}:
                        bits.append(w[:6])
                assert len(bits)==1
                t=bits[0]
                isolated=[i%2 for i in range(6) if t[i] and not t[i-1] and not t[(i+1)%6]]
                if isolated:
                    assert len(isolated)==1
                    phases[v]=isolated
                else:
                    preferred=h%2 ^ (lab[m.turn(h,1)]>lab[m.turn(h,-1)])
                    phases[v]=[preferred,1-preferred]
    for values in product(*phases.values()):
        yield list(m.resolve(paths,lab,dict(zip(phases,values))))


def return_arc(m, w, stats):
    """Section 4 of EXCESS-THREE-RU.md: no window with Q = 10, |R| = 12 survives."""
    paths, lab, slots, rays, hits, extra = w
    rim = m.boundary(slots[0])
    join = [i for i, h in enumerate(rim) if h not in slots]
    if not join:
        # Two rays of an antipodal corner (i,i+1), i even, already meet in C.
        assert any(i in rays and i+1 in rays and (i, i+1) in hits for i in range(0, 12, 2))
        stats['antipode'] += 1
        return
    i, j = join
    a, b, inside = rim[i], rim[j], rim[i+1:j]
    if m.tips[a] not in inside or m.tips[b] not in inside:
        stats['tip'] += 1
        return
    x = lab[a]
    assert lab[b] == x
    met = [lab[h] for h in inside]
    met += [v for pair in hits if x in pair for v in pair if v != x]
    met += [lab[t] for h, t in m.tips.items() if lab[h] == x and h not in (a, b)]
    if x in met or len(met) != len(set(met)):
        stats['repeat'] += 1
        return
    assert x in rays and set(met) == set(range(12))-{x}
    stats['partner'] += 1


def cover(m, w, q, r, lib):
    paths,lab,slots,rays,hits,extra=w
    if q==4:
        # In an overlap the labels need not be in boundary order.
        # Assign the inner four symbolic names arbitrarily.
        for rows in resolutions(m,paths,lab):
            for middle in permutations(range(1,5)):
                for order in ((0,*middle,5),(5,*middle,0)):
                    k=key(rows,order)
                    if k in lib:
                        return {lib[k]}
        raise ValueError(('uncovered block',rows))
    placements=list(orders(rays,slots,hits,extra,r))
    angles=[(i,i+1,True) for i in range(0,r,2)]
    local=[(i,i+1,False) for i in range(1,r-1,2) if i not in rays]
    for rows in resolutions(m,paths,lab):
        found=set()
        for order in placements:
            rank={x:i for i,x in enumerate(order)}
            relabel=[(rank.get(a,a),end,[rank.get(b,b) for b in seq],nt)
                     for a,end,seq,nt in rows]
            if not consistent(relabel,r,angles+local):
                continue
            extra_rows=[(order[a],True,(order[b],),()) for i,j,_ in local
                        for a,b in ((i,j),(j,i))]
            k=key(rows+extra_rows,order)
            if k not in lib:
                break
            found.add(lib[k])
        else:
            return found
    raise ValueError(('uncovered',q,r,rows,order))


def library(q, r):
    if q==4:
        ret={}
        for kind in 'AB':
            rows=[]
            for op,a,word,nt in ROWS[kind]:
                bits=[0]*(len(word)-1)
                if nt: bits[-1]=1
                if a=='x':bits[0]=1
                rows.append((a,op=='end',[int(x) if x!='x' else x for x in word],bits))
            ret[key(rows,tuple(range(6)))]=kind
        return ret
    lib=json.loads(Path(__file__).with_name(LIBRARY[q, r]).read_text())
    return {read_entry(t):name for name,t in lib.items()}


def verify(lines,q,r):
    lib=library(q,r) if (q,r)==(4,6) or (q,r) in LIBRARY else {}
    stats,used=Counter(maps=0, window=0),set()
    for line in lines:
        stats['maps']+=1
        m=Map(line)
        for w in windows(m,r,stats):
            if (q,r)==(10,12):
                return_arc(m,w,stats)
            else:
                used.update(cover(m,w,q,r,lib))
    return dict(stats),sorted(used)
