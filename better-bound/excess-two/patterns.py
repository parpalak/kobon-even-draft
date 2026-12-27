"""Compositions, placements and patterns (Sections 4.1-4.3 and 5)."""
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path

from windows import ROWS, consistent

# Q and |R| of a component; X is the component with Q = 8, |R| = 10.
SIZES = {'A': (4, 6), 'B': (4, 6), 'F': (2, 2), 'G': (4, 4), 'X': (8, 10)}


def families(n):
    """The four rows of Theorem 1. A stands for a pair or a single."""
    assert n % 18 == 4 and n >= 22
    m = (n-4)//6
    return {'I': 'A'*m+'FF', 'II': 'A'*m+'G', 'III': 'X'+'A'*(m-1), 'IV': 'A'*(m+1)}


def profiles(n, w):
    # Enumerate all additive partitions before any map exclusions.
    def rec(amount, first):
        if not amount:
            yield ()
        for q in range(first,amount+1,2):
            for tail in rec(amount-q,q):
                yield (q,)+tail
    result=set()
    for charges in rec(2*w,2):
        if sum(q+2*(q>=4) for q in charges)<n:
            continue
        for rs in product(*(range(2,q+1+2*(q>=4),2) for q in charges)):
            if sum(rs)>=n:
                result.add(tuple(sorted(zip(charges,rs))))
    return result


@lru_cache(None)
def blocks(local):
    # Reconstruct the allowed A/B roles using all 4! permutations and
    # the known corners. The base is dropped only for this local check.
    choices=[]
    for inner in permutations(range(1,5)):
        for kind in 'AB':
            for rev in range(1+(kind=='B')):
                labels=(5,*inner,0) if rev else (0,*inner,5)
                rows=[(labels[c],op=='end',[labels[int(x)] for x in word if x!='x'],())
                      for op,c,word,_ in ROWS[kind] if c!='x']
                if consistent(rows,6,local):
                    choices.append((kind,labels))
    return choices


def angles(n,parts):
    # Pair the leftover ends from the *right* of each gap. Long or
    # neutral windows carry their own inner corners in the library.
    used=set()
    for t,a in parts:
        b=a+SIZES[t][1]-1
        used.update((a,b) if t=='A' else range(a,b+1))
    free=set(range(2*n))-used
    corners=set()
    while free:
        b=max(free)
        if b-1 not in free:
            return None
        corners.add(b-1)
        free.difference_update((b-1,b))
    return corners


def norm(blocks):
    # Only the rows *inside* one instance share symbolic roles.
    return tuple(sorted(tuple(sorted(rows)) for rows in blocks))


def expected(n,parts,lib):
    corners=angles(n,parts)
    if corners is None:
        return
    def end(a,first):
        return f'end {a%n} {"L" if a<n else "R"} {first}'
    fixed=[[end(i,(i+1)%n) for i in corners]+[end(i+1,i%n) for i in corners]]
    groups=[]
    for t,a in parts:
        if t == 'X':
            assert a==0
            groups.append(lib[t])
            continue
        if t=='A':
            local=tuple((j,j+1,bool(offset)) for offset in (0,n) for j in range(5)
                        if (a+j+offset)%(2*n) in corners)
            ways=blocks(local)
        else:
            ways=[(t,tuple(range(SIZES[t][1])))]
        choices=[]
        for kind,order in ways:
            pos={i:a+j for i,j in enumerate(order)}
            def token(i):
                return 'x0' if i=='x' else str(pos[int(i)]%n)
            rows=[]
            if kind in 'AF':
                rows.append('role 0 '+' '.join(str(i) for i in range(n)
                                               if i not in {j%n for j in pos.values()}))
            for op,c,seq,nt in ROWS[kind]:
                w=[token(x) for x in seq]
                if nt:
                    rows.append(' '.join(['nt',token(c)]+w[-2:]))
                if kind=='A' and c=='x':
                    rows.append(' '.join(['nt',token(c)]+w[:2]))
                if op=='end':
                    rows.append(end(pos[c],' '.join(w)))
                else:
                    if c!='x' and pos[c]>=n:
                        w.reverse()
                    rows.append(' '.join(['chain',token(c)]+w))
            choices.append(rows)
        groups.append(choices)
    for selection in product(*groups):
        yield norm(fixed+list(selection))


def templates(n):
    lib=json.loads(Path(__file__).with_name('long_rows.json').read_text())
    for item in lib.values():
        row=[]
        for j in range(item['nfree']):
            row.append(f'role {j} '+' '.join(map(str,range(item['k'],n))))
        for op,carrier,seq,marks in item['rows']:
            names=[x.removeprefix('a') for x in [carrier]+seq]
            for j,flag in enumerate(marks):
                if flag:
                    row.append(' '.join(['nt',names[0],*names[j+1:j+3]]))
            if op=='end':
                row.append(' '.join(['end',names[0],'L',*names[1:]]))
            else:
                row.append(' '.join(['chain',*names]))
        yield row


def canonical(n, parts):
    # The rotation puts one of the windows at zero. No reflection.
    if parts[0][0] == 'X':
        return parts
    return min(tuple(sorted((t, (x-a) % (2*n)) for t, x in parts)) for _, a in parts)


def placements(n, tiles):
    """All placements on the 2n ends whose projection covers the n labels."""
    width = sum(SIZES[t][1] for t in tiles)
    result = set()
    for order in set(permutations(tiles[1:])):
        order = (tiles[0],)+order
        # Overlap only concerns equal windows of length six. Sorted starts in
        # projection advance by at most six, the total defect is width-n.
        for defect in product(range(width-n+1), repeat=len(order)):
            if sum(defect) == width-n:
                add_lifts(result, n, order, defect)
    return sorted(result)


def add_lifts(result, n, order, defect):
    for lifts in product((0, n), repeat=len(order)-1):
        p, parts = 0, []
        for t, d, lift in zip(order, defect, (0,)+lifts):
            parts.append((t, (p+lift) % (2*n)))
            p += SIZES[t][1]-d
        assert p == n
        ends = [(a+i) % (2*n) for t, a in parts for i in range(SIZES[t][1])]
        if len(ends) == len(set(ends)):  # physical windows are disjoint
            result.add(canonical(n, tuple(parts)))


def patterns(n, tiles):
    lib = {'X': list(templates(n))} if 'X' in tiles else {}
    rows = set()
    for parts in placements(n, tiles):
        assert all(a+SIZES[t][1] <= 2*n for t, a in parts)
        rows.update(expected(n, parts, lib))
    return sorted(rows)


def text(n, blocks):
    # Fixed ends contain neither roles nor NT. Roles must be declared first.
    fixed = [b for b in blocks if all(r.startswith('end ') and len(r.split()) == 4 for r in b)]
    assert len(fixed) == 1
    rest = list(blocks)
    rest.remove(fixed[0])
    key = lambda r: (not r.startswith('role '), r)
    return f'n {n}\n' + '\ninst\n'.join('\n'.join(sorted(b, key=key)) for b in [fixed[0]]+rest) + '\n'
