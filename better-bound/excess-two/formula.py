"""The formula of Section 6 and the RUP format of its refutations."""
from collections import defaultdict
from itertools import combinations, permutations, product
import lzma


def formula(texts):
    """Disjunction over patterns. Share all identical instances and the wiring."""
    n = int(texts[0].splitlines()[0].split()[1])
    lines = range(n)
    clauses, ids = [], {}
    add = clauses.append

    def var(*key):
        return ids.setdefault(key, len(ids) + 1)

    before, triangle = {}, {}
    for a, b, c in combinations(lines, 3):
        sign = var('s', a, b, c)
        up = var('t', a, b, c)
        down = var('u', a, b, c)
        add([-up, sign])
        add([-down, -sign])
        for i, j, k in permutations((a, b, c)):
            before[i, j, k] = sign if j < k else -sign
            triangle[i, j, k] = up if j < k else down

    cases = [var('case', i) for i in range(len(texts))]
    add(cases)
    last = None
    for x in cases:  # at most one selected pattern
        y = var('aux', x)
        add([-x, y])
        if last:
            add([-last, y])
            add([-last, -x])
        last = y

    blocks = defaultdict(list)
    for case, text in zip(cases, texts):
        assert text.startswith(f"n {n}\n")
        for part in text.split("\ninst\n"):
            rows = tuple(r for r in part.splitlines() if r != f"n {n}")
            assert case not in blocks[rows]
            blocks[rows].append(case)

    sources, required = defaultdict(list), []
    for i, (rows, selectors) in enumerate(blocks.items()):
        use = var('use', i)
        add([-use, *selectors])
        for case in selectors:
            add([-case, use])
        choices = {}

        def unpack(tokens):
            # Enumerate only the roles that occur in this constraint.
            roles = sorted(set(t for t in tokens if t.startswith('x')))
            for values in product(*(choices[t] for t in roles)):
                if len(set(values)) != len(values):
                    continue
                binding = dict(zip(roles, values))
                cond = [var(i, t, v) for t, v in binding.items()]
                if not cond:
                    gate = use
                elif len(cond) == 1:
                    gate = cond[0]
                else:
                    gate = var('and', *cond)
                    for g in cond:
                        add([-gate, g])
                    add([gate, *[-g for g in cond]])
                yield gate, tuple(binding[t] if t in binding else int(t) for t in tokens)

        for row in rows:
            op, p, *rest = row.split()
            if op == 'role':
                role = 'x' + p
                assert role not in choices
                choices[role] = list(map(int, rest))
                opts = [var(i, role, x) for x in choices[role]]
                add([-use, *opts])
                for g in opts:
                    add([-g, use])
                for a, b in combinations(opts, 2):
                    add([-a, -b])
                for other in choices:
                    if role != other:
                        for x in sorted(set(choices[role]) & set(choices[other])):
                            add([-var(i, role, x), -var(i, other, x)])
            elif op == 'nt':
                for g, (r, a, b) in unpack([p, *rest]):
                    sources[r, min(a, b), max(a, b)].append(g)
            else:
                if op == 'end':
                    side, *rest = rest
                    assert side in ('L', 'R') and not p.startswith('x')
                    for g, (r, a) in unpack([p, rest[0]]):
                        add([-g, var(side, r, a)])
                    if side == 'R':
                        rest.reverse()
                else:
                    assert op == 'chain'
                for a, b in zip(rest, rest[1:]):
                    for g, key in unpack([p, a, b]):
                        if p.startswith('x'):
                            s = var('dir', i, p)
                            required.append(([-g, -s], key))
                            required.append(([-g, s], (key[0], key[2], key[1])))
                        else:
                            required.append(([-g], key))

    nt = {}
    for (p, a, b), guards in sorted(sources.items()):
        # NT iff requested by at least one instantiated row, including overlaps.
        u = var('nt', p, a, b)
        add([-u, *guards])
        for g in guards:
            add([-g, u])
        for j, k in [(a, b), (b, a)]:
            t = nt[p, j, k] = var('d', p, j, k)
            add([-t, u])
            add([-t, before[p, j, k]])
            add([-u, -before[p, j, k], t])
            add([-u, -triangle[p, j, k]])
        add([-u, nt[p, a, b], nt[p, b, a]])

    def adjacent(key):
        return [triangle[key], nt[key]] if key in nt else [triangle[key]]

    for cond, key in required:
        add(cond + [before[key]])
        add(cond + adjacent(key))
    for p in lines:
        others = [x for x in lines if x != p]
        for a in others:
            left, right = var('L', p, a), var('R', p, a)
            prev, after = [left], [right]
            for b in others:
                if a == b:
                    continue
                add([-left, before[p, a, b]])
                add([-right, -before[p, a, b]])
                prev += adjacent((p, b, a))
                after += adjacent((p, a, b))
            add(prev)
            add(after)
        for a, b, c in combinations(others, 3):
            # No 3-cycle in a row. A chosen successor skips no intermediate wire.
            x, y, z = before[p, a, b], before[p, b, c], before[p, c, a]
            add([x, y, z])
            add([-x, -y, -z])
            for i, j, k in ((a, b, c), (b, c, a), (a, c, b)):
                for h in adjacent((p, i, j)):
                    add([-h, -before[p, i, k], -before[p, k, j]])
                for h in adjacent((p, j, i)):
                    add([-h, -before[p, j, k], -before[p, k, i]])
    return clauses, ids


def pack(drat):
    """Omit deletions. Each clause starts with zero, then signed variable gaps."""
    data = bytearray()
    for line in drat:
        if line.startswith('d'):
            continue
        prev = 0
        for x in sorted(map(int, line.split()), key=abs):
            k = 2 * (abs(x) - prev) + (x < 0)
            while k >= 128:
                data.append((k & 127) | 128)
                k >>= 7
            data.append(k)
            prev = abs(x)
    return lzma.compress(data, preset=3)


def unpack_proof(data, limit):
    clause = None
    prev = k = shift = 0
    for b in lzma.decompress(data):
        k |= (b & 127) << shift
        if b >= 128:
            shift += 7
            assert shift <= 28
            continue
        if k == 0:
            if clause is not None:
                yield clause
            clause, prev = [], 0
        else:
            prev += k // 2
            assert clause is not None and 1 <= prev <= limit
            clause.append(-prev if k & 1 else prev)
        shift = k = 0
    assert not shift and clause == []
    yield clause


def replay(clauses, proof):
    # Minisat is only used for unit propagation. No solve() call here.
    from pysat.solvers import Solver
    with Solver(name="m22", bootstrap_with=clauses) as checker:
        for step, clause in enumerate(proof, 1):
            ok, _ = checker.propagate(assumptions=[-x for x in clause])
            if ok:
                raise ValueError(f"not RUP at step {step}: {clause[:10]}")
            checker.add_clause(clause)
        assert clause == []
        return step
