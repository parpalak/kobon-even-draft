#!/usr/bin/env python3
"""Exact check of biquadratic final polynomials (Bokowski-Richter) for pseudoline words.

Usage: verify_bfp.py WORDS CERTS [--allow-missing]
By default every word must have a valid certificate. For a partial collection
(e.g. 28-bfp) use --allow-missing. Invalid certificates always fail.
WORDS: one word per line (wiring-diagram generators, g* = three wires crossing at one point).
CERTS: a directory or a .zip with files <prefix>-<L>.cert, the certificate of line L of WORDS.

Elements: wires 0..n-1 in their initial order, and n = the line at infinity. chi(a,b,c) for
a<b<c is +1 if c = n; 0 if the three wires cross at one letter; otherwise +1 if the pair (a,b)
crosses before the pair (b,c), else -1. [abc] has the sign of chi, permuted by parity.

A row `lam x a b c d i` takes the Grassmann-Pluecker relation
[xab][xcd] - [xac][xbd] + [xad][xbc] = 0 with three nonzero terms; the one of odd sign is "big",
term i (0, 1, 2 in this order) is "small", lam > 0, and |big| > |small| in any realization.
A row `mu x a b c d =` takes a relation with exactly two nonzero terms: |P| = |Q| for the
positive term P and the negative term Q; mu is any integer. The certificate is valid when, for
every bracket, the sum of weights over big (or P) terms where it occurs equals the sum over small
(or Q) terms, and there is a strict row. Multiplying all rows then gives a product of positive
brackets that is both equal to and strictly greater than itself, so no realization exists.
"""
import argparse
import itertools
import os
import sys
import zipfile


def chirotope(word):
    letters = []
    for t in word.split():
        g = t.rstrip('*')
        if not g.isdecimal():
            raise ValueError('invalid generator')
        letters.append((int(g), 2 + len(t) - len(g)))
    n = max(g + m for g, m in letters)
    level, time = list(range(n)), {}
    for k, (g, m) in enumerate(letters):
        ws = level[g:g + m]
        for a, b in itertools.combinations(ws, 2):
            if (a, b) in time:
                raise ValueError('a pair crosses twice')
            time[a, b] = time[b, a] = k
        level[g:g + m] = ws[::-1]
    if len(time) != n * (n - 1):
        raise ValueError('not a complete word')
    chi = {}
    for a, b, c in itertools.combinations(range(n + 1), 3):
        if c == n:
            chi[a, b, c] = 1
        elif time[a, b] == time[b, c]:
            chi[a, b, c] = 0
        else:
            chi[a, b, c] = 1 if time[a, b] < time[b, c] else -1
    return n + 1, chi


def bracket(chi, t):
    if len(set(t)) < 3:
        return 0, None
    inv = sum(1 for i in range(3) for j in range(i + 1, 3) if t[i] > t[j])
    s = tuple(sorted(t))
    return chi[s] * (-1) ** inv, s


def check(chi, k, rows):
    total, strict = {}, 0
    for lam, x, a, b, c, d, i in rows:
        if not all(0 <= v < k for v in (x, a, b, c, d)) or len({x, a, b, c, d}) < 5:
            return 'bad elements'
        sg, br = [], []
        for coef, (p, q) in zip((1, -1, 1), (((x, a, b), (x, c, d)), ((x, a, c), (x, b, d)), ((x, a, d), (x, b, c)))):
            s1, t1 = bracket(chi, p)
            s2, t2 = bracket(chi, q)
            sg.append(coef * s1 * s2)
            br.append((t1, t2))
        nz = [j for j in range(3) if sg[j]]
        if i == '=':
            if len(nz) != 2 or sg[nz[0]] + sg[nz[1]] != 0:
                return f'row {x} {a} {b} {c} {d} =: not an equality'
            big, small = (nz[0], nz[1]) if sg[nz[0]] > 0 else (nz[1], nz[0])
        else:
            odd = [j for j in nz if sg.count(sg[j]) == 1]
            if i not in (0, 1, 2) or len(nz) != 3 or len(odd) != 1 or i == odd[0] or lam <= 0:
                return f'row {lam} {x} {a} {b} {c} {d} {i}: not a valid strict row'
            big, small = odd[0], i
            strict += 1
        for t in br[big]:
            total[t] = total.get(t, 0) + lam
        for t in br[small]:
            total[t] = total.get(t, 0) - lam
    if not strict:
        return 'no strict row'
    if any(total.values()):
        return 'weights do not cancel'
    return None


def read_rows(text):
    rows = []
    for line in text.splitlines():
        f = line.split()
        if not f or f[0].startswith('#'):
            continue
        rows.append((int(f[0]), *map(int, f[1:6]), '=' if f[6] == '=' else int(f[6])))
    return rows


def certificates(path):
    if zipfile.is_zipfile(path):
        with zipfile.ZipFile(path) as z:
            for name in z.namelist():
                if name.endswith('.cert'):
                    yield name, z.read(name).decode()
    else:
        for name in os.listdir(path):
            if name.endswith('.cert'):
                with open(os.path.join(path, name)) as f:
                    yield name, f.read()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('words_path')
    parser.add_argument('certs_path')
    parser.add_argument('--allow-missing', action='store_true')
    args = parser.parse_args()
    words_path, certs_path = args.words_path, args.certs_path
    words = [l.strip() for l in open(words_path) if l.strip() and not l.startswith('#')]
    if not words:
        sys.exit('empty list of words')
    valid, bad = set(), 0
    for name, text in certificates(certs_path):
        L = int(os.path.basename(name)[:-5].rsplit('-', 1)[1])
        if not 1 <= L <= len(words):
            sys.exit(f'{name}: invalid word number {L}')
        k, chi = chirotope(words[L - 1])
        err = check(chi, k, read_rows(text))
        if err:
            print(f'{name}: INVALID ({err})')
            bad += 1
        else:
            valid.add(L)
    rest = [L for L in range(1, len(words) + 1) if L not in valid]
    print(f'words {len(words)}, valid certificates {len(valid)}, invalid {bad}, '
          f'without certificate {len(rest)}: {" ".join(map(str, rest))}')
    sys.exit(1 if bad or (rest and not args.allow_missing) else 0)


if __name__ == '__main__':
    main()
