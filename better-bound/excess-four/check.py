#!/usr/bin/env python3
"""Computational part of EXCESS-FOUR-RU.md (Lemma 4.1).

    python3 check.py [--jobs N]

Enumerates the seam components with delta = 4 around one full fourfold vertex
in the two cases left by hand and finds in every one of them a line which is
not covered, although epsilon = 0. Needs Python >= 3.9 and g++ with C++17.
Takes about 20 seconds on eight threads.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LINES = 14
# case: simple neighbours of H, numbers of uncovered lines per class of maps
CASES = {'I': ((0, 1), [2, 4, 5]), 'II': ((0, 2), [4])}


class Component:
    def __init__(self, line):
        self.word, self.to = [], {}
        for v, item in enumerate(line.split()[1:]):
            word, *ends = item.split(',')
            self.word.append(word)
            for i, end in enumerate(map(int, ends)):
                self.to[v, i] = divmod(end, 8) if end >= 0 else None

    def turn(self, h, k):
        return h[0], (h[1] + k) % len(self.word[h[0]])

    def kind(self, h):
        a, b = self.word[h[0]][h[1] - 1], self.word[h[0]][h[1]]
        return 'S' if a != b else 'D' if a == 'T' else 'U'

    def pieces(self):
        """Number the pieces of lines, check that any two meet at most once."""
        label, count = {}, 0
        for h in self.to:
            if self.to[h] or h in label:
                continue
            g = h
            while g:
                last = self.turn(g, len(self.word[g[0]])//2)
                label[g] = label[last] = count
                g = self.to[last]
            count += 1
        assert len(label) == len(self.to)
        meetings = [frozenset((label[v, i], label[v, j])) for v, w in enumerate(self.word)
                    for i in range(len(w)//2) for j in range(i)]
        assert all(len(m) == 2 for m in meetings) and len(set(meetings)) == len(meetings)
        return label, count

    def rim(self):
        """Free half-edges along the outer face, the one with N sectors."""
        start = next(h for h in self.to if self.word[h[0]][h[1]] == 'N')
        h, free = start, []
        while True:
            if self.to[h]:
                h = self.turn(self.to[h], -1)
            else:
                free.append(h)
                h = self.turn(h, -1)
            if h == start:
                break
        assert len(free) == sum(end is None for end in self.to.values())
        return free

    def uncovered(self):
        for h, g in self.to.items():
            assert g is None or self.to[g] == h and self.kind(g) == self.kind(h)
            assert g or self.kind(h) != 'D'
        label, count = self.pieces()
        assert count == LINES
        rim, result = self.rim(), 0
        for line in range(LINES):
            i, j = (k for k, h in enumerate(rim) if label[h] == line)
            kinds = [self.kind(h) for h in rim]
            result += 'U' not in (kinds[i], kinds[j]) and kinds[i + 1:j].count('U') % 2 == 0
        return result

    def code(self):
        """Canonical form of the map rooted at H, up to its 16 symmetries."""
        def walk(root, sign):
            number, base, queue, rows = {0: 0}, {0: root}, [0], []
            for v in queue:
                row = []
                for i in range(len(self.word[v])):
                    h = self.turn((v, base[v]), sign*i)
                    g = self.to[h]
                    if g:
                        w, k = g
                        if w not in number:
                            number[w], base[w] = len(number), k
                            queue.append(w)
                        row.append((self.kind(h), number[w], sign*(k - base[w]) % len(self.word[w])))
                    else:
                        row.append((self.kind(h), -1, -1))
                rows.append(tuple(row))
            return tuple(rows)
        return min(walk(r, s) for r in range(8) for s in (1, -1))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--jobs', type=int, default=8, help='number of threads')
    jobs = parser.parse_args().jobs
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'maps'
        subprocess.run(['g++', '-std=c++17', '-O3', '-pthread', HERE/'maps.cpp', '-o', exe], check=True)

        for case, (simple, expected) in CASES.items():
            command = [exe, str(sum(1 << i for i in simple)), str(jobs)]
            *lines, last = subprocess.run(command, check=True, capture_output=True, text=True).stdout.splitlines()
            assert last.startswith('nodes ')
            found = [Component(line) for line in lines]
            classes = {c.code(): c.uncovered() for c in found}
            print(f'case {case}: simple neighbours {simple}, {last.split()[1]} nodes, {len(found)} maps, '
                  f'{len(classes)} up to symmetry, uncovered lines {sorted(classes.values())}', flush=True)
            assert all(classes.values()) and sorted(classes.values()) == expected
    print('Lemma 4.1 verified: every map has an uncovered line.')


if __name__ == '__main__':
    main()
