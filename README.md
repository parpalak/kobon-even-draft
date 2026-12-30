# Kobon problem for even n

Draft public repository for https://arxiv.org/abs/2611.03096 and later results.

## Upper bound

[better-bound/MANUSCRIPT-RU.md](better-bound/MANUSCRIPT-RU.md) (in Russian) contains a draft proof of the following statements for arrangements of n pseudolines with arbitrary multiplicities, n even:

- a₃ ≤ ⌊n(3n − 7)/9⌋, in the form 3w ≥ n + U, where w = n(n − 2) − 3a₃;
- a₃ ≤ 93 for n = 18;
- if 3w = n, the nontrivial boundary components of the phase seam are six-line components with two triple points (Part B, Propositions 1.8, 2.3, 4.1, Corollaries 2.8, 3.1′).

The bound a₃ ≤ ⌊n(3n − 7)/9⌋ was also proved by Portillo, with a Lean-checked proof: https://github.com/PatricioPortillo/lean-math-results.

[better-bound/STRICT-BOUND-RU.md](better-bound/STRICT-BOUND-RU.md) (in Russian) continues this draft and contains a draft proof of 3w ≥ n + 2 for all even n ≥ 10 and arbitrary multiplicities, that is,

a₃ ≤ ⌊(n(3n − 7) − 2)/9⌋.

This lowers the bound above by one exactly when n ≡ 0 or 8 (mod 18). In particular, the case 3w = n is impossible for n ≥ 10.

For n = 26 (at most 204 triangles) the final cases were excluded independently by Youngjun Cho with SAT solving: https://github.com/mukgore/kobon-26-lines. That result relies on the same draft MANUSCRIPT-RU.md, so it does not check the common part.

[better-bound/EXCESS-TWO-RU.md](better-bound/EXCESS-TWO-RU.md) (in Russian) treats the next case, 3w = n + 2, which is possible only for n ≡ 4 (mod 18). It contains a draft proof that the seam then has one of four explicit forms, and a computer-assisted proof that none of them occurs for n = 22 and n = 40. The programs and the refutations for n = 22 are in [better-bound/excess-two](better-bound/excess-two); the refutations for n = 40 can be recomputed in about 15 minutes. For n = 58 the case 3w = n + 2 does occur.

[better-bound/EXCESS-THREE-RU.md](better-bound/EXCESS-THREE-RU.md) (in Russian) treats 3w = n + 3, which is possible only for n ≡ 6 (mod 18). It describes the five possible forms of the seam and gives a computer-assisted proof that none of them occurs for n = 24. The programs and refutations are in the same directory. It also contains a draft proof, without a computer, that 3w ≥ n + 4 for even n ≥ 10 if there is a vertex of multiplicity at least four. For n = 42 and n = 60 the case 3w = n + 3 does occur.

Together, for even n ≥ 4 and arbitrary multiplicities:

```math
a_3 \le \begin{cases}
\left\lfloor \dfrac{n(3n-7)}{9} \right\rfloor, & n = 4, 6, 8, \\[2ex]
\left\lfloor \dfrac{n(3n-7)-2}{9} \right\rfloor - 1, & n = 22, 24, 40, \\[2ex]
\left\lfloor \dfrac{n(3n-7)-2}{9} \right\rfloor, & \text{all other even } n \ge 10.
\end{cases}
```

## The coefficient 1/3 is asymptotically sharp

[better-bound/ONE-THIRD-RU.md](better-bound/ONE-THIRD-RU.md) (in Russian) contains a draft proof that the coefficient 1/3 in the bound w ≥ n/3 cannot be improved. For every ε > 0 and all sufficiently large k there is an arrangement of n = 30·3^k + 2 pseudolines with multiplicities at most three and

w ≤ (1/3 + ε)n.

Hence, along these n, the maximum number of triangles is n(3n − 7)/9 − o(n). The result does not claim that 3w − n stays bounded, and it concerns pseudolines only. Two finite statements in the proof are checked by the program in [better-bound/one-third](better-bound/one-third). The construction uses the lattice substitution and the normalized perfect sources from Portillo's work; the best coefficient there is 2/5.

## Counterexamples to Conjecture 5.1

Counterexamples to Conjecture 5.1 of the paper were first found by bjquinn (https://github.com/lefttosolve2/open-math-agents/pull/275096) and Portillo (https://github.com/PatricioPortillo/lean-math-results): 239 triangles at n = 28. Their building block is the six-line seam component described above.

The arrangements in [counterexamples](counterexamples) were obtained by enumerating seam components of this kind near the line at infinity, as classified in the draft, and completing them with the perfect pattern. The table compares Conjecture 5.1 (⌊n(n − 2)/3⌋ - ⌊n/6⌋), the best arrangements found, and the bound from the previous section.

| n | Conjecture 5.1 | Found | Proven bound | Comments |
|---|---|---|---|---|
| 4–26 | | | | all values coincide |
| 28 | 238 | [239](counterexamples/28.txt) | **239** | 872 arrangements; 848 have non-stretchability certificates ([28-bfp](counterexamples/28-bfp), checked by [verify_bfp.py](counterexamples/verify_bfp.py)), 24 are open |
| 30 | 275 | [276](counterexamples/30.txt) | **276** | 181256 arrangements: [30.zip](counterexamples/30.zip); 168943 of them proven non-stretchable (9- and 10-line obstructions), 12313 open |
| 32 | 315 | [316](counterexamples/32.txt) | **316** | exhaustive enumeration gives 248 arrangements (see below), all with non-stretchability certificates ([32-bfp](counterexamples/32-bfp), checked by [verify_bfp.py](counterexamples/verify_bfp.py)) |
| 34 | 357 | [358](counterexamples/34.txt) | **358** | obtained 20168072 words (partial - 3R8C only; not reduced to E-classes; each word stands for all placements of its brackets), 20127609 of them proven non-stretchable (9- and 10-line obstructions), 40463 open |
| 36 | 402 | [403](counterexamples/36.txt) | **403** | |
| 38 | 450 | [451](counterexamples/38.txt) | **451** | |
| 40 | 500 | [501](counterexamples/40.txt) | **501** | the bound is [computer-assisted](better-bound/excess-two) |
| 42 | 553 | [555](counterexamples/42.txt) | **555** | |
| 44 | 609 | [610](counterexamples/44.txt) | **610** | |
| 46 | 667 | [669](counterexamples/46.txt) | **669** | |
| 48 | 728 | [730](counterexamples/48.txt) | **730** | |
| 50 | 792 | [794](counterexamples/50.txt) | **794** | |
| 52 | 858 | [860](counterexamples/52.txt) | **860** | |
| 54 | 927 | [929](counterexamples/54.txt) | **929** | |
| 56 | 999 | [1001](counterexamples/56.txt) | **1001** | |
| 58 | 1073 | [1076](counterexamples/58.txt) | **1076** | |
| 60 | 1150 | [1153](counterexamples/60.txt) | **1153** | |
| 62 | 1230 | [1232](counterexamples/62.txt) | **1232** | |
| 64 | 1312 | [1315](counterexamples/64.txt) | **1315** | |
| 66 | 1397 | [1400](counterexamples/66.txt) | **1400** | |

Given the draft proofs and the computations above, the maximum for pseudolines is determined for all even n ≤ 66.

## All optimal arrangements for n = 32

[32/CLASSIFICATION-RU.md](32/CLASSIFICATION-RU.md) (in Russian) contains a computer-assisted draft proof that the 248 arrangements of [32.txt](counterexamples/32.txt) are all arrangements of 32 pseudolines with 316 triangles, up to isomorphism (E-classes). All of them have non-stretchability certificates, and 315 triangles are attained by straight lines ([arXiv:2611.03096](https://arxiv.org/abs/2611.03096), Appendix B, Table B.2 and Figure B.9). Hence K(32) = 315 for lines, while the maximum for pseudolines is 316.

The proof starts from the fifteen possible forms of the seam in [better-bound/EXCESS-FOUR-RU.md](better-bound/EXCESS-FOUR-RU.md). On 31 December 2026, the [search programs](32/search) at commit `c9988c4` completed the full run. All 33,644 inputs were processed. The 256 leaves passed verification and gave exactly the 248 E-classes in the catalogue. The [summary](32/data/summary-32.txt) gives counts and SHA-256 checksums for each of the fifteen sets.

Section 8 gives the commands to reproduce the search and resume an interrupted run. With 20 workers the search took about 8 hours 30 minutes before the E-class comparison. A single input took 8 hours 26 minutes. The driver automatically compares the results with the reference summary. To compare E-classes, build `sorter` from [commit `6f382849388e1815f2a1cc7762f1f738ec9e853a`](https://github.com/parpalak/nonsimple-arrangements/commit/6f382849388e1815f2a1cc7762f1f738ec9e853a).

The certificate checker requires a certificate for each word by default. For the partial collection at n = 28, run `python3 verify_bfp.py 28.txt 28-bfp --allow-missing` in `counterexamples`.

## Series 20 → 38 → 74 → ...

The draft [20/20-38-74-even-series.md](20/20-38-74-even-series.md) (in Russian, with verification scripts in [20](20)) gives arrangements of N = 18·2^t + 2 lines (20, 38, 74, …) with four triple points and (N(N − 5/2) + 1)/3 triangles, so straight lines attain the value ⌊N(N − 2)/3⌋ − ⌊N/6⌋ of Conjecture 5.1; N = 20 and 38 are checked in exact interval arithmetic, and for larger N an idea of the proof is given.
