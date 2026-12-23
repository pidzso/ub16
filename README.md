# Supplementary material for "Leaves and branch points in the shadows of a cycle"

This repository contains the paper by Balazs Pejo and Viktoria Foldvari and its supplementary material: a program that checks the six lattice cycles of the paper (N1, N2, E333, Simms' cycle, P234, P244) and Table 1 and tests the construction of Lemma 5.1 on examples, the search program that found N1 and N2, and Lean 4 files that prove the results of the paper for lattice cycles and check its examples. Statement numbers are those of `ub16.pdf`.

## Contents

| File | What it is |
|---|---|
| `ub16.tex`, `ub16.pdf` | The paper (elsarticle class). |
| `ub16-highlights.txt` | Highlights for a journal submission. |
| `ub16_check.py` | Checks the six cycles, Table 1 and examples of the construction of Lemma 5.1, in exact arithmetic. |
| `programs/cpsat_search.py` | The CP-SAT model of Section 4.2: a single lattice cycle in a box whose yz- and xz-shadows are paths and whose xy-shadow is a tree of bounded weight. |
| `programs/verify.py` | Re-checks a cycle printed by the search with the exact tests of `ub16_check.py`. |
| `lean/` | Lean 4 files and `README.md` with the main theorems, what they state, and what is not formalized. |

## Requirements

- Python 3, standard library only, for `ub16_check.py` and `programs/verify.py`.
- Google OR-Tools for Python (`pip install ortools`; run with 9.15.6755) for `programs/cpsat_search.py`.
- Lean 4 `leanprover/lean4:v4.36.0` with Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` for the Lean files.
- To compile the paper: `pdflatex ub16.tex` (three passes), with the class elsarticle and the packages lmodern, amsmath, amssymb, amsthm, tikz, placeins and hyperref.

## Statements and how to reproduce them

All commands are run from this folder. The programs name the shadows x1, x2, x3 or 0, 1, 2 in the order yz, xz, xy. A cycle is given by its start point and direction string (X, Y, Z add 1 to x, y, z, and x, y, z subtract 1).

| Statement in the paper | Command | What it checks | Expected output | Run time |
|---|---|---|---|---|
| Propositions 4.1, 4.2 and 6.2, Observation 6.1 (the six cycles) | `python ub16_check.py` | The walks close and are simple (exact segment test); numbers of steps, coordinate ranges, printed direction strings; each shadow is the drawing of its shadow graph, and is a path or a tree with the stated numbers of points and segments, branch points, degrees and leaves; the printed point lists of the path shadows of N1 and N2; equation (1) for all 18 shadows. | every line `ok`, last line `RESULT: PASS (all checks passed)`, exit status 0 | a few seconds |
| Table 1 with facts (i) and (ii) in the proof of Lemma 5.1 | same run | The step numbers and the points A, B, C of the six rows, and both facts for all steps of the slab. | as above | same run |
| Lemma 5.1, examples | same run | Carries out the construction for 98 choices of the numbers of new branch points and checks the three shadows of the resulting lattice cycle; as a control, the construction without the detour over B must fail. These are examples, not a proof of the lemma. | as above | same run |
| Figures 3, 4, 5 and 7 | `python ub16_check.py --tikz` | Prints the shadow edges of N1, N2, E333, P234 and P244 as TikZ commands. | fifteen blocks of `\draw` commands | a few seconds |
| S1. Section 4.2: the search in [0,4]x[0,4]x[0,3] that found N1 | `python programs/cpsat_search.py --box 4,4,3 --bound brstar2 --time-limit 1150`, then `python programs/verify.py --box 4,4,3 --cycle "x1=path x2=path x3=[3,3] leaves=2,2,4 steps=54 example=(0,0,1) YzXXYxxZYzYZZyZyXYXzXZXzYzzyxZxxyXXzyXZyZZYxzYxyZxxyzz"` | Finds a lattice cycle with two path shadows whose third shadow is a tree with at most four leaves; `verify.py` checks that N1 is a solution of the same model. | `solver status FEASIBLE` and one cycle; which cycle is found differs from run to run; `VERIFY 1 cycles checked: all checks passed` | 912 s |
| S2. Section 4.2: the same in [0,3]x[0,3]x[0,4], which found N2 | `python programs/cpsat_search.py --box 3,3,4 --bound brstar2 --time-limit 1150`, then `python programs/verify.py --box 3,3,4 --cycle "x1=path x2=path x3=[4] leaves=2,2,4 steps=46 example=(0,0,0) XZXZxxZYXZYXyzXyzzzYxYXZYZyZxYZxzxyzYXXzyxzyxy"` | As S1, with N2. | As S1 | 760 s |
| The results for lattice cycles in Lean | see `lean/README.md` | Theorem 1.1, Corollary 1.2, Theorem 1.3 and Corollary 5.2 for finite triples, Lemma 5.1 (numbers of branch points), Theorem 5.3 and Corollary 6.3 with Table 2, for lattice cycles and their shadow graphs. The six cycles, Table 1 with facts (i) and (ii), equation (1) for every finite tree, the linear algebra of Corollary 3.2. | exit status 0; `#print axioms` lists at most `propext`, `Classical.choice`, `Quot.sound` | about 10 min in all, 4.5 GB of memory |

`ub16_check.py` first runs ten self-tests showing that its checks reject bad input (damaged strings, self-crossing polygons, shadows containing a cycle) and classify known examples correctly. The searches are not needed for any proof in the paper.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
