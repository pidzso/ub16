# Lean 4 formalization for "Leaves and branch points in the shadows of a cycle" (ub16.tex)

Lean 4 files, checked against Mathlib. The general results for lattice cycles are in two chains of files, `LowerBound1.lean` to `LowerBound7.lean` and `Construction1.lean` to `Construction10.lean`. The files are:

- `Basic.lean`: lattice walks and their shadow graphs.
- `LowerBound1.lean` to `LowerBound7.lean`: Theorem 1.1, Corollary 1.2, the "only if" part of Theorem 1.3 and the lower bounds of Corollary 6.3 and Table 2.
- `Construction1.lean` to `Construction10.lean`: Lemma 5.1, Theorem 5.3, Theorem 1.3 and Corollary 5.2.
- `Shadows.lean`: the lattice cycles N1, N2 (Proposition 4.1), E333 (Proposition 4.2), Simms' cycle (Observation 6.1), P234 and P244 (Proposition 6.2) as combinatorial statements about lattice walks and their shadow graphs; the instance facts used in Section 6; the facts (i) and (ii) about Table 1 in the proof of Lemma 5.1.
- `LeafFormula.lean`: equation (1) of Section 2 for every finite tree, and its consequences.
- `Directions.lean`: the linear algebra in the proof of Corollary 3.2.

Statement numbers are those of the compiled paper (`ub16.pdf`). The files `Shadows.lean`, `LeafFormula.lean` and `Directions.lean` end with `#print axioms` for all their theorems (`Shadows.lean` also for the three theorems of `Basic.lean` listed below), and `LowerBound6.lean`, `LowerBound7.lean` and `Construction10.lean` for the main theorems of the two chains; each of these depends on at most `propext`, `Classical.choice` and `Quot.sound`. The files contain no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. Finite checks use `decide +kernel`: the decision procedure is evaluated by the Lean kernel, not by compiled code.

In the Lean sources some identifiers use Unicode: the projections are the Greek letter pi with subscripts 1, 2, 3 (written `pi1`, `pi2`, `pi3` below), and the reals are Mathlib's `Real`. In the notation of the paper pi1, pi2, pi3 give the yz-, xz- and xy-shadow; `shadow1`, `shadow2`, `shadow3` in the theorem names refer to them in this order.

## What is proved

### Basic.lean and Shadows.lean (namespace `Shadows`)

Definitions. `P3` is Z x Z x Z and `P2` is Z x Z. A direction string is a `List Dir` with letters `X, Y, Z, x, y, z` (`Dir.move` adds or subtracts 1 in one coordinate); `parse` reads a printed string and drops spaces. `vertices p0 ds` is the list v_0, ..., v_{n-1}, `steps p0 ds` the list of steps (v_i, v_{i+1}), `finish p0 ds` the end point v_n. `IsLatticeCycle p0 ds n` means: `ds` has `n` letters, the walk is closed (`finish p0 ds = p0`) and v_0, ..., v_{n-1} are pairwise distinct; consecutive vertices differ by a unit coordinate vector by construction. `InBox p0 ds a b c`: all vertices lie in [0,a] x [0,b] x [0,c]. `pi1 (x,y,z) = (y,z)`, `pi2 (x,y,z) = (x,z)`, `pi3 (x,y,z) = (x,y)`. The shadow graph `shadowGraph pi p0 ds` is the Mathlib `SimpleGraph` whose vertices are the projected vertices (`shadowV`) and whose edges are the projected steps of positive length (`shadowE`, unordered pairs). `sdeg` is the degree in this graph (`shadow_degree` proves that it equals Mathlib's `SimpleGraph.degree`), `sLeaves` the set of vertices of degree 1, `sBranch` the set of vertices of degree at least 3, and `brStar` the sum of `sdeg - 2` over `sBranch`. A tree is Mathlib's `SimpleGraph.IsTree` (connected and acyclic). `IsPathShadow`: a tree with exactly two leaves and no branch point. `IsPathAlong ... L`: `L` has no repetition, the shadow vertices are the entries of `L` and the shadow edges are exactly the pairs of consecutive entries of `L`, so the shadow graph is the path through `L` in this order. `IsUnionOfChains ... chains`: the shadow vertices are the points of the listed chains and the shadow edges are exactly their consecutive pairs; each chain is a branch point followed by one of its arms (or the edge between two branch points).

| Lean name | Paper | Meaning |
|---|---|---|
| `shadow_connected` | Section 2 | for every walk and projection, any two shadow vertices are joined by a chain of shadow edges |
| `shadow_isTree` | Section 2 | if every shadow edge has both ends among the shadow vertices and #edges + 1 = #vertices, the shadow graph is a tree; the two conditions are checked by kernel computation for each shadow |
| `shadow_degree` | Section 2 | `sdeg` is the Mathlib degree in the shadow graph |
| `c_parse` for c = `simms`, `n1`, `n2`, `e333`, `p234`, `p244` | Sections 4, 6.1, 6.2 | each letter list equals the direction string as printed in the paper |
| `c_cycle` | same | lattice cycles with 24, 54, 46, 28, 34 and 44 steps from the printed start points (0,0,2), (0,0,1), (0,0,0), (0,1,0), (0,1,0) and (0,2,0) |
| `c_box` | same | the vertices lie in [0,2]^3 (and Simms' cycle passes through (1,1,1)), [0,4]x[0,4]x[0,3], [0,3]x[0,3]x[0,4], [0,2]x[0,2]x[0,3], [0,2]x[0,3]x[0,3], [0,3]x[0,3]x[0,4] |
| `c_shadowk_tree` (all 18 shadows) | same | the shadow graph is a tree |
| `n1_shadow1_data`, `n1_shadow2_data`, `n2_shadow1_data`, `n2_shadow2_data`, `p234_shadow1_data`, `p244_shadow1_data` | Sections 4.1, 4.2, 6.2 | the shadow graph is the path through the listed sequence of 18, 19, 16, 17, 14, 16 points (for N1 and N2 the sequence printed in the paper); its leaves are the first and the last point; it has no branch point |
| `n1_shadow1_path`, `n1_shadow2_path`, `n2_shadow1_path`, `n2_shadow2_path`, `p234_shadow1_path`, `p244_shadow1_path` | same | `IsPathShadow` |
| the other twelve `c_shadowk_data` | Sections 4, 6.1, 6.2 | numbers of vertices and edges as printed; vertex and edge sets equal to those of the listed arms; the set of branch points with their degrees and the set of leaves |
| `n2_shadow3_full`, `e333_shadow3_full` | Section 4.2, Figure 5 | the vertex set of the xy-shadow graph is all of {0,...,3}^2, resp. {0,1,2}^2 |
| `table_1_N1`, `table_1_N2` | Lemma 5.1, Table 1 | for each row (t,u,v), j, A, B, C and step numbers of Table 1: the three steps lie over A, B, C; fact (i): among all steps parallel to the t-axis in the slab j <= t <= j+1, exactly those over A and B have the u-coordinate of A, and exactly those over A and C have its v-coordinate; fact (ii): the uv-shadow contains the unit edges to the right of A and B and the one below C, and for N2 also the one above C |
| `proposition_4_1_N1`, `proposition_4_1_N2` | Proposition 4.1 | N1 (54 steps) and N2 (46 steps) are lattice cycles whose yz- and xz-shadow graphs are paths and whose xy-shadow graph is a tree with four leaves and exactly two branch points, both of degree 3 (N1), resp. a single branch point, of degree 4 (N2) |
| `proposition_4_2` | Proposition 4.2 | E333 (28 steps): the three shadow graphs are trees with exactly three leaves and a single branch point, of degree 3, each |
| `observation_6_1` | Observation 6.1 | Simms' cycle (24 steps): the three shadow graphs are trees with 1, 1 and 2 branch points, all of degree 3 |
| `proposition_6_2_P234`, `proposition_6_2_P244` | Proposition 6.2 | P234 (34 steps) and P244 (44 steps): the yz-shadow graph is a path, the xz- and xy-shadow graphs are trees with a single branch point each, of degrees 3 and 4 (P234), resp. 4 and 4 (P244) |
| `eq1_instances` | equation (1) | number of leaves = 2 + `brStar` for each of the 18 shadow graphs |
| `section_6_2_br` | Section 6.2 | N2, P234 and P244 satisfy the hypotheses of Theorem 9 of Bose et al. when every branch point counts once: three tree shadow graphs, the yz-shadow graph a path, at most one branch point in each of the other two |
| `section_6_2_weights` | Sections 6.2, 6.3 | the `brStar` values in the order yz, xz, xy are (0,0,2) for N2, (0,1,2) for P234, (0,2,2) for P244 and (0,0,2) for N1, whose xy-shadow graph has two branch points |
| `corollary_6_3_attained` | Corollary 6.3, Table 2 | total number of branch points and total `brStar`: 1 and 2 for N2, 2 and 2 for N1, 2 and 3 for P234, 3 and 3 for E333 |
| `leaf_triples` | Sections 1, 4, 6.2 | numbers of leaves (2,2,4) for N1 and N2, (3,3,3) for E333, (2,3,4) for P234, (2,4,4) for P244 |

### LowerBound and Construction files (namespace `LatticeCycles`)

A lattice cycle is a start point `p0` and a direction string `ds` with `IsLatticeCycle p0 ds n` and n >= 4. The three shadow graphs are those of `Basic.lean`, in the order yz, xz, xy. `num pi p0 ds k` is the number of shadow vertices of degree k, and `TreeWith pi p0 ds (p, q)` means that the shadow graph is a tree with exactly p vertices of degree 3 and q of degree 4. `Realized c1 c2 c3` means that some lattice cycle has `TreeWith` for `c1`, `c2`, `c3` in its three shadows.

| Lean name | File | Paper | Meaning |
|---|---|---|---|
| `theorem_1_1` | LowerBound6 | Theorem 1.1 | if the three shadow graphs of a lattice cycle are acyclic and one has two leaves, one of the other two has at least four |
| `corollary_1_2` | LowerBound7 | Corollary 1.2 | if they are acyclic and two of them have two leaves, the third has at least four |
| `theorem_1_3_only_if` | LowerBound7 | Theorem 1.3, "only if" | the three leaf counts are at least two, and one is at least four or all are three |
| `corollary_6_3_bounds` | LowerBound7 | Corollary 6.3, Table 2 | the lower bounds for the total number of branch points and the total weight (number of leaves minus six): 1 and 2 in general, 2 and 3 if at most one shadow is a path, 3 and 3 if none is; the cycles attaining them are in `corollary_6_3_attained` |
| `good_N1`, `good_N2` | Construction10 | Table 1 | there is a lattice cycle (N1, resp. N2, in the proof) with the numbers of branch points of Proposition 4.1 and, in each of the three directions, the three steps of Table 1 |
| `lemma_5_1` | Construction8 | Lemma 5.1 | from such a cycle, any numbers of branch points of degree 3 and, for N2, of degree 4 can be added to the three shadows independently; the numbers of leaves are those of trees with these branch points, and by `Good.realized` (Construction10) all shadows are trees |
| `card_sBranch` | Construction9 | Section 5.3 | every branch point of such a shadow has degree 3 or 4 |
| `theorem_5_3` | Construction10 | Theorem 5.3 | `Realized (p1,q1) (p2,q2) (p3,q3)` iff some 2 + p + 2q is at least 4 or all three are 3 |
| `theorem_1_3` | Construction10 | Theorem 1.3, finite triples | a, b, c are the leaf counts of the tree shadows of a lattice cycle iff all are at least 2, and one is at least 4 or all are 3 (in any order, not only a <= b <= c) |
| `corollary_5_2` | Construction10 | Corollary 5.2, finite triples | a, b, c are the numbers of branch points of the tree shadows of a lattice cycle iff they are not all zero |

`good_N1` and `good_N2` are written with subscript digits in the source.

### LeafFormula.lean (namespace `ShadowTrees`)

`G` is a simple graph on a finite type with `G.IsTree` and, where stated, at least one edge; `leaves G` is the set of vertices of degree 1 and `branchPoints G` the set of vertices of degree at least 3.

| Lean name | Paper | Meaning |
|---|---|---|
| `sum_degree_sub_two` | Section 2 | the sum of deg v - 2 over all vertices of a finite tree is -2 |
| `degree_pos` | Section 2 | with at least one edge, every vertex has degree at least 1 |
| `leaf_formula` | equation (1) | #leaves = 2 + sum over the branch points v of (deg v - 2) |
| `leaves_sub_two` | Section 2 (`br*`) | #leaves - 2 = sum over the branch points of (deg v - 2) |
| `two_le_card_leaves` | Section 2 | a finite tree has at least two leaves |
| `branchPoints_eq_empty_iff` | Section 2 | no branch point iff exactly two leaves |
| `card_branchPoints_le_sum`, `card_branchPoints_add_two_le` | Section 2 | #branch points <= sum of (deg - 2), so #branch points + 2 <= #leaves (`br` <= `br*`) |
| `card_branchPoints_of_degree_three` | Section 2 | if every branch point has degree 3, then #branch points + 2 = #leaves (the two counts agree) |
| `card_leaves_eq_three_iff` | Section 2 | exactly three leaves iff a single branch point, of degree 3 |

The paper states (1) for a finite tree as a metric space with a subdivision into arcs; by Lemma 2.1 its leaves and branch points, with their degrees, are those of the graph of the subdivision. These theorems are the graph statements; Lemma 2.1 is not formalized.

### Directions.lean (namespace `ShadowDirections`)

Points of R^3 are functions `Fin 3 -> Real`. `e i` is the i-th unit vector; `coordProj i u` sets coordinate i of u to 0 (the coordinate projection pi_i, whose image is the plane {x | x i = 0}). A plane H not parallel to v is a level set {h | phi h = c} of a linear functional phi with phi v != 0 (every plane of R^3 has this form, and it is parallel to v iff phi v = 0); `projAlong phi c v u = u - ((phi u - c) / phi v) v` is the point where the line u + R v meets H.

| Lean name | Paper | Meaning |
|---|---|---|
| `exists_aut` | proof of Corollary 3.2 | for linearly independent v1, v2, v3 there is a linear automorphism A of R^3 with A v_i = e_i |
| `projAlong_mem`, `projAlong_on_line`, `projAlong_unique` | Corollary 3.2, definition of p_i | `projAlong` lies in H and on u + R v, and is the only such point |
| `coordProj_eq_iff`, `coordProj_aut_eq_iff` | proof of Corollary 3.2 | pi_i x = pi_i y iff x - y is a multiple of e_i; if A v = e_i, then pi_i(A u) = pi_i(A w) iff u - w is a multiple of v |
| `corollary_3_2_linear` | proof of Corollary 3.2 | for linearly independent v_i and planes H_i not parallel to v_i there is A with A v_i = e_i such that for each i: p_i maps into H_i; p_i u = p_i w iff u - w is a multiple of v_i iff pi_i(A u) = pi_i(A w); M_i = pi_i o A restricted to H_i is injective and maps H_i onto the coordinate plane {x : x i = 0}; pi_i o A = M_i o p_i, hence pi_i(A(S)) = M_i(p_i(S)) for every set S |

## Lattice walks and shadow graphs versus shadows as point sets

In the paper a shadow is a point set in the plane, and degree, leaf, branch point, tree and path are defined for point sets (Section 2). The statements of `Shadows.lean` are about the combinatorial shadow graph of a lattice walk. The bridge is the paragraph "Shadows of polygonal and lattice cycles" at the end of Section 2: projected steps are lattice points or unit grid segments that meet only in lattice points, so the shadow is the drawing of the shadow graph, the shadow is a tree or a path iff the graph is, and its leaves and branch points, with their degrees, are those of the graph (via Lemma 2.1). That paragraph and Lemma 2.1 are not formalized. Likewise, `IsLatticeCycle` is the combinatorial condition (a closed walk with distinct vertices); that the union of its steps is a simple closed curve is not formalized (this needs n >= 4, which holds for the six cycles). So each graph statement of `Shadows.lean` and of the `LowerBound` and `Construction` files gives the corresponding point-set statement of the paper only together with that paragraph of Section 2. `LeafFormula.lean` is about graphs as well, and `Directions.lean` is linear algebra only.

## Not formalized

- Theorem 1.1 (with Lemma 3.1), Corollary 1.2, Theorem 1.3, Corollary 5.2 and Corollary 6.3 for cycles that are not lattice cycles, in particular all statements with infinitely many leaves or branch points.
- Lemma 2.1 and Lemma 2.2 (dendrites) and Appendix A.
- The paragraph of Section 2 identifying the shadow of a polygonal or lattice cycle with the drawing of its shadow graph, and the fact that a lattice cycle in the combinatorial sense is a simple closed curve.
- Corollary 3.2 beyond the linear algebra: that affine isomorphisms preserve paths, cycles and degrees, the application of Theorem 1.1 and Corollary 1.2, and the statement on three coplanar directions.
- That the construction of Lemma 5.1 keeps the position and the degree of every old branch point; only the numbers of branch points of degree 3 and 4 are formalized.
- The computer search of Section 4.2 and the figures.

## Versions

- Lean 4.36.0 (`leanprover/lean4:v4.36.0`).
- Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## How to re-check

In a Lake project that depends on this Mathlib revision and has its compiled cache, put the files in a folder `R/ub16/` of the project and create the folder `.lake/build/lib/lean/R/ub16/`. From the project folder, run for each file, in the order listed below,

    lake env lean -o .lake/build/lib/lean/R/ub16/NAME.olean R/ub16/NAME.lean

with `NAME` replaced by the file name without its ending. Each command exits with status 0; besides the `#print axioms` lines, a few files print style warnings of the Lean linter. `Shadows.lean` takes about 4 minutes and 4.5 GB of memory, each other file at most about a minute.

## Files

- In this order: `Basic.lean`, `LeafFormula.lean`, `Directions.lean`, `LowerBound1.lean` to `LowerBound7.lean`, `Construction1.lean` to `Construction10.lean`, `Shadows.lean`.
- `README.md`: this file.
