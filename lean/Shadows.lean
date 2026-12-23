/-
  "Leaves and branch points in the shadows of a cycle": the finite statements about the six
  lattice cycles of the paper (N1 and N2 of Proposition 4.1, E333 of Proposition 4.2, Simms'
  cycle of Observation 6.1, P234 and P244 of Proposition 6.2), the instance facts used in
  Section 6, and the facts (i) and (ii) about Table 1 in the proof of Lemma 5.1.

  A lattice cycle is a start point and a list of letters; its shadow graphs are the graphs whose
  vertices are the projected vertices and whose edges are the projected steps of positive length
  (Section 2 of the paper, last paragraph). All statements here are about these graphs; the
  paragraph of Section 2 that identifies the point-set shadow with the drawing of its shadow graph
  is not formalized. See README.md for the correspondence with the paper.
  The finite checks use `decide +kernel` (evaluation by the Lean kernel). The axioms used are
  printed at the end.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

namespace Shadows

/-! ## Lattice walks -/

/-- Points of `ℤ³`, written `(x, y, z)`. -/
abbrev P3 := ℤ × ℤ × ℤ
/-- Points of `ℤ²`. -/
abbrev P2 := ℤ × ℤ

/-- The six letters of a direction string. -/
inductive Dir | X | Y | Z | x | y | z
  deriving DecidableEq, Repr

open Dir

/-- `X, Y, Z` add `1` to `x, y, z`; `x, y, z` subtract `1`. -/
def Dir.move : Dir → P3 → P3
  | .X, (a, b, c) => (a + 1, b, c)
  | .Y, (a, b, c) => (a, b + 1, c)
  | .Z, (a, b, c) => (a, b, c + 1)
  | .x, (a, b, c) => (a - 1, b, c)
  | .y, (a, b, c) => (a, b - 1, c)
  | .z, (a, b, c) => (a, b, c - 1)

/-- Reading a letter of a printed direction string; a space gives `none`. -/
def Dir.ofChar : Char → Option Dir
  | 'X' => some .X | 'Y' => some .Y | 'Z' => some .Z
  | 'x' => some .x | 'y' => some .y | 'z' => some .z
  | _ => none

/-- Reading a printed direction string (spaces only group the letters). -/
def parse (s : String) : List Dir := s.toList.filterMap Dir.ofChar

/-- The vertices `v₀, …, v_{n-1}` of the walk with start `p` and `n` letters `ds`. -/
def vertices : P3 → List Dir → List P3
  | _, [] => []
  | p, d :: ds => p :: vertices (d.move p) ds

/-- The steps `(v₀,v₁), …, (v_{n-1},v_n)` of the walk. -/
def steps : P3 → List Dir → List (P3 × P3)
  | _, [] => []
  | p, d :: ds => (p, d.move p) :: steps (d.move p) ds

/-- The end point `v_n` of the walk. -/
def finish (p : P3) (ds : List Dir) : P3 := ds.foldl (fun q d => d.move q) p

/-- Start `p0` and direction string `ds` give a lattice cycle with `n` steps:
there are `n` letters, the walk is closed (`v_n = v₀`) and `v₀, …, v_{n-1}` are pairwise distinct.
(Consecutive vertices differ by a unit coordinate vector by construction.) -/
def IsLatticeCycle (p0 : P3) (ds : List Dir) (n : ℕ) : Prop :=
  ds.length = n ∧ finish p0 ds = p0 ∧ (vertices p0 ds).Nodup

instance (p0 : P3) (ds : List Dir) (n : ℕ) : Decidable (IsLatticeCycle p0 ds n) := by
  unfold IsLatticeCycle; infer_instance

/-- All vertices lie in the box `[0,a] × [0,b] × [0,c]`. -/
def InBox (p0 : P3) (ds : List Dir) (a b c : ℤ) : Prop :=
  ∀ v ∈ vertices p0 ds, 0 ≤ v.1 ∧ v.1 ≤ a ∧ 0 ≤ v.2.1 ∧ v.2.1 ≤ b ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ c

instance (p0 : P3) (ds : List Dir) (a b c : ℤ) : Decidable (InBox p0 ds a b c) := by
  unfold InBox; infer_instance

/-! ## Shadows -/

/-- `π₁` forgets `x`: points `(y, z)`, the `yz`-shadow. -/
def π₁ : P3 → P2 := fun p => (p.2.1, p.2.2)
/-- `π₂` forgets `y`: points `(x, z)`, the `xz`-shadow. -/
def π₂ : P3 → P2 := fun p => (p.1, p.2.2)
/-- `π₃` forgets `z`: points `(x, y)`, the `xy`-shadow. -/
def π₃ : P3 → P2 := fun p => (p.1, p.2.1)

/-- Vertex set of the shadow graph: the projected vertices. -/
def shadowV (π : P3 → P2) (p0 : P3) (ds : List Dir) : Finset P2 :=
  ((vertices p0 ds).map π).toFinset

/-- Edge set of the shadow graph: the projected steps of positive length,
as unordered pairs. -/
def shadowE (π : P3 → P2) (p0 : P3) (ds : List Dir) : Finset (Sym2 P2) :=
  (((steps p0 ds).map (fun ab => s(π ab.1, π ab.2))).filter (fun e => decide (¬ e.IsDiag))).toFinset

/-- Degree of `p` in the graph `(V, E)`: number of `q ∈ V` with `{p, q} ∈ E`. -/
def deg (V : Finset P2) (E : Finset (Sym2 P2)) (p : P2) : ℕ :=
  (V.filter (fun q => s(p, q) ∈ E)).card

/-- Leaves: vertices of degree `1`. -/
def leaves (V : Finset P2) (E : Finset (Sym2 P2)) : Finset P2 :=
  V.filter (fun p => deg V E p = 1)

/-- Branch points: vertices of degree at least `3`. -/
def branchPts (V : Finset P2) (E : Finset (Sym2 P2)) : Finset P2 :=
  V.filter (fun p => 3 ≤ deg V E p)

/-- The graph `(V, E)` as a Mathlib `SimpleGraph` on the vertex set `V`:
`a` and `b` are adjacent iff `a ≠ b` and `{a, b} ∈ E`. -/
def graphOf (V : Finset P2) (E : Finset (Sym2 P2)) : SimpleGraph {p // p ∈ V} where
  Adj a b := a.1 ≠ b.1 ∧ s(a.1, b.1) ∈ E
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (V : Finset P2) (E : Finset (Sym2 P2)) : DecidableRel (graphOf V E).Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 ≠ b.1 ∧ s(a.1, b.1) ∈ E))

/-- The shadow graph of the paper (end of Section 2): vertices are the projected vertices,
edges are the projected steps of positive length. -/
abbrev shadowGraph (π : P3 → P2) (p0 : P3) (ds : List Dir) :
    SimpleGraph {p // p ∈ shadowV π p0 ds} :=
  graphOf (shadowV π p0 ds) (shadowE π p0 ds)

/-- Degree of `p` in the shadow graph. -/
abbrev sdeg (π : P3 → P2) (p0 : P3) (ds : List Dir) (p : P2) : ℕ :=
  deg (shadowV π p0 ds) (shadowE π p0 ds) p

/-- Leaves of the shadow graph. -/
abbrev sLeaves (π : P3 → P2) (p0 : P3) (ds : List Dir) : Finset P2 :=
  leaves (shadowV π p0 ds) (shadowE π p0 ds)

/-- Branch points of the shadow graph. -/
abbrev sBranch (π : P3 → P2) (p0 : P3) (ds : List Dir) : Finset P2 :=
  branchPts (shadowV π p0 ds) (shadowE π p0 ds)

/-! ## General lemmas: from finite checks to Mathlib's `IsTree` -/

/-- List-level connectedness: any two vertices are joined by a chain of edges. -/
def Connected (V : Finset P2) (E : Finset (Sym2 P2)) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, Relation.ReflTransGen (fun a b => s(a, b) ∈ E) p q

theorem rtg_symm {R : P2 → P2 → Prop} (hR : ∀ a b, R a b → R b a) {a b : P2}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

theorem reach_aux (π : P3 → P2) (R : P2 → P2 → Prop) :
    ∀ (ds : List Dir) (p : P3),
      (∀ ab ∈ steps p ds, π ab.1 = π ab.2 ∨ R (π ab.1) (π ab.2)) →
      ∀ v ∈ vertices p ds, Relation.ReflTransGen R (π p) (π v) := by
  intro ds
  induction ds with
  | nil => intro p _ v hv; simp [vertices] at hv
  | cons d ds ih =>
    intro p h v hv
    simp only [vertices, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact Relation.ReflTransGen.refl
    · have h1 := ih (d.move p) (fun ab hab => h ab (by simp [steps, hab])) v hv
      have h0 := h (p, d.move p) (by simp [steps])
      rcases h0 with h0 | h0
      · have h0' : π p = π (d.move p) := h0
        rw [h0']; exact h1
      · exact Relation.ReflTransGen.head h0 h1

/-- The shadow graph of any lattice walk is connected (it is the image of the walk). -/
theorem shadow_connected (π : P3 → P2) (p0 : P3) (ds : List Dir) :
    Connected (shadowV π p0 ds) (shadowE π p0 ds) := by
  have key : ∀ v ∈ vertices p0 ds,
      Relation.ReflTransGen (fun a b => s(a, b) ∈ shadowE π p0 ds) (π p0) (π v) := by
    apply reach_aux
    intro ab hab
    by_cases h : π ab.1 = π ab.2
    · exact Or.inl h
    · refine Or.inr ?_
      simp only [shadowE, List.mem_toFinset, List.mem_filter, List.mem_map]
      exact ⟨⟨ab, hab, rfl⟩, by simpa using h⟩
  have hsymm : ∀ a b : P2, s(a, b) ∈ shadowE π p0 ds → s(b, a) ∈ shadowE π p0 ds := by
    intro a b h; rw [Sym2.eq_swap]; exact h
  intro p hp q hq
  simp only [shadowV, List.mem_toFinset, List.mem_map] at hp hq
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  exact (rtg_symm hsymm (key v hv)).trans (key w hw)

theorem shadowE_not_isDiag (π : P3 → P2) (p0 : P3) (ds : List Dir) :
    ∀ e ∈ shadowE π p0 ds, ¬ e.IsDiag := by
  intro e he
  simp only [shadowE, List.mem_toFinset, List.mem_filter] at he
  simpa using he.2

section Bridge

variable {V : Finset P2} {E : Finset (Sym2 P2)}

theorem graphOf_reachable (hEV : E ⊆ V.sym2) {x y : P2} (hy : y ∈ V)
    (h : Relation.ReflTransGen (fun a b => s(a, b) ∈ E) x y) :
    ∀ hx : x ∈ V, (graphOf V E).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro hx; exact SimpleGraph.Reachable.refl _
  | @head a b hab hbc ih =>
    intro hx
    have hb : b ∈ V := Finset.mem_sym2_iff.mp (hEV hab) _ (Sym2.mem_mk_right _ _)
    by_cases hne : a = b
    · subst hne; exact ih hx
    · exact (SimpleGraph.Adj.reachable
        (show (graphOf V E).Adj ⟨a, hx⟩ ⟨b, hb⟩ from ⟨hne, hab⟩)).trans (ih hb)

theorem graphOf_card_edges (hEV : E ⊆ V.sym2) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    Nat.card (graphOf V E).edgeSet = E.card := by
  have hmem : ∀ e : Sym2 {p // p ∈ V}, e ∈ (graphOf V E).edgeSet →
      Sym2.map Subtype.val e ∈ E := by
    intro e
    induction e using Sym2.ind with
    | _ a b => intro he; exact ((SimpleGraph.mem_edgeSet _).mp he).2
  let f : (graphOf V E).edgeSet → {e // e ∈ E} :=
    fun e => ⟨Sym2.map Subtype.val e.1, hmem e.1 e.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hV := Finset.mem_sym2_iff.mp (hEV he)
        have ha : a ∈ V := hV a (Sym2.mem_mk_left _ _)
        have hb : b ∈ V := hV b (Sym2.mem_mk_right _ _)
        have hne : a ≠ b := fun h => hdiag _ he (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
        exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), (SimpleGraph.mem_edgeSet _).mpr ⟨hne, he⟩⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  simp

/-- A finite graph `(V, E)` with `V ≠ ∅`, all edges non-degenerate with both ends in `V`,
connected, and `|E| + 1 = |V|`, is a tree in Mathlib's sense (connected and acyclic). -/
theorem graphOf_isTree (hconn : Connected V E) (hEV : E ⊆ V.sym2)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hcard : E.card + 1 = V.card) :
    (graphOf V E).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hne : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have : Nonempty {p // p ∈ V} := ⟨⟨p, hp⟩⟩
    exact SimpleGraph.Connected.mk
      (fun a b => graphOf_reachable hEV b.2 (hconn a.1 a.2 b.1 b.2) a.2)
  · rw [graphOf_card_edges hEV hdiag, hcard]
    simp

/-- The list-level degree `deg` is the Mathlib degree of the graph `graphOf V E`. -/
theorem graphOf_degree (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (v : {p // p ∈ V}) :
    (graphOf V E).degree v = deg V E v.1 := by
  unfold SimpleGraph.degree deg
  rw [SimpleGraph.neighborFinset_eq_filter]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hne : v.1 ≠ q := fun h => hdiag _ hq'.2 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    exact ⟨⟨q, hq'.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hne, hq'.2⟩, rfl⟩

end Bridge

/-- The decidable part of "the shadow graph is a tree": every edge has both ends among the
projected vertices, and `|E| + 1 = |V|`. Connectedness holds for every walk (`shadow_connected`). -/
theorem shadow_isTree (π : P3 → P2) (p0 : P3) (ds : List Dir)
    (hEV : shadowE π p0 ds ⊆ (shadowV π p0 ds).sym2)
    (hcard : (shadowE π p0 ds).card + 1 = (shadowV π p0 ds).card) :
    (shadowGraph π p0 ds).IsTree :=
  graphOf_isTree (shadow_connected π p0 ds) hEV (shadowE_not_isDiag π p0 ds) hcard

/-- The Mathlib degree of a vertex of the shadow graph equals `sdeg`. -/
theorem shadow_degree (π : P3 → P2) (p0 : P3) (ds : List Dir)
    (v : {p // p ∈ shadowV π p0 ds}) :
    (shadowGraph π p0 ds).degree v = sdeg π p0 ds v.1 :=
  graphOf_degree (shadowE_not_isDiag π p0 ds) v

/-- The unordered pairs of consecutive entries of a list of points. -/
def consecutive (L : List P2) : List (Sym2 P2) :=
  (L.zip L.tail).map (fun ab => s(ab.1, ab.2))

/-- The shadow graph is the path that runs through the points of `L` in this order:
`L` has no repetition, the shadow vertices are the entries of `L`, and the shadow edges are
exactly the pairs of consecutive entries of `L`. -/
def IsPathAlong (π : P3 → P2) (p0 : P3) (ds : List Dir) (L : List P2) : Prop :=
  L.Nodup ∧ shadowV π p0 ds = L.toFinset ∧ shadowE π p0 ds = (consecutive L).toFinset

instance (π : P3 → P2) (p0 : P3) (ds : List Dir) (L : List P2) :
    Decidable (IsPathAlong π p0 ds L) := by
  unfold IsPathAlong; infer_instance

/-- The shadow graph is the union of the listed chains of points: the shadow vertices are the
listed points and the shadow edges are exactly the pairs of consecutive points of the chains. -/
def IsUnionOfChains (π : P3 → P2) (p0 : P3) (ds : List Dir) (chains : List (List P2)) : Prop :=
  shadowV π p0 ds = chains.flatten.toFinset ∧
  shadowE π p0 ds = (chains.flatMap consecutive).toFinset

instance (π : P3 → P2) (p0 : P3) (ds : List Dir) (chains : List (List P2)) :
    Decidable (IsUnionOfChains π p0 ds chains) := by
  unfold IsUnionOfChains; infer_instance

/-- The shadow graph is a path: a tree with exactly two leaves and no vertex of degree `≥ 3`. -/
def IsPathShadow (π : P3 → P2) (p0 : P3) (ds : List Dir) : Prop :=
  (shadowGraph π p0 ds).IsTree ∧ (sLeaves π p0 ds).card = 2 ∧ sBranch π p0 ds = ∅

/-- The count `br*` of a shadow graph: the sum of `deg - 2` over its branch points
(Section 2 of the paper; a branch point of degree `k` has weight `k - 2`). -/
def brStar (π : P3 → P2) (p0 : P3) (ds : List Dir) : ℕ :=
  ∑ p ∈ sBranch π p0 ds, (sdeg π p0 ds p - 2)

/-! ## Simms' cycle -/

def simmsStart : P3 := (0, 0, 2)

/-- Direction string as printed in the paper: `YXXyzz YxYXZZ xzyxYz yyZXZx` -/
def simmsDirs : List Dir := [
  Y, X, X, y, z, z,
  Y, x, Y, X, Z, Z,
  x, z, y, x, Y, z,
  y, y, Z, X, Z, x
]

/-- The list `simmsDirs` is the printed direction string. -/
theorem simms_parse :
    parse "YXXyzz YxYXZZ xzyxYz yyZXZx" = simmsDirs := by
  decide +kernel

/-- A lattice cycle with 24 steps. -/
theorem simms_cycle : IsLatticeCycle simmsStart simmsDirs 24 := by decide +kernel

theorem simms_box : InBox simmsStart simmsDirs 2 2 2 ∧ (1, 1, 1) ∈ vertices simmsStart simmsDirs := by
  decide +kernel

theorem simms_shadow1_tree : (shadowGraph π₁ simmsStart simmsDirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `yz`-shadow: each chain starts at a branch point and is
followed by one of its arms (or is the edge between the two branch points). -/
def simmsChains1 : List (List P2) := [
  [(2, 1), (1, 1)],
  [(2, 1), (2, 2)],
  [(2, 1), (2, 0), (1, 0), (0, 0), (0, 1), (0, 2), (1, 2)]
]

theorem simms_shadow1_data :
    (shadowV π₁ simmsStart simmsDirs).card = 9 ∧
    (shadowE π₁ simmsStart simmsDirs).card = 8 ∧
    IsUnionOfChains π₁ simmsStart simmsDirs simmsChains1 ∧
    sBranch π₁ simmsStart simmsDirs = {(2, 1)} ∧
    sdeg π₁ simmsStart simmsDirs (2, 1) = 3 ∧
    sLeaves π₁ simmsStart simmsDirs = {(1, 1), (1, 2), (2, 2)} := by
  decide +kernel

theorem simms_shadow2_tree : (shadowGraph π₂ simmsStart simmsDirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xz`-shadow: each chain starts at a branch point and is
followed by one of its arms (or is the edge between the two branch points). -/
def simmsChains2 : List (List P2) := [
  [(1, 2), (0, 2)],
  [(1, 2), (1, 1), (0, 1), (0, 0)],
  [(1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]
]

theorem simms_shadow2_data :
    (shadowV π₂ simmsStart simmsDirs).card = 9 ∧
    (shadowE π₂ simmsStart simmsDirs).card = 8 ∧
    IsUnionOfChains π₂ simmsStart simmsDirs simmsChains2 ∧
    sBranch π₂ simmsStart simmsDirs = {(1, 2)} ∧
    sdeg π₂ simmsStart simmsDirs (1, 2) = 3 ∧
    sLeaves π₂ simmsStart simmsDirs = {(0, 0), (0, 2), (1, 0)} := by
  decide +kernel

theorem simms_shadow3_tree : (shadowGraph π₃ simmsStart simmsDirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xy`-shadow: each chain starts at a branch point and is
followed by one of its arms (or is the edge between the two branch points). -/
def simmsChains3 : List (List P2) := [
  [(0, 1), (1, 1)],
  [(0, 1), (0, 0), (1, 0)],
  [(0, 1), (0, 2)],
  [(1, 1), (1, 2), (2, 2)],
  [(1, 1), (2, 1), (2, 0)]
]

theorem simms_shadow3_data :
    (shadowV π₃ simmsStart simmsDirs).card = 9 ∧
    (shadowE π₃ simmsStart simmsDirs).card = 8 ∧
    IsUnionOfChains π₃ simmsStart simmsDirs simmsChains3 ∧
    sBranch π₃ simmsStart simmsDirs = {(0, 1), (1, 1)} ∧
    sdeg π₃ simmsStart simmsDirs (0, 1) = 3 ∧
    sdeg π₃ simmsStart simmsDirs (1, 1) = 3 ∧
    sLeaves π₃ simmsStart simmsDirs = {(0, 2), (1, 0), (2, 0), (2, 2)} := by
  decide +kernel

/-! ## The cycle N1 -/

def n1Start : P3 := (0, 0, 1)

/-- Direction string as printed in the paper: `YzXXYx xZYzYZ ZyZyXY XzXZXz YzzyxZ xxyXXz yXZyZZ YxzYxy Zxxyzz` -/
def n1Dirs : List Dir := [
  Y, z, X, X, Y, x,
  x, Z, Y, z, Y, Z,
  Z, y, Z, y, X, Y,
  X, z, X, Z, X, z,
  Y, z, z, y, x, Z,
  x, x, y, X, X, z,
  y, X, Z, y, Z, Z,
  Y, x, z, Y, x, y,
  Z, x, x, y, z, z
]

/-- The list `n1Dirs` is the printed direction string. -/
theorem n1_parse :
    parse "YzXXYx xZYzYZ ZyZyXY XzXZXz YzzyxZ xxyXXz yXZyZZ YxzYxy Zxxyzz" = n1Dirs := by
  decide +kernel

/-- A lattice cycle with 54 steps. -/
theorem n1_cycle : IsLatticeCycle n1Start n1Dirs 54 := by decide +kernel

theorem n1_box : InBox n1Start n1Dirs 4 4 3 := by
  decide +kernel

theorem n1_shadow1_tree : (shadowGraph π₁ n1Start n1Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The points of the `yz`-shadow of this cycle, in the order printed in the paper. -/
def n1Path1 : List P2 := [
  (2, 2), (1, 2), (1, 3), (0, 3), (0, 2), (0, 1), (1, 1), (1, 0), (2, 0),
  (2, 1), (3, 1), (3, 0), (4, 0), (4, 1), (4, 2), (3, 2), (3, 3), (2, 3)
]

theorem n1_shadow1_data :
    IsPathAlong π₁ n1Start n1Dirs n1Path1 ∧
    n1Path1.length = 18 ∧
    sLeaves π₁ n1Start n1Dirs = {(2, 2), (2, 3)} ∧
    sBranch π₁ n1Start n1Dirs = ∅ := by
  decide +kernel

theorem n1_shadow1_path : IsPathShadow π₁ n1Start n1Dirs :=
  ⟨n1_shadow1_tree, by decide +kernel⟩

theorem n1_shadow2_tree : (shadowGraph π₂ n1Start n1Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The points of the `xz`-shadow of this cycle, in the order printed in the paper. -/
def n1Path2 : List P2 := [
  (1, 1), (2, 1), (3, 1), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (3, 3),
  (3, 2), (2, 2), (2, 3), (1, 3), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0),
  (2, 0)
]

theorem n1_shadow2_data :
    IsPathAlong π₂ n1Start n1Dirs n1Path2 ∧
    n1Path2.length = 19 ∧
    sLeaves π₂ n1Start n1Dirs = {(1, 1), (2, 0)} ∧
    sBranch π₂ n1Start n1Dirs = ∅ := by
  decide +kernel

theorem n1_shadow2_path : IsPathShadow π₂ n1Start n1Dirs :=
  ⟨n1_shadow2_tree, by decide +kernel⟩

theorem n1_shadow3_tree : (shadowGraph π₃ n1Start n1Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xy`-shadow: each chain starts at a branch point and is
followed by one of its arms (or is the edge between the two branch points). -/
def n1Chains3 : List (List P2) := [
  [(1, 2), (2, 2)],
  [(1, 2), (0, 2), (0, 3), (0, 4)],
  [(1, 2), (1, 3), (2, 3), (3, 3), (4, 3), (4, 4)],
  [(2, 2), (2, 1), (1, 1), (0, 1), (0, 0)],
  [(2, 2), (3, 2), (3, 1), (4, 1), (4, 0)]
]

theorem n1_shadow3_data :
    (shadowV π₃ n1Start n1Dirs).card = 18 ∧
    (shadowE π₃ n1Start n1Dirs).card = 17 ∧
    IsUnionOfChains π₃ n1Start n1Dirs n1Chains3 ∧
    sBranch π₃ n1Start n1Dirs = {(1, 2), (2, 2)} ∧
    sdeg π₃ n1Start n1Dirs (1, 2) = 3 ∧
    sdeg π₃ n1Start n1Dirs (2, 2) = 3 ∧
    sLeaves π₃ n1Start n1Dirs = {(0, 0), (0, 4), (4, 0), (4, 4)} := by
  decide +kernel

/-! ## The cycle N2 -/

def n2Start : P3 := (0, 0, 0)

/-- Direction string as printed in the paper: `XZXZxx ZYXZYX yzXyzz zYxYXZ YZyZxY Zxzxyz YXXzyx zyxy` -/
def n2Dirs : List Dir := [
  X, Z, X, Z, x, x,
  Z, Y, X, Z, Y, X,
  y, z, X, y, z, z,
  z, Y, x, Y, X, Z,
  Y, Z, y, Z, x, Y,
  Z, x, z, x, y, z,
  Y, X, X, z, y, x,
  z, y, x, y
]

/-- The list `n2Dirs` is the printed direction string. -/
theorem n2_parse :
    parse "XZXZxx ZYXZYX yzXyzz zYxYXZ YZyZxY Zxzxyz YXXzyx zyxy" = n2Dirs := by
  decide +kernel

/-- A lattice cycle with 46 steps. -/
theorem n2_cycle : IsLatticeCycle n2Start n2Dirs 46 := by decide +kernel

theorem n2_box : InBox n2Start n2Dirs 3 3 4 := by
  decide +kernel

theorem n2_shadow1_tree : (shadowGraph π₁ n2Start n2Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The points of the `yz`-shadow of this cycle, in the order printed in the paper. -/
def n2Path1 : List P2 := [
  (2, 4), (1, 4), (1, 3), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0),
  (2, 1), (3, 1), (3, 2), (2, 2), (2, 3), (3, 3), (3, 4)
]

theorem n2_shadow1_data :
    IsPathAlong π₁ n2Start n2Dirs n2Path1 ∧
    n2Path1.length = 16 ∧
    sLeaves π₁ n2Start n2Dirs = {(2, 4), (3, 4)} ∧
    sBranch π₁ n2Start n2Dirs = ∅ := by
  decide +kernel

theorem n2_shadow1_path : IsPathShadow π₁ n2Start n2Dirs :=
  ⟨n2_shadow1_tree, by decide +kernel⟩

theorem n2_shadow2_tree : (shadowGraph π₂ n2Start n2Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The points of the `xz`-shadow of this cycle, in the order printed in the paper. -/
def n2Path2 : List P2 := [
  (0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (1, 2), (0, 2), (0, 3), (1, 3),
  (1, 4), (2, 4), (2, 3), (3, 3), (3, 2), (3, 1), (3, 0), (2, 0)
]

theorem n2_shadow2_data :
    IsPathAlong π₂ n2Start n2Dirs n2Path2 ∧
    n2Path2.length = 17 ∧
    sLeaves π₂ n2Start n2Dirs = {(0, 0), (2, 0)} ∧
    sBranch π₂ n2Start n2Dirs = ∅ := by
  decide +kernel

theorem n2_shadow2_path : IsPathShadow π₂ n2Start n2Dirs :=
  ⟨n2_shadow2_tree, by decide +kernel⟩

theorem n2_shadow3_tree : (shadowGraph π₃ n2Start n2Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xy`-shadow: each chain starts at a branch point and is
followed by one of its arms (or is the edge between the two branch points). -/
def n2Chains3 : List (List P2) := [
  [(2, 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0), (2, 0)],
  [(2, 2), (2, 3), (1, 3), (0, 3), (0, 2)],
  [(2, 2), (2, 1), (3, 1), (3, 0)],
  [(2, 2), (3, 2), (3, 3)]
]

theorem n2_shadow3_data :
    (shadowV π₃ n2Start n2Dirs).card = 16 ∧
    (shadowE π₃ n2Start n2Dirs).card = 15 ∧
    IsUnionOfChains π₃ n2Start n2Dirs n2Chains3 ∧
    sBranch π₃ n2Start n2Dirs = {(2, 2)} ∧
    sdeg π₃ n2Start n2Dirs (2, 2) = 4 ∧
    sLeaves π₃ n2Start n2Dirs = {(2, 0), (0, 2), (3, 0), (3, 3)} := by
  decide +kernel

/-- N2's `xy`-shadow uses all 16 points of `{0,1,2,3}²`. -/
theorem n2_shadow3_full :
    shadowV π₃ n2Start n2Dirs = Finset.Icc (0 : ℤ) 3 ×ˢ Finset.Icc (0 : ℤ) 3 := by
  decide +kernel

/-! ## The cycle E333 -/

def e333Start : P3 := (0, 1, 0)

/-- Direction string as printed in the paper: `XYxZZX zXzyZy xZZXzY ZYxyzx yzYz` -/
def e333Dirs : List Dir := [
  X, Y, x, Z, Z, X,
  z, X, z, y, Z, y,
  x, Z, Z, X, z, Y,
  Z, Y, x, y, z, x,
  y, z, Y, z
]

/-- The list `e333Dirs` is the printed direction string. -/
theorem e333_parse : parse "XYxZZX zXzyZy xZZXzY ZYxyzx yzYz" = e333Dirs := by
  decide +kernel

/-- A lattice cycle with 28 steps. -/
theorem e333_cycle : IsLatticeCycle e333Start e333Dirs 28 := by decide +kernel

theorem e333_box : InBox e333Start e333Dirs 2 2 3 := by
  decide +kernel

theorem e333_shadow1_tree : (shadowGraph π₁ e333Start e333Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `yz`-shadow: the branch point followed by each of its arms. -/
def e333Chains1 : List (List P2) := [
  [(0, 2), (0, 3)],
  [(0, 2), (1, 2), (1, 3), (2, 3)],
  [(0, 2), (0, 1), (1, 1), (1, 0), (2, 0), (2, 1), (2, 2)]
]

theorem e333_shadow1_data :
    (shadowV π₁ e333Start e333Dirs).card = 11 ∧
    (shadowE π₁ e333Start e333Dirs).card = 10 ∧
    IsUnionOfChains π₁ e333Start e333Dirs e333Chains1 ∧
    sBranch π₁ e333Start e333Dirs = {(0, 2)} ∧
    sdeg π₁ e333Start e333Dirs (0, 2) = 3 ∧
    sLeaves π₁ e333Start e333Dirs = {(0, 3), (2, 3), (2, 2)} := by
  decide +kernel

theorem e333_shadow2_tree : (shadowGraph π₂ e333Start e333Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xz`-shadow: the branch point followed by each of its arms. -/
def e333Chains2 : List (List P2) := [
  [(1, 2), (0, 2), (0, 1), (0, 0), (1, 0)],
  [(1, 2), (1, 1), (2, 1), (2, 0)],
  [(1, 2), (1, 3), (2, 3), (2, 2)]
]

theorem e333_shadow2_data :
    (shadowV π₂ e333Start e333Dirs).card = 11 ∧
    (shadowE π₂ e333Start e333Dirs).card = 10 ∧
    IsUnionOfChains π₂ e333Start e333Dirs e333Chains2 ∧
    sBranch π₂ e333Start e333Dirs = {(1, 2)} ∧
    sdeg π₂ e333Start e333Dirs (1, 2) = 3 ∧
    sLeaves π₂ e333Start e333Dirs = {(1, 0), (2, 0), (2, 2)} := by
  decide +kernel

theorem e333_shadow3_tree : (shadowGraph π₃ e333Start e333Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xy`-shadow: the branch point followed by each of its arms. -/
def e333Chains3 : List (List P2) := [
  [(1, 2), (0, 2)],
  [(1, 2), (1, 1), (0, 1), (0, 0)],
  [(1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]
]

theorem e333_shadow3_data :
    (shadowV π₃ e333Start e333Dirs).card = 9 ∧
    (shadowE π₃ e333Start e333Dirs).card = 8 ∧
    IsUnionOfChains π₃ e333Start e333Dirs e333Chains3 ∧
    sBranch π₃ e333Start e333Dirs = {(1, 2)} ∧
    sdeg π₃ e333Start e333Dirs (1, 2) = 3 ∧
    sLeaves π₃ e333Start e333Dirs = {(0, 2), (0, 0), (1, 0)} := by
  decide +kernel

/-- E333's `xy`-shadow uses all 9 points of `{0,1,2}²`. -/
theorem e333_shadow3_full :
    shadowV π₃ e333Start e333Dirs = Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 := by
  decide +kernel

/-! ## The cycle P234 -/

def p234Start : P3 := (0, 1, 0)

/-- Direction string as printed in the paper: `XYxYZZ ZyXzyX YZYzxz XzyyZx yZZYxy zzYz` -/
def p234Dirs : List Dir := [
  X, Y, x, Y, Z, Z,
  Z, y, X, z, y, X,
  Y, Z, Y, z, x, z,
  X, z, y, y, Z, x,
  y, Z, Z, Y, x, y,
  z, z, Y, z
]

/-- The list `p234Dirs` is the printed direction string. -/
theorem p234_parse : parse "XYxYZZ ZyXzyX YZYzxz XzyyZx yZZYxy zzYz" = p234Dirs := by
  decide +kernel

/-- A lattice cycle with 34 steps. -/
theorem p234_cycle : IsLatticeCycle p234Start p234Dirs 34 := by decide +kernel

theorem p234_box : InBox p234Start p234Dirs 2 3 3 := by
  decide +kernel

theorem p234_shadow1_tree : (shadowGraph π₁ p234Start p234Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The points of the `yz`-shadow of this cycle, in order (the first panel of Figure 7). -/
def p234Path1 : List P2 := [
  (1, 2), (2, 2), (2, 3), (3, 3), (3, 2), (3, 1), (3, 0),
  (2, 0), (1, 0), (1, 1), (0, 1), (0, 2), (0, 3), (1, 3)
]

theorem p234_shadow1_data :
    IsPathAlong π₁ p234Start p234Dirs p234Path1 ∧
    p234Path1.length = 14 ∧
    sLeaves π₁ p234Start p234Dirs = {(1, 2), (1, 3)} ∧
    sBranch π₁ p234Start p234Dirs = ∅ := by
  decide +kernel

theorem p234_shadow1_path : IsPathShadow π₁ p234Start p234Dirs :=
  ⟨p234_shadow1_tree, by decide +kernel⟩

theorem p234_shadow2_tree : (shadowGraph π₂ p234Start p234Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xz`-shadow: the branch point followed by each of its arms. -/
def p234Chains2 : List (List P2) := [
  [(1, 2), (2, 2), (2, 3)],
  [(1, 2), (1, 1), (2, 1), (2, 0)],
  [(1, 2), (1, 3), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0)]
]

theorem p234_shadow2_data :
    (shadowV π₂ p234Start p234Dirs).card = 12 ∧
    (shadowE π₂ p234Start p234Dirs).card = 11 ∧
    IsUnionOfChains π₂ p234Start p234Dirs p234Chains2 ∧
    sBranch π₂ p234Start p234Dirs = {(1, 2)} ∧
    sdeg π₂ p234Start p234Dirs (1, 2) = 3 ∧
    sLeaves π₂ p234Start p234Dirs = {(2, 3), (2, 0), (1, 0)} := by
  decide +kernel

theorem p234_shadow3_tree : (shadowGraph π₃ p234Start p234Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xy`-shadow: the branch point followed by each of its arms. -/
def p234Chains3 : List (List P2) := [
  [(1, 1), (1, 0)],
  [(1, 1), (0, 1), (0, 0)],
  [(1, 1), (1, 2), (0, 2), (0, 3)],
  [(1, 1), (2, 1), (2, 2), (2, 3), (1, 3)]
]

theorem p234_shadow3_data :
    (shadowV π₃ p234Start p234Dirs).card = 11 ∧
    (shadowE π₃ p234Start p234Dirs).card = 10 ∧
    IsUnionOfChains π₃ p234Start p234Dirs p234Chains3 ∧
    sBranch π₃ p234Start p234Dirs = {(1, 1)} ∧
    sdeg π₃ p234Start p234Dirs (1, 1) = 4 ∧
    sLeaves π₃ p234Start p234Dirs = {(1, 0), (0, 0), (0, 3), (1, 3)} := by
  decide +kernel

/-! ## The cycle P244 -/

def p244Start : P3 := (0, 2, 0)

/-- Direction string as printed in the paper: `YZZyZZ Xyxyzz zzYXZY XXyxzy ZZxZXZ YXYxzx zYXzxz yx` -/
def p244Dirs : List Dir := [
  Y, Z, Z, y, Z, Z,
  X, y, x, y, z, z,
  z, z, Y, X, Z, Y,
  X, X, y, x, z, y,
  Z, Z, x, Z, X, Z,
  Y, X, Y, x, z, x,
  z, Y, X, z, x, z,
  y, x
]

/-- The list `p244Dirs` is the printed direction string. -/
theorem p244_parse :
    parse "YZZyZZ Xyxyzz zzYXZY XXyxzy ZZxZXZ YXYxzx zYXzxz yx" = p244Dirs := by
  decide +kernel

/-- A lattice cycle with 44 steps. -/
theorem p244_cycle : IsLatticeCycle p244Start p244Dirs 44 := by decide +kernel

theorem p244_box : InBox p244Start p244Dirs 3 3 4 := by
  decide +kernel

theorem p244_shadow1_tree : (shadowGraph π₁ p244Start p244Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The points of the `yz`-shadow of this cycle, in order (the first panel of the second row of
Figure 7). -/
def p244Path1 : List P2 := [
  (2, 0), (3, 0), (3, 1), (3, 2), (2, 2), (2, 3), (2, 4), (1, 4),
  (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (1, 1), (2, 1)
]

theorem p244_shadow1_data :
    IsPathAlong π₁ p244Start p244Dirs p244Path1 ∧
    p244Path1.length = 16 ∧
    sLeaves π₁ p244Start p244Dirs = {(2, 0), (2, 1)} ∧
    sBranch π₁ p244Start p244Dirs = ∅ := by
  decide +kernel

theorem p244_shadow1_path : IsPathShadow π₁ p244Start p244Dirs :=
  ⟨p244_shadow1_tree, by decide +kernel⟩

theorem p244_shadow2_tree : (shadowGraph π₂ p244Start p244Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xz`-shadow as drawn in Figure 7: the branch point followed by each of its arms. -/
def p244Chains2 : List (List P2) := [
  [(2, 1), (2, 0)],
  [(2, 1), (3, 1)],
  [(2, 1), (1, 1), (1, 0), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4)],
  [(2, 1), (2, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]
]

theorem p244_shadow2_data :
    (shadowV π₂ p244Start p244Dirs).card = 17 ∧
    (shadowE π₂ p244Start p244Dirs).card = 16 ∧
    IsUnionOfChains π₂ p244Start p244Dirs p244Chains2 ∧
    sBranch π₂ p244Start p244Dirs = {(2, 1)} ∧
    sdeg π₂ p244Start p244Dirs (2, 1) = 4 ∧
    sLeaves π₂ p244Start p244Dirs = {(2, 0), (3, 1), (1, 4), (3, 4)} := by
  decide +kernel

theorem p244_shadow3_tree : (shadowGraph π₃ p244Start p244Dirs).IsTree :=
  shadow_isTree _ _ _ (by decide +kernel) (by decide +kernel)

/-- The `xy`-shadow as drawn in Figure 7: the branch point followed by each of its arms. -/
def p244Chains3 : List (List P2) := [
  [(1, 2), (1, 1), (0, 1), (0, 0)],
  [(1, 2), (0, 2), (0, 3)],
  [(1, 2), (1, 3), (2, 3)],
  [(1, 2), (2, 2), (3, 2), (3, 1), (2, 1), (2, 0), (1, 0)]
]

theorem p244_shadow3_data :
    (shadowV π₃ p244Start p244Dirs).card = 14 ∧
    (shadowE π₃ p244Start p244Dirs).card = 13 ∧
    IsUnionOfChains π₃ p244Start p244Dirs p244Chains3 ∧
    sBranch π₃ p244Start p244Dirs = {(1, 2)} ∧
    sdeg π₃ p244Start p244Dirs (1, 2) = 4 ∧
    sLeaves π₃ p244Start p244Dirs = {(0, 0), (0, 3), (2, 3), (1, 0)} := by
  decide +kernel

/-! ## Table 1: the steps used in the proof of Lemma 5.1 -/

/-- Coordinate `0`, `1`, `2` of a point is `x`, `y`, `z`. -/
def coord : Fin 3 → P3 → ℤ
  | 0, p => p.1
  | 1, p => p.2.1
  | 2, p => p.2.2

/-- The shadow in the coordinates `(u, v)`. -/
def projUV (u v : Fin 3) : P3 → P2 := fun p => (coord u p, coord v p)

/-- The steps parallel to the `t`-axis in the slab `j ≤ t ≤ j + 1`, each as its number (counted
from `1`) and the point `(u, v)` over which it lies. -/
def slabSteps (t u v : Fin 3) (j : ℤ) (p0 : P3) (ds : List Dir) : List (ℕ × P2) :=
  (steps p0 ds).zipIdx.filterMap fun s =>
    if coord t s.1.1 ≠ coord t s.1.2 ∧ min (coord t s.1.1) (coord t s.1.2) = j
    then some (s.2 + 1, projUV u v s.1.1) else none

/-- One row of Table 1: the steps `a`, `b`, `c` lie over `A`, `B`, `C`, and
(i) among all steps parallel to the `t`-axis in the slab, exactly those over `A` and `B` have the
`u`-coordinate of `A`, and exactly those over `A` and `C` have its `v`-coordinate;
(ii) the `uv`-shadow contains the unit edges to the right of `A` and of `B` and the one below
`C`. -/
def TableRow (t u v : Fin 3) (j : ℤ) (A B C : P2) (a b c : ℕ) (p0 : P3) (ds : List Dir) : Prop :=
  ((slabSteps t u v j p0 ds).filter (fun s => s.2.1 = A.1)).toFinset = {(a, A), (b, B)} ∧
  ((slabSteps t u v j p0 ds).filter (fun s => s.2.2 = A.2)).toFinset = {(a, A), (c, C)} ∧
  s(A, (A.1 + 1, A.2)) ∈ shadowE (projUV u v) p0 ds ∧
  s(B, (B.1 + 1, B.2)) ∈ shadowE (projUV u v) p0 ds ∧
  s(C, (C.1, C.2 - 1)) ∈ shadowE (projUV u v) p0 ds

instance (t u v : Fin 3) (j : ℤ) (A B C : P2) (a b c : ℕ) (p0 : P3) (ds : List Dir) :
    Decidable (TableRow t u v j A B C a b c p0 ds) := by
  unfold TableRow; infer_instance

/-- **Table 1, the rows of `N1`**, with facts (i) and (ii) of the proof of Lemma 5.1. -/
theorem table_1_N1 :
    TableRow 0 2 1 0 (0, 1) (0, 2) (3, 1) 3 7 51 n1Start n1Dirs ∧
    TableRow 1 0 2 2 (1, 3) (1, 1) (0, 3) 18 33 16 n1Start n1Dirs ∧
    TableRow 2 1 0 2 (1, 3) (1, 2) (3, 3) 45 49 22 n1Start n1Dirs := by
  decide +kernel

/-- **Table 1, the rows of `N2`**, with facts (i) and (ii) of the proof of Lemma 5.1; for `N2`
the `uv`-shadow also contains the unit edge above `C`. -/
theorem table_1_N2 :
    (TableRow 0 2 1 0 (3, 1) (3, 3) (0, 1) 9 34 45 n2Start n2Dirs ∧
      s(((0, 1) : P2), ((0, 2) : P2)) ∈ shadowE (projUV 2 1) n2Start n2Dirs) ∧
    (TableRow 1 0 2 2 (0, 2) (0, 3) (3, 2) 37 35 27 n2Start n2Dirs ∧
      s(((3, 2) : P2), ((3, 3) : P2)) ∈ shadowE (projUV 0 2) n2Start n2Dirs) ∧
    (TableRow 2 1 0 3 (1, 1) (1, 2) (3, 1) 10 14 33 n2Start n2Dirs ∧
      s(((3, 1) : P2), ((3, 2) : P2)) ∈ shadowE (projUV 1 0) n2Start n2Dirs) := by
  decide +kernel

/-! ## The statements of the paper (graph form) -/

/-- **Proposition 4.1, N1** (graph form). `N1` is a lattice cycle with 54 steps; its `yz`-shadow
and `xz`-shadow graphs are paths; its `xy`-shadow graph is a tree with exactly two branch points,
both of degree three, and with four leaves. -/
theorem proposition_4_1_N1 :
    IsLatticeCycle n1Start n1Dirs 54 ∧
    IsPathShadow π₁ n1Start n1Dirs ∧
    IsPathShadow π₂ n1Start n1Dirs ∧
    (shadowGraph π₃ n1Start n1Dirs).IsTree ∧
    (sBranch π₃ n1Start n1Dirs).card = 2 ∧
    (∀ p ∈ sBranch π₃ n1Start n1Dirs, sdeg π₃ n1Start n1Dirs p = 3) ∧
    (sLeaves π₃ n1Start n1Dirs).card = 4 :=
  ⟨n1_cycle, n1_shadow1_path, n1_shadow2_path, n1_shadow3_tree, by decide +kernel⟩

/-- **Proposition 4.1, N2** (graph form). `N2` is a lattice cycle with 46 steps; its `yz`-shadow
and `xz`-shadow graphs are paths; its `xy`-shadow graph is a tree with a single branch point, of
degree four, and with four leaves. -/
theorem proposition_4_1_N2 :
    IsLatticeCycle n2Start n2Dirs 46 ∧
    IsPathShadow π₁ n2Start n2Dirs ∧
    IsPathShadow π₂ n2Start n2Dirs ∧
    (shadowGraph π₃ n2Start n2Dirs).IsTree ∧
    (sBranch π₃ n2Start n2Dirs).card = 1 ∧
    (∀ p ∈ sBranch π₃ n2Start n2Dirs, sdeg π₃ n2Start n2Dirs p = 4) ∧
    (sLeaves π₃ n2Start n2Dirs).card = 4 :=
  ⟨n2_cycle, n2_shadow1_path, n2_shadow2_path, n2_shadow3_tree, by decide +kernel⟩

/-- **Observation 6.1** (graph form). Simms' cycle is a lattice cycle with 24 steps; its three
shadow graphs are trees with 1, 1 and 2 branch points, and every branch point has degree three.
(So some shadow has fewer than two branch points, under either count.) -/
theorem observation_6_1 :
    IsLatticeCycle simmsStart simmsDirs 24 ∧
    (shadowGraph π₁ simmsStart simmsDirs).IsTree ∧
    (shadowGraph π₂ simmsStart simmsDirs).IsTree ∧
    (shadowGraph π₃ simmsStart simmsDirs).IsTree ∧
    (sBranch π₁ simmsStart simmsDirs).card = 1 ∧
    (sBranch π₂ simmsStart simmsDirs).card = 1 ∧
    (sBranch π₃ simmsStart simmsDirs).card = 2 ∧
    (∀ p ∈ sBranch π₁ simmsStart simmsDirs, sdeg π₁ simmsStart simmsDirs p = 3) ∧
    (∀ p ∈ sBranch π₂ simmsStart simmsDirs, sdeg π₂ simmsStart simmsDirs p = 3) ∧
    (∀ p ∈ sBranch π₃ simmsStart simmsDirs, sdeg π₃ simmsStart simmsDirs p = 3) :=
  ⟨simms_cycle, simms_shadow1_tree, simms_shadow2_tree, simms_shadow3_tree, by decide +kernel⟩

/-- **Proposition 4.2** (graph form). `E333` is a lattice cycle with 28 steps; its three shadow
graphs are trees with exactly three leaves each, each with a single branch point, of degree
three. -/
theorem proposition_4_2 :
    IsLatticeCycle e333Start e333Dirs 28 ∧
    (shadowGraph π₁ e333Start e333Dirs).IsTree ∧
    (shadowGraph π₂ e333Start e333Dirs).IsTree ∧
    (shadowGraph π₃ e333Start e333Dirs).IsTree ∧
    (sLeaves π₁ e333Start e333Dirs).card = 3 ∧
    (sLeaves π₂ e333Start e333Dirs).card = 3 ∧
    (sLeaves π₃ e333Start e333Dirs).card = 3 ∧
    (sBranch π₁ e333Start e333Dirs).card = 1 ∧
    (sBranch π₂ e333Start e333Dirs).card = 1 ∧
    (sBranch π₃ e333Start e333Dirs).card = 1 ∧
    (∀ p ∈ sBranch π₁ e333Start e333Dirs, sdeg π₁ e333Start e333Dirs p = 3) ∧
    (∀ p ∈ sBranch π₂ e333Start e333Dirs, sdeg π₂ e333Start e333Dirs p = 3) ∧
    (∀ p ∈ sBranch π₃ e333Start e333Dirs, sdeg π₃ e333Start e333Dirs p = 3) :=
  ⟨e333_cycle, e333_shadow1_tree, e333_shadow2_tree, e333_shadow3_tree, by decide +kernel⟩

/-- **Proposition 6.2, P234** (graph form). `P234` is a lattice cycle with 34 steps; its `yz`-shadow
graph is a path; its `xz`-shadow graph is a tree with a single branch point, of degree three; its
`xy`-shadow graph is a tree with a single branch point, of degree four. -/
theorem proposition_6_2_P234 :
    IsLatticeCycle p234Start p234Dirs 34 ∧
    IsPathShadow π₁ p234Start p234Dirs ∧
    (shadowGraph π₂ p234Start p234Dirs).IsTree ∧
    (shadowGraph π₃ p234Start p234Dirs).IsTree ∧
    (sBranch π₂ p234Start p234Dirs).card = 1 ∧
    (∀ p ∈ sBranch π₂ p234Start p234Dirs, sdeg π₂ p234Start p234Dirs p = 3) ∧
    (sBranch π₃ p234Start p234Dirs).card = 1 ∧
    (∀ p ∈ sBranch π₃ p234Start p234Dirs, sdeg π₃ p234Start p234Dirs p = 4) :=
  ⟨p234_cycle, p234_shadow1_path, p234_shadow2_tree, p234_shadow3_tree, by decide +kernel⟩

/-- **Proposition 6.2, P244** (graph form). `P244` is a lattice cycle with 44 steps; its
`yz`-shadow graph is a path; its `xz`- and `xy`-shadow graphs are trees with a single branch point
each, of degree four. -/
theorem proposition_6_2_P244 :
    IsLatticeCycle p244Start p244Dirs 44 ∧
    IsPathShadow π₁ p244Start p244Dirs ∧
    (shadowGraph π₂ p244Start p244Dirs).IsTree ∧
    (shadowGraph π₃ p244Start p244Dirs).IsTree ∧
    (sBranch π₂ p244Start p244Dirs).card = 1 ∧
    (∀ p ∈ sBranch π₂ p244Start p244Dirs, sdeg π₂ p244Start p244Dirs p = 4) ∧
    (sBranch π₃ p244Start p244Dirs).card = 1 ∧
    (∀ p ∈ sBranch π₃ p244Start p244Dirs, sdeg π₃ p244Start p244Dirs p = 4) :=
  ⟨p244_cycle, p244_shadow1_path, p244_shadow2_tree, p244_shadow3_tree, by decide +kernel⟩

/-- **Equation (1) for every shadow of the six cycles**: number of leaves `= 2 + br*`. -/
theorem eq1_instances :
    (sLeaves π₁ n1Start n1Dirs).card = 2 + brStar π₁ n1Start n1Dirs ∧
    (sLeaves π₂ n1Start n1Dirs).card = 2 + brStar π₂ n1Start n1Dirs ∧
    (sLeaves π₃ n1Start n1Dirs).card = 2 + brStar π₃ n1Start n1Dirs ∧
    (sLeaves π₁ n2Start n2Dirs).card = 2 + brStar π₁ n2Start n2Dirs ∧
    (sLeaves π₂ n2Start n2Dirs).card = 2 + brStar π₂ n2Start n2Dirs ∧
    (sLeaves π₃ n2Start n2Dirs).card = 2 + brStar π₃ n2Start n2Dirs ∧
    (sLeaves π₁ simmsStart simmsDirs).card = 2 + brStar π₁ simmsStart simmsDirs ∧
    (sLeaves π₂ simmsStart simmsDirs).card = 2 + brStar π₂ simmsStart simmsDirs ∧
    (sLeaves π₃ simmsStart simmsDirs).card = 2 + brStar π₃ simmsStart simmsDirs ∧
    (sLeaves π₁ e333Start e333Dirs).card = 2 + brStar π₁ e333Start e333Dirs ∧
    (sLeaves π₂ e333Start e333Dirs).card = 2 + brStar π₂ e333Start e333Dirs ∧
    (sLeaves π₃ e333Start e333Dirs).card = 2 + brStar π₃ e333Start e333Dirs ∧
    (sLeaves π₁ p234Start p234Dirs).card = 2 + brStar π₁ p234Start p234Dirs ∧
    (sLeaves π₂ p234Start p234Dirs).card = 2 + brStar π₂ p234Start p234Dirs ∧
    (sLeaves π₃ p234Start p234Dirs).card = 2 + brStar π₃ p234Start p234Dirs ∧
    (sLeaves π₁ p244Start p244Dirs).card = 2 + brStar π₁ p244Start p244Dirs ∧
    (sLeaves π₂ p244Start p244Dirs).card = 2 + brStar π₂ p244Start p244Dirs ∧
    (sLeaves π₃ p244Start p244Dirs).card = 2 + brStar π₃ p244Start p244Dirs := by
  decide +kernel

/-- **Section 6.2, count `br`** (every branch point counts once). `N2`, `P234` and `P244` satisfy
the hypotheses of Theorem 9 of Bose et al.: all three shadow graphs are trees, the `yz`-shadow graph is a
path, and the `xz`- and `xy`-shadow graphs have at most one branch point each. -/
theorem section_6_2_br :
    ((shadowGraph π₁ n2Start n2Dirs).IsTree ∧ (shadowGraph π₂ n2Start n2Dirs).IsTree ∧
      (shadowGraph π₃ n2Start n2Dirs).IsTree ∧ IsPathShadow π₁ n2Start n2Dirs ∧
      (sBranch π₂ n2Start n2Dirs).card ≤ 1 ∧ (sBranch π₃ n2Start n2Dirs).card ≤ 1) ∧
    ((shadowGraph π₁ p234Start p234Dirs).IsTree ∧ (shadowGraph π₂ p234Start p234Dirs).IsTree ∧
      (shadowGraph π₃ p234Start p234Dirs).IsTree ∧ IsPathShadow π₁ p234Start p234Dirs ∧
      (sBranch π₂ p234Start p234Dirs).card ≤ 1 ∧ (sBranch π₃ p234Start p234Dirs).card ≤ 1) ∧
    ((shadowGraph π₁ p244Start p244Dirs).IsTree ∧ (shadowGraph π₂ p244Start p244Dirs).IsTree ∧
      (shadowGraph π₃ p244Start p244Dirs).IsTree ∧ IsPathShadow π₁ p244Start p244Dirs ∧
      (sBranch π₂ p244Start p244Dirs).card ≤ 1 ∧ (sBranch π₃ p244Start p244Dirs).card ≤ 1) :=
  ⟨⟨n2_shadow1_tree, n2_shadow2_tree, n2_shadow3_tree, n2_shadow1_path,
    by decide +kernel⟩,
   ⟨p234_shadow1_tree, p234_shadow2_tree, p234_shadow3_tree, p234_shadow1_path,
    by decide +kernel⟩,
   ⟨p244_shadow1_tree, p244_shadow2_tree, p244_shadow3_tree, p244_shadow1_path,
    by decide +kernel⟩⟩

/-- **Section 6.2, count `br*`** (a branch point of degree `k` has weight `k - 2`). The weights of
the shadow graphs, in the order `yz`, `xz`, `xy`: `(0,0,2)` for `N2`, `(0,1,2)` for `P234` and
`(0,2,2)` for `P244`; and `(0,0,2)` for `N1`, whose `xy`-shadow graph has two branch points. -/
theorem section_6_2_weights :
    (brStar π₁ n2Start n2Dirs, brStar π₂ n2Start n2Dirs,
      brStar π₃ n2Start n2Dirs) = (0, 0, 2) ∧
    (brStar π₁ p234Start p234Dirs, brStar π₂ p234Start p234Dirs,
      brStar π₃ p234Start p234Dirs) = (0, 1, 2) ∧
    (brStar π₁ p244Start p244Dirs, brStar π₂ p244Start p244Dirs,
      brStar π₃ p244Start p244Dirs) = (0, 2, 2) ∧
    (brStar π₁ n1Start n1Dirs, brStar π₂ n1Start n1Dirs,
      brStar π₃ n1Start n1Dirs) = (0, 0, 2) ∧
    (sBranch π₃ n1Start n1Dirs).card = 2 := by
  decide +kernel

/-- **Corollary 6.3 and Table 2, the values attained.** Total number of branch points and total
weight of the three shadow graphs: `1` and `2` for `N2`, `2` and `2` for `N1`, `2` and `3` for
`P234`, `3` and `3` for `E333`. -/
theorem corollary_6_3_attained :
    (sBranch π₁ n2Start n2Dirs).card + (sBranch π₂ n2Start n2Dirs).card +
      (sBranch π₃ n2Start n2Dirs).card = 1 ∧
    brStar π₁ n2Start n2Dirs + brStar π₂ n2Start n2Dirs +
      brStar π₃ n2Start n2Dirs = 2 ∧
    (sBranch π₁ n1Start n1Dirs).card + (sBranch π₂ n1Start n1Dirs).card +
      (sBranch π₃ n1Start n1Dirs).card = 2 ∧
    brStar π₁ n1Start n1Dirs + brStar π₂ n1Start n1Dirs +
      brStar π₃ n1Start n1Dirs = 2 ∧
    (sBranch π₁ p234Start p234Dirs).card + (sBranch π₂ p234Start p234Dirs).card +
      (sBranch π₃ p234Start p234Dirs).card = 2 ∧
    brStar π₁ p234Start p234Dirs + brStar π₂ p234Start p234Dirs +
      brStar π₃ p234Start p234Dirs = 3 ∧
    (sBranch π₁ e333Start e333Dirs).card + (sBranch π₂ e333Start e333Dirs).card +
      (sBranch π₃ e333Start e333Dirs).card = 3 ∧
    brStar π₁ e333Start e333Dirs + brStar π₂ e333Start e333Dirs +
      brStar π₃ e333Start e333Dirs = 3 := by
  decide +kernel

/-- **The leaf triples of the examples.** Numbers of leaves of the `yz`-, `xz`- and `xy`-shadow
graphs: `(2,2,4)` for `N1` and `N2`, `(3,3,3)` for `E333`, `(2,3,4)` for `P234`, `(2,4,4)` for
`P244`. -/
theorem leaf_triples :
    ((sLeaves π₁ n1Start n1Dirs).card, (sLeaves π₂ n1Start n1Dirs).card,
      (sLeaves π₃ n1Start n1Dirs).card) = (2, 2, 4) ∧
    ((sLeaves π₁ n2Start n2Dirs).card, (sLeaves π₂ n2Start n2Dirs).card,
      (sLeaves π₃ n2Start n2Dirs).card) = (2, 2, 4) ∧
    ((sLeaves π₁ e333Start e333Dirs).card, (sLeaves π₂ e333Start e333Dirs).card,
      (sLeaves π₃ e333Start e333Dirs).card) = (3, 3, 3) ∧
    ((sLeaves π₁ p234Start p234Dirs).card, (sLeaves π₂ p234Start p234Dirs).card,
      (sLeaves π₃ p234Start p234Dirs).card) = (2, 3, 4) ∧
    ((sLeaves π₁ p244Start p244Dirs).card, (sLeaves π₂ p244Start p244Dirs).card,
      (sLeaves π₃ p244Start p244Dirs).card) = (2, 4, 4) := by
  decide +kernel

end Shadows

#print axioms Shadows.shadow_connected
#print axioms Shadows.shadow_isTree
#print axioms Shadows.shadow_degree
#print axioms Shadows.simms_parse
#print axioms Shadows.simms_cycle
#print axioms Shadows.simms_box
#print axioms Shadows.simms_shadow1_tree
#print axioms Shadows.simms_shadow1_data
#print axioms Shadows.simms_shadow2_tree
#print axioms Shadows.simms_shadow2_data
#print axioms Shadows.simms_shadow3_tree
#print axioms Shadows.simms_shadow3_data
#print axioms Shadows.n1_parse
#print axioms Shadows.n1_cycle
#print axioms Shadows.n1_box
#print axioms Shadows.n1_shadow1_tree
#print axioms Shadows.n1_shadow1_data
#print axioms Shadows.n1_shadow1_path
#print axioms Shadows.n1_shadow2_tree
#print axioms Shadows.n1_shadow2_data
#print axioms Shadows.n1_shadow2_path
#print axioms Shadows.n1_shadow3_tree
#print axioms Shadows.n1_shadow3_data
#print axioms Shadows.n2_parse
#print axioms Shadows.n2_cycle
#print axioms Shadows.n2_box
#print axioms Shadows.n2_shadow1_tree
#print axioms Shadows.n2_shadow1_data
#print axioms Shadows.n2_shadow1_path
#print axioms Shadows.n2_shadow2_tree
#print axioms Shadows.n2_shadow2_data
#print axioms Shadows.n2_shadow2_path
#print axioms Shadows.n2_shadow3_tree
#print axioms Shadows.n2_shadow3_data
#print axioms Shadows.n2_shadow3_full
#print axioms Shadows.e333_parse
#print axioms Shadows.e333_cycle
#print axioms Shadows.e333_box
#print axioms Shadows.e333_shadow1_tree
#print axioms Shadows.e333_shadow1_data
#print axioms Shadows.e333_shadow2_tree
#print axioms Shadows.e333_shadow2_data
#print axioms Shadows.e333_shadow3_tree
#print axioms Shadows.e333_shadow3_data
#print axioms Shadows.e333_shadow3_full
#print axioms Shadows.p234_parse
#print axioms Shadows.p234_cycle
#print axioms Shadows.p234_box
#print axioms Shadows.p234_shadow1_tree
#print axioms Shadows.p234_shadow1_data
#print axioms Shadows.p234_shadow1_path
#print axioms Shadows.p234_shadow2_tree
#print axioms Shadows.p234_shadow2_data
#print axioms Shadows.p234_shadow3_tree
#print axioms Shadows.p234_shadow3_data
#print axioms Shadows.p244_parse
#print axioms Shadows.p244_cycle
#print axioms Shadows.p244_box
#print axioms Shadows.p244_shadow1_tree
#print axioms Shadows.p244_shadow1_data
#print axioms Shadows.p244_shadow1_path
#print axioms Shadows.p244_shadow2_tree
#print axioms Shadows.p244_shadow2_data
#print axioms Shadows.p244_shadow3_tree
#print axioms Shadows.p244_shadow3_data
#print axioms Shadows.table_1_N1
#print axioms Shadows.table_1_N2
#print axioms Shadows.proposition_4_1_N1
#print axioms Shadows.proposition_4_1_N2
#print axioms Shadows.observation_6_1
#print axioms Shadows.proposition_4_2
#print axioms Shadows.proposition_6_2_P234
#print axioms Shadows.proposition_6_2_P244
#print axioms Shadows.eq1_instances
#print axioms Shadows.section_6_2_br
#print axioms Shadows.section_6_2_weights
#print axioms Shadows.corollary_6_3_attained
#print axioms Shadows.leaf_triples
