/-
  "Leaves and branch points in the shadows of a cycle", Basic.lean.
  Lattice walks, their shadow graphs and general lemmas about them. A lattice cycle is a start
  point and a list of letters; the vertices of a shadow graph are the projected vertices, its edges
  the projected steps of positive length. See README.md for the correspondence with the paper.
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

end Shadows
