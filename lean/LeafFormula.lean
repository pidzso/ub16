/-
  "Leaves and branch points in the shadows of a cycle": equation (1) of Section 2 and its
  consequences, for finite trees as graphs.

  A finite tree is a finite simple graph `G` that is a tree in Mathlib's sense
  (`SimpleGraph.IsTree`: connected and acyclic) with at least one edge. Leaves are the vertices
  of degree `1`, branch points the vertices of degree at least `3`. The paper states (1) for a
  finite tree as a metric space with a subdivision; by Lemma 2.1 of the paper its leaves and
  branch points, with their degrees, are those of the graph of the subdivision, so (1) is a
  statement about that graph. Lemma 2.1 itself is not formalized.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

set_option autoImplicit false

namespace ShadowTrees

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Leaves: the vertices of degree `1`. -/
def leaves : Finset V := univ.filter (fun v => G.degree v = 1)

/-- Branch points: the vertices of degree at least `3`. -/
def branchPoints : Finset V := univ.filter (fun v => 3 ≤ G.degree v)

/-- In a finite tree, the sum of `deg v - 2` over all vertices is `-2`. -/
theorem sum_degree_sub_two (hT : G.IsTree) :
    ∑ v, ((G.degree v : ℤ) - 2) = -2 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : (∑ v, (G.degree v : ℤ)) = 2 * (#G.edgeFinset : ℤ) := by exact_mod_cast h1
  rw [h3]
  omega

/-- In a finite tree with at least one edge, every vertex has degree at least `1`. -/
theorem degree_pos (hT : G.IsTree) (hE : 0 < #G.edgeFinset) (v : V) : 0 < G.degree v := by
  have hcard := hT.card_edgeFinset
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hT.connected.preconnected.degree_pos_of_nontrivial v

/-- **Equation (1)**: in a finite tree with at least one edge, the number of leaves is
`2 + ∑ (deg v - 2)` over the branch points `v`. -/
theorem leaf_formula (hT : G.IsTree) (hE : 0 < #G.edgeFinset) :
    #(leaves G) = 2 + ∑ v ∈ branchPoints G, (G.degree v - 2) := by
  have hpos := degree_pos G hT hE
  have hsum := sum_degree_sub_two G hT
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => G.degree v = 1)] at hsum
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun v => ¬ G.degree v = 1)
    (fun v => 3 ≤ G.degree v)] at hsum
  have e1 : ∑ v ∈ univ.filter (fun v => G.degree v = 1), ((G.degree v : ℤ) - 2) =
      -(#(leaves G) : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp [leaves]
    · intro v hv
      simp only [Finset.mem_filter] at hv
      rw [hv.2]
      norm_num
  have e2 : ∑ v ∈ (univ.filter fun v => ¬ G.degree v = 1).filter (fun v => ¬ 3 ≤ G.degree v),
      ((G.degree v : ℤ) - 2) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := hpos v
    have h2 : G.degree v = 2 := by omega
    rw [h2]
    norm_num
  have hb : (univ.filter fun v => ¬ G.degree v = 1).filter (fun v => 3 ≤ G.degree v) =
      branchPoints G := by
    ext v
    simp only [branchPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have e3 : ∑ v ∈ branchPoints G, ((G.degree v : ℤ) - 2) =
      ((∑ v ∈ branchPoints G, (G.degree v - 2) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [branchPoints, Finset.mem_filter] at hv
    omega
  rw [e1, e2, hb, e3] at hsum
  omega

/-- The number of leaves minus two is the sum of `deg v - 2` over the branch points
(`br*` in the paper's notation). -/
theorem leaves_sub_two (hT : G.IsTree) (hE : 0 < #G.edgeFinset) :
    #(leaves G) - 2 = ∑ v ∈ branchPoints G, (G.degree v - 2) := by
  rw [leaf_formula G hT hE]
  omega

/-- A finite tree with at least one edge has at least two leaves. -/
theorem two_le_card_leaves (hT : G.IsTree) (hE : 0 < #G.edgeFinset) :
    2 ≤ #(leaves G) := by
  rw [leaf_formula G hT hE]
  omega

/-- Each branch point contributes at least `1` to the sum. -/
theorem card_branchPoints_le_sum :
    #(branchPoints G) ≤ ∑ v ∈ branchPoints G, (G.degree v - 2) := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro v hv
  simp only [branchPoints, Finset.mem_filter] at hv
  omega

/-- A finite tree has no branch point iff it has exactly two leaves. -/
theorem branchPoints_eq_empty_iff (hT : G.IsTree) (hE : 0 < #G.edgeFinset) :
    branchPoints G = ∅ ↔ #(leaves G) = 2 := by
  rw [leaf_formula G hT hE]
  constructor
  · intro h
    simp [h]
  · intro h
    have h0 : ∑ v ∈ branchPoints G, (G.degree v - 2) = 0 := by omega
    have := card_branchPoints_le_sum G
    exact Finset.card_eq_zero.mp (by omega)

/-- The number of branch points is at most the number of leaves minus two. -/
theorem card_branchPoints_add_two_le (hT : G.IsTree) (hE : 0 < #G.edgeFinset) :
    #(branchPoints G) + 2 ≤ #(leaves G) := by
  have := card_branchPoints_le_sum G
  rw [leaf_formula G hT hE]
  omega

/-- If every branch point has degree three, the two counts agree: the number of branch points
is the number of leaves minus two. -/
theorem card_branchPoints_of_degree_three (hT : G.IsTree) (hE : 0 < #G.edgeFinset)
    (h3 : ∀ v ∈ branchPoints G, G.degree v = 3) :
    #(branchPoints G) + 2 = #(leaves G) := by
  rw [leaf_formula G hT hE, Finset.card_eq_sum_ones]
  have : ∑ v ∈ branchPoints G, (G.degree v - 2) = ∑ v ∈ branchPoints G, 1 :=
    Finset.sum_congr rfl fun v hv => by rw [h3 v hv]
  omega

/-- A finite tree has exactly three leaves iff it has a single branch point, of degree three. -/
theorem card_leaves_eq_three_iff (hT : G.IsTree) (hE : 0 < #G.edgeFinset) :
    #(leaves G) = 3 ↔ ∃ v, branchPoints G = {v} ∧ G.degree v = 3 := by
  rw [leaf_formula G hT hE]
  constructor
  · intro h
    have hs : ∑ v ∈ branchPoints G, (G.degree v - 2) = 1 := by omega
    have hle := card_branchPoints_le_sum G
    have hne : (branchPoints G).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at hs
      exact absurd hs (by norm_num)
    have hc : #(branchPoints G) = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    refine ⟨v, hv, ?_⟩
    rw [hv, Finset.sum_singleton] at hs
    have hv3 : v ∈ branchPoints G := by rw [hv]; exact Finset.mem_singleton_self v
    simp only [branchPoints, Finset.mem_filter] at hv3
    omega
  · rintro ⟨v, hv, h3⟩
    rw [hv, Finset.sum_singleton, h3]

end ShadowTrees

#print axioms ShadowTrees.sum_degree_sub_two
#print axioms ShadowTrees.degree_pos
#print axioms ShadowTrees.leaf_formula
#print axioms ShadowTrees.leaves_sub_two
#print axioms ShadowTrees.two_le_card_leaves
#print axioms ShadowTrees.card_branchPoints_le_sum
#print axioms ShadowTrees.branchPoints_eq_empty_iff
#print axioms ShadowTrees.card_branchPoints_add_two_le
#print axioms ShadowTrees.card_branchPoints_of_degree_three
#print axioms ShadowTrees.card_leaves_eq_three_iff
