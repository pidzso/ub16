/-
  "Leaves and branch points in the shadows of a cycle", LowerBound7.lean.
  Corollary 1.2, the "only if" part of Theorem 1.3 and the lower bounds of Corollary 6.3 for lattice cycles.
-/
import R.ub16.LowerBound6

set_option autoImplicit false

namespace LatticeCycles
open SimpleGraph Shadows

variable {p0 : P3} {ds : List Dir} {n : ℕ}

theorem card_branch (π : P3 → P2) (p0 : P3) (ds : List Dir) :
    (ShadowTrees.branchPoints (shadowGraph π p0 ds)).card = (sBranch π p0 ds).card := by
  refine Finset.card_bij (fun w _ => w.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
  · intro w hw
    simp only [ShadowTrees.branchPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [shadow_degree] at hw
    exact Finset.mem_filter.2 ⟨w.2, hw⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    refine ⟨⟨q, h1⟩, ?_, rfl⟩
    simp only [ShadowTrees.branchPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [shadow_degree]; exact h2

/-- Facts about one shadow without a cycle that is not a single point: at least two leaves, and the
number of branch points is at most the number of leaves minus two and vanishes only for two
leaves. -/
theorem shadow_facts {a b : ℕ → ℤ} {π : P3 → P2} (S : Shadow a b (shadowGraph π p0 ds))
    (hA : (shadowGraph π p0 ds).IsAcyclic) {i j : ℕ} (hij : a i ≠ a j ∨ b i ≠ b j) :
    2 ≤ (sLeaves π p0 ds).card ∧ (sBranch π p0 ds).card + 2 ≤ (sLeaves π p0 ds).card ∧
      ((sBranch π p0 ds).card = 0 ↔ (sLeaves π p0 ds).card = 2) := by
  have hT : (shadowGraph π p0 ds).IsTree := ⟨S.connected, hA⟩
  have hne : S.w i ≠ S.w j := fun h => by
    have h1 := S.fw i; have h2 := S.gw i
    rw [h, S.fw] at h1; rw [h, S.gw] at h2
    rcases hij with h | h
    · exact h h1.symm
    · exact h h2.symm
  have hE : 0 < (shadowGraph π p0 ds).edgeFinset.card := by
    have h1 := hT.card_edgeFinset
    have : Nontrivial {p // p ∈ shadowV π p0 ds} := ⟨_, _, hne⟩
    have := Fintype.one_lt_card (α := {p // p ∈ shadowV π p0 ds})
    omega
  rw [← card_leaves, ← card_branch, Finset.card_eq_zero]
  exact ⟨ShadowTrees.two_le_card_leaves _ hT hE, ShadowTrees.card_branchPoints_add_two_le _ hT hE,
    ShadowTrees.branchPoints_eq_empty_iff _ hT hE⟩

/-- `shadow_facts` for all three shadows. -/
theorem all_facts (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n)
    (h₁ : (shadowGraph π₁ p0 ds).IsAcyclic) (h₂ : (shadowGraph π₂ p0 ds).IsAcyclic)
    (h₃ : (shadowGraph π₃ p0 ds).IsAcyclic) (π : P3 → P2) (hπ : π = π₁ ∨ π = π₂ ∨ π = π₃) :
    2 ≤ (sLeaves π p0 ds).card ∧ (sBranch π p0 ds).card + 2 ≤ (sLeaves π p0 ds).card ∧
      ((sBranch π p0 ds).card = 0 ↔ (sLeaves π p0 ds).card = 2) := by
  have C := cyc h hn
  obtain ⟨i, j, hy⟩ := C.not_const (shadow h hn π₂ unit₂) h₂
  obtain ⟨i', j', hz⟩ := C.swap.not_const (shadow h hn π₃ unit₃) h₃
  rcases hπ with rfl | rfl | rfl
  · exact shadow_facts (shadow h hn π₁ unit₁) h₁ (Or.inl hy)
  · exact shadow_facts (shadow h hn π₂ unit₂) h₂ (Or.inr hz)
  · exact shadow_facts (shadow h hn π₃ unit₃) h₃ (Or.inr hy)

/-- **Theorem 1.3 for lattice cycles, the "only if" direction**: each shadow has at least two
leaves, and one has at least four or all three have exactly three. -/
theorem theorem_1_3_only_if (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n)
    (h₁ : (shadowGraph π₁ p0 ds).IsAcyclic) (h₂ : (shadowGraph π₂ p0 ds).IsAcyclic)
    (h₃ : (shadowGraph π₃ p0 ds).IsAcyclic) :
    (2 ≤ (sLeaves π₁ p0 ds).card ∧ 2 ≤ (sLeaves π₂ p0 ds).card ∧ 2 ≤ (sLeaves π₃ p0 ds).card) ∧
    ((4 ≤ (sLeaves π₁ p0 ds).card ∨ 4 ≤ (sLeaves π₂ p0 ds).card ∨ 4 ≤ (sLeaves π₃ p0 ds).card) ∨
      ((sLeaves π₁ p0 ds).card = 3 ∧ (sLeaves π₂ p0 ds).card = 3 ∧
        (sLeaves π₃ p0 ds).card = 3)) := by
  have f := all_facts h hn h₁ h₂ h₃
  have f1 := f π₁ (by simp)
  have f2 := f π₂ (by simp)
  have f3 := f π₃ (by simp)
  have t := theorem_1_1 h hn h₁ h₂ h₃
  omega

/-- **Corollary 1.2 for lattice cycles**: if two shadows are paths and the third has no cycle, the
third has at least four leaves. -/
theorem corollary_1_2 (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n)
    (h₁ : (shadowGraph π₁ p0 ds).IsAcyclic) (h₂ : (shadowGraph π₂ p0 ds).IsAcyclic)
    (h₃ : (shadowGraph π₃ p0 ds).IsAcyclic) :
    ((sLeaves π₁ p0 ds).card = 2 → (sLeaves π₂ p0 ds).card = 2 → 4 ≤ (sLeaves π₃ p0 ds).card) ∧
    ((sLeaves π₁ p0 ds).card = 2 → (sLeaves π₃ p0 ds).card = 2 → 4 ≤ (sLeaves π₂ p0 ds).card) ∧
    ((sLeaves π₂ p0 ds).card = 2 → (sLeaves π₃ p0 ds).card = 2 → 4 ≤ (sLeaves π₁ p0 ds).card) := by
  have t := theorem_1_1 h hn h₁ h₂ h₃
  omega

/-- **The lower bounds of Corollary 6.3 and Table 2 for lattice cycles.** `B` is the total number
of branch points and `L - 6` the total weight, `L` being the total number of leaves. The bounds are
`B ≥ 1` and `L - 6 ≥ 2` in general, `B ≥ 2` and `L - 6 ≥ 3` if at most one shadow is a path, and
`B ≥ 3` and `L - 6 ≥ 3` if none is. -/
theorem corollary_6_3_bounds (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n)
    (h₁ : (shadowGraph π₁ p0 ds).IsAcyclic) (h₂ : (shadowGraph π₂ p0 ds).IsAcyclic)
    (h₃ : (shadowGraph π₃ p0 ds).IsAcyclic) :
    let l₁ := (sLeaves π₁ p0 ds).card; let l₂ := (sLeaves π₂ p0 ds).card
    let l₃ := (sLeaves π₃ p0 ds).card
    let B := (sBranch π₁ p0 ds).card + (sBranch π₂ p0 ds).card + (sBranch π₃ p0 ds).card
    (1 ≤ B ∧ 2 + 6 ≤ l₁ + l₂ + l₃) ∧
    ((l₁ ≠ 2 ∧ l₂ ≠ 2) ∨ (l₁ ≠ 2 ∧ l₃ ≠ 2) ∨ (l₂ ≠ 2 ∧ l₃ ≠ 2) → 2 ≤ B ∧ 3 + 6 ≤ l₁ + l₂ + l₃) ∧
    (l₁ ≠ 2 ∧ l₂ ≠ 2 ∧ l₃ ≠ 2 → 3 ≤ B ∧ 3 + 6 ≤ l₁ + l₂ + l₃) := by
  have f := all_facts h hn h₁ h₂ h₃
  have f1 := f π₁ (by simp)
  have f2 := f π₂ (by simp)
  have f3 := f π₃ (by simp)
  have t := theorem_1_1 h hn h₁ h₂ h₃
  intro l₁ l₂ l₃ B
  refine ⟨⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp only [l₁, l₂, l₃, B] at * <;> omega

end LatticeCycles

#print axioms LatticeCycles.theorem_1_1
#print axioms LatticeCycles.corollary_1_2
#print axioms LatticeCycles.theorem_1_3_only_if
#print axioms LatticeCycles.corollary_6_3_bounds
