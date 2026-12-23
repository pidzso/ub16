/-
  "Leaves and branch points in the shadows of a cycle", Construction10.lean.
  The starting cycles N1 and N2 with the rows of Table 1; Theorem 5.3, Theorem 1.3 and Corollary 5.2 for lattice cycles.
-/
import R.ub16.Construction9

set_option autoImplicit false
set_option maxRecDepth 100000

namespace LatticeCycles
open Shadows Dir

/-! ## The starting cycles -/

/-- `N₁`: direction string `YzXXYx xZYzYZ ZyZyXY XzXZXz YzzyxZ xxyXXz yXZyZZ YxzYxy Zxxyzz`. -/
def n₁ : List Dir := parse "YzXXYx xZYzYZ ZyZyXY XzXZXz YzzyxZ xxyXXz yXZyZZ YxzYxy Zxxyzz"
/-- `N₂`: direction string `XZXZxx ZYXZYX yzXyzz zYxYXZ YZyZxY Zxzxyz YXXzyx zyxy`. -/
def n₂ : List Dir := parse "XZXZxx ZYXZYX yzXyzz zYxYXZ YZyZxY Zxzxyz YXXzyx zyxy"
/-- `E₃₃₃`: direction string `XYxZZX zXzyZy xZZXzY ZYxyzx yzYz`. -/
def e₃₃₃ : List Dir := parse "XYxZZX zXzyZy xZZXzY ZYxyzx yzYz"

/-- The conditions of `Slot` as a finite check. -/
def slotOK (L : List (P3 × Ax)) (D : Bool) (j vA vB uA uC : ℤ) : Bool :=
  decide (((j, vA, uA), Ax.X) ∈ L) && decide (((j, vB, uA), Ax.X) ∈ L) &&
  decide (((j, vA, uC), Ax.X) ∈ L) && decide (vB ≠ vA) && decide (uC ≠ uA) &&
  decide (∀ f ∈ L, f.2 = Ax.X ∧ f.1.1 = j ∧ f.1.2.2 = uA → f.1.2.1 = vA ∨ f.1.2.1 = vB) &&
  decide (∀ f ∈ L, f.2 = Ax.X ∧ f.1.1 = j ∧ f.1.2.1 = vA → f.1.2.2 = uA ∨ f.1.2.2 = uC) &&
  decide (∃ f ∈ L, f.2 = Ax.Z ∧ f.1.2 = (vA, uA)) &&
  decide (∃ f ∈ L, f.2 = Ax.Z ∧ f.1.2 = (vB, uA)) &&
  decide (∃ f ∈ L, f.2 = Ax.Y ∧ f.1.2 = (vA - 1, uC)) &&
  (!D || decide (∃ f ∈ L, f.2 = Ax.Y ∧ f.1.2 = (vA, uC)))

theorem slot_of {p0 : P3} {ds : List Dir} {D : Bool} {j vA vB uA uC : ℤ}
    (h : slotOK (lows p0 ds) D j vA vB uA uC = true) : Sl D p0 ds := by
  have ex : ∀ (a : Ax) (r : ℤ × ℤ), (∃ f ∈ lows p0 ds, f.2 = a ∧ f.1.2 = r) →
      ∃ t, St p0 ds (t, r.1, r.2) a := by
    rintro a ⟨r, s⟩ ⟨⟨⟨x, y, z⟩, a'⟩, h1, h2, h3⟩
    simp only [Prod.mk.injEq] at h2 h3
    obtain ⟨rfl, rfl⟩ := h3; subst h2
    exact ⟨x, h1⟩
  simp only [slotOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, k⟩, l⟩, m⟩ := h
  exact ⟨j, vA, vB, uA, uC, a, b, c, d, e, fun v hv => f _ hv ⟨rfl, rfl, rfl⟩,
    fun u hu => g _ hu ⟨rfl, rfl, rfl⟩, ex _ _ i, ex _ _ k, ex _ _ l, 
    fun hD => ex _ _ (m.resolve_left (by simp [hD]))⟩

/-- `N₁` has the numbers of branch points `(0,0)`, `(0,0)`, `(2,0)`; the rows of Table 1. -/
theorem good_N₁ : Good false (0, 0) (0, 0) (2, 0) := by
  refine ⟨(0, 0, 1), n₁, 54, by decide +kernel, by decide, ?_, ?_, ?_,
    slot_of (j := 0) (vA := 1) (vB := 2) (uA := 0) (uC := 3) (by decide +kernel),
    slot_of (j := 2) (vA := 3) (vB := 1) (uA := 1) (uC := 0) (by decide +kernel),
    slot_of (j := 2) (vA := 3) (vB := 2) (uA := 1) (uC := 3) (by decide +kernel)⟩ <;>
  unfold Tr <;> decide +kernel

/-- `N₂` has the numbers of branch points `(0,0)`, `(0,0)`, `(0,1)`; the rows of Table 1. -/
theorem good_N₂ : Good true (0, 0) (0, 0) (0, 1) := by
  refine ⟨(0, 0, 0), n₂, 46, by decide +kernel, by decide, ?_, ?_, ?_,
    slot_of (j := 0) (vA := 1) (vB := 3) (uA := 3) (uC := 0) (by decide +kernel),
    slot_of (j := 2) (vA := 2) (vB := 3) (uA := 0) (uC := 3) (by decide +kernel),
    slot_of (j := 3) (vA := 1) (vB := 2) (uA := 1) (uC := 3) (by decide +kernel)⟩ <;>
  unfold Tr <;> decide +kernel

/-- A lattice cycle whose `yz`-, `xz`- and `xy`-shadow are trees with the given numbers of branch
points of degree three and four. -/
def Realized (c₁ c₂ c₃ : ℕ × ℕ) : Prop :=
  ∃ p0 ds n, IsLatticeCycle p0 ds n ∧ 4 ≤ n ∧ TreeWith π₁ p0 ds c₁ ∧ TreeWith π₂ p0 ds c₂ ∧
    TreeWith π₃ p0 ds c₃

theorem Good.realized {F : Bool} {c₁ c₂ c₃ : ℕ × ℕ} (h : Good F c₁ c₂ c₃) : Realized c₁ c₂ c₃ := by
  obtain ⟨p0, ds, n, h1, h2, t1, t2, t3, -⟩ := h
  exact ⟨p0, ds, n, h1, h2, treeWith_of_tr h1 h2 (fit₁ p0 ds) t1,
    treeWith_of_tr h1 h2 (fit₂ p0 ds) t2, treeWith_of_tr h1 h2 (fit₃ p0 ds) t3⟩

theorem realized_333 : Realized (1, 0) (1, 0) (1, 0) := by
  have h : IsLatticeCycle (0, 1, 0) e₃₃₃ 28 := by decide +kernel
  have h2 : 4 ≤ 28 := by decide
  refine ⟨_, _, 28, h, h2, treeWith_of_tr h h2 (fit₁ _ _) ?_,
    treeWith_of_tr h h2 (fit₂ _ _) ?_, treeWith_of_tr h h2 (fit₃ _ _) ?_⟩ <;>
  unfold Tr <;> decide +kernel

theorem z_add (c : ℕ × ℕ) : ((0, 0) : ℕ × ℕ) + c = c := by ext <;> simp

/-- The case where the third shadow gets at least four leaves. -/
theorem good_of_third {c₁ c₂ c₃ : ℕ × ℕ} (h : 2 ≤ c₃.1 + 2 * c₃.2) :
    ∃ F, Good F c₁ c₂ c₃ := by
  obtain ⟨p, q⟩ := c₃
  simp only at h
  by_cases hq : c₁.2 = 0 ∧ c₂.2 = 0 ∧ q = 0
  · refine ⟨false, ?_⟩
    have := lemma_5_1 good_N₁ c₁ c₂ (p - 2, 0) (fun _ => ⟨hq.1, hq.2.1, rfl⟩)
    obtain ⟨-, -, rfl⟩ := hq
    have e : ((2, 0) : ℕ × ℕ) + (p - 2, 0) = (p, 0) := by
      ext <;> simp; omega
    rwa [e, z_add, z_add] at this
  · by_cases hq' : q = 0
    · -- a branch point of degree four in the first or second shadow
      subst hq'
      refine ⟨true, ?_⟩
      by_cases h1 : c₁.2 = 0
      · have h2 : c₂.2 ≠ 0 := fun h2 => hq ⟨h1, h2, rfl⟩
        -- `N₂` turned so that its branch point lies in the second shadow
        have g := good_N₂.rot
        have := lemma_5_1 g c₁ (c₂.1, c₂.2 - 1) (p, 0) (fun h => by simp at h)
        have e : ((0, 1) : ℕ × ℕ) + (c₂.1, c₂.2 - 1) = c₂ := by
          ext <;> simp; omega
        rwa [e, z_add, z_add] at this
      · have g := good_N₂.rot.rot
        have := lemma_5_1 g (c₁.1, c₁.2 - 1) c₂ (p, 0) (fun h => by simp at h)
        have e : ((0, 1) : ℕ × ℕ) + (c₁.1, c₁.2 - 1) = c₁ := by
          ext <;> simp; omega
        rwa [e, z_add, z_add] at this
    · refine ⟨true, ?_⟩
      have := lemma_5_1 good_N₂ c₁ c₂ (p, q - 1) (fun h => by simp at h)
      have e : ((0, 1) : ℕ × ℕ) + (p, q - 1) = (p, q) := by
        ext <;> simp; omega
      rwa [e, z_add, z_add] at this

/-- **Theorem 5.3.** For each shadow `s` let `c_s = (p_s, q_s)` and `ℓ_s = 2 + p_s + 2 q_s`. A
lattice cycle whose three shadows are trees with exactly `p_s` branch points of degree three and
`q_s` of degree four exists if and only if some `ℓ_s` is at least four or all three are three. -/
theorem theorem_5_3 (c₁ c₂ c₃ : ℕ × ℕ) :
    Realized c₁ c₂ c₃ ↔
      (4 ≤ 2 + c₁.1 + 2 * c₁.2 ∨ 4 ≤ 2 + c₂.1 + 2 * c₂.2 ∨ 4 ≤ 2 + c₃.1 + 2 * c₃.2) ∨
      (2 + c₁.1 + 2 * c₁.2 = 3 ∧ 2 + c₂.1 + 2 * c₂.2 = 3 ∧ 2 + c₃.1 + 2 * c₃.2 = 3) := by
  constructor
  · rintro ⟨p0, ds, n, h, hn, t1, t2, t3⟩
    have o := theorem_1_3_only_if h hn t1.1.2 t2.1.2 t3.1.2
    rw [← leaves_of_treeWith h hn (fit₁ p0 ds) (by omega) t1,
      ← leaves_of_treeWith h hn (fit₂ p0 ds) (by omega) t2,
      ← leaves_of_treeWith h hn (fit₃ p0 ds) (by omega) t3]
    exact o.2
  · rintro ((h | h | h) | ⟨h1, h2, h3⟩)
    · obtain ⟨F, g⟩ := good_of_third (c₁ := c₂) (c₂ := c₃) (c₃ := c₁) (by omega)
      exact g.rot.rot.realized
    · obtain ⟨F, g⟩ := good_of_third (c₁ := c₃) (c₂ := c₁) (c₃ := c₂) (by omega)
      exact g.rot.realized
    · obtain ⟨F, g⟩ := good_of_third (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (by omega)
      exact g.realized
    · have e : ∀ c : ℕ × ℕ, 2 + c.1 + 2 * c.2 = 3 → c = (1, 0) := by
        rintro ⟨a, b⟩ h; simp only at h; ext <;> simp <;> omega
      rw [e _ h1, e _ h2, e _ h3]
      exact realized_333

/-- **Theorem 1.3 for lattice cycles.** Three numbers are the leaf counts of the three shadows of a
lattice cycle whose shadows are trees if and only if they are at least two, and one of them is at
least four or all three are three. -/
theorem theorem_1_3 (a b c : ℕ) :
    (∃ p0 ds n, IsLatticeCycle p0 ds n ∧ 4 ≤ n ∧
      ((shadowGraph π₁ p0 ds).IsTree ∧ (sLeaves π₁ p0 ds).card = a) ∧
      ((shadowGraph π₂ p0 ds).IsTree ∧ (sLeaves π₂ p0 ds).card = b) ∧
      ((shadowGraph π₃ p0 ds).IsTree ∧ (sLeaves π₃ p0 ds).card = c)) ↔
    (2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c) ∧ ((4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c) ∨ (a = 3 ∧ b = 3 ∧ c = 3)) := by
  constructor
  · rintro ⟨p0, ds, n, h, hn, ⟨t1, rfl⟩, ⟨t2, rfl⟩, ⟨t3, rfl⟩⟩
    exact theorem_1_3_only_if h hn t1.2 t2.2 t3.2
  · rintro ⟨h0, h1⟩
    obtain ⟨p0, ds, n, h, hn, t1, t2, t3⟩ :=
      (theorem_5_3 (a - 2, 0) (b - 2, 0) (c - 2, 0)).2 (by simp only; omega)
    have o := theorem_1_3_only_if h hn t1.1.2 t2.1.2 t3.1.2
    have l1 := leaves_of_treeWith h hn (fit₁ p0 ds) (by omega) t1
    have l2 := leaves_of_treeWith h hn (fit₂ p0 ds) (by omega) t2
    have l3 := leaves_of_treeWith h hn (fit₃ p0 ds) (by omega) t3
    simp only at l1 l2 l3
    exact ⟨p0, ds, n, h, hn, ⟨t1.1, by omega⟩, ⟨t2.1, by omega⟩, ⟨t3.1, by omega⟩⟩

/-- **Corollary 5.2 for lattice cycles.** Three numbers are the numbers of branch points of the
three shadows of a lattice cycle whose shadows are trees if and only if they are not all zero. -/
theorem corollary_5_2 (a b c : ℕ) :
    (∃ p0 ds n, IsLatticeCycle p0 ds n ∧ 4 ≤ n ∧
      ((shadowGraph π₁ p0 ds).IsTree ∧ (sBranch π₁ p0 ds).card = a) ∧
      ((shadowGraph π₂ p0 ds).IsTree ∧ (sBranch π₂ p0 ds).card = b) ∧
      ((shadowGraph π₃ p0 ds).IsTree ∧ (sBranch π₃ p0 ds).card = c)) ↔
    ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
  constructor
  · rintro ⟨p0, ds, n, h, hn, ⟨t1, rfl⟩, ⟨t2, rfl⟩, ⟨t3, rfl⟩⟩ ⟨z1, z2, z3⟩
    have o := theorem_1_3_only_if h hn t1.2 t2.2 t3.2
    have f := all_facts h hn t1.2 t2.2 t3.2
    have f1 := (f π₁ (by simp)).2.2.1 z1
    have f2 := (f π₂ (by simp)).2.2.1 z2
    have f3 := (f π₃ (by simp)).2.2.1 z3
    omega
  · intro h0
    obtain ⟨p0, ds, n, h, hn, t1, t2, t3⟩ :=
      (theorem_5_3 (0, a) (0, b) (0, c)).2 (by simp only; omega)
    have o := theorem_1_3_only_if h hn t1.1.2 t2.1.2 t3.1.2
    have l1 := card_sBranch h hn (fit₁ p0 ds) (by omega)
    have l2 := card_sBranch h hn (fit₂ p0 ds) (by omega)
    have l3 := card_sBranch h hn (fit₃ p0 ds) (by omega)
    rw [t1.2.1, t1.2.2] at l1
    rw [t2.2.1, t2.2.2] at l2
    rw [t3.2.1, t3.2.2] at l3
    simp only at l1 l2 l3
    exact ⟨p0, ds, n, h, hn, ⟨t1.1, by omega⟩, ⟨t2.1, by omega⟩, ⟨t3.1, by omega⟩⟩

end LatticeCycles

#print axioms LatticeCycles.theorem_5_3
#print axioms LatticeCycles.theorem_1_3
#print axioms LatticeCycles.lemma_5_1
#print axioms LatticeCycles.corollary_5_2
