/-
  "Leaves and branch points in the shadows of a cycle", Construction1.lean.
  Finite sets of unit edges of the plane and their numbers of vertices of each degree.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace LatticeCycles

/-! ## Counting degrees in a finite set of unit edges of the plane -/

/-- A unit edge of `ℤ²`: its lower end and its direction (`false` first, `true` second axis). -/
abbrev E2 := (ℤ × ℤ) × Bool

/-- The upper end of an edge. -/
def up : E2 → ℤ × ℤ
  | ((a, b), false) => (a + 1, b)
  | ((a, b), true) => (a, b + 1)

/-- Degree of the point `(a, b)`: the number of its four edges in `E`. -/
def dg (E : Finset E2) (a b : ℤ) : ℕ :=
  (if ((a, b), false) ∈ E then 1 else 0) + (if ((a - 1, b), false) ∈ E then 1 else 0) +
  (if ((a, b), true) ∈ E then 1 else 0) + (if ((a, b - 1), true) ∈ E then 1 else 0)

/-- The ends of the edges. -/
def vs (E : Finset E2) : Finset (ℤ × ℤ) := E.image Prod.fst ∪ E.image up

/-- Number of points of degree `k`. -/
def cnt (E : Finset E2) (k : ℕ) : ℕ := ((vs E).filter fun v => dg E v.1 v.2 = k).card

theorem mem_vs {E : Finset E2} {a b : ℤ} : (a, b) ∈ vs E ↔ dg E a b ≠ 0 := by
  have h1 : (a, b) ∈ vs E ↔ ((a, b), false) ∈ E ∨ ((a - 1, b), false) ∈ E ∨
      ((a, b), true) ∈ E ∨ ((a, b - 1), true) ∈ E := by
    simp only [vs, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨⟨⟨c, d⟩, i⟩, h, h'⟩ | ⟨⟨⟨c, d⟩, i⟩, h, h'⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        cases i
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · cases i
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          exact Or.inr (Or.inl (by simpa using h))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          exact Or.inr (Or.inr (Or.inr (by simpa using h)))
    · rintro (h | h | h | h)
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨_, h, by simp [up]⟩
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨_, h, by simp [up]⟩
  rw [h1]
  unfold dg
  split_ifs <;> simp_all

theorem dg_le (E : Finset E2) (a b : ℤ) : dg E a b ≤ 4 := by
  unfold dg; split_ifs <;> simp

theorem dg_eq_sum (E : Finset E2) (a b : ℤ) :
    dg E a b = ∑ e ∈ E, ((if e.1 = (a, b) then 1 else 0) + (if up e = (a, b) then 1 else 0)) := by
  induction E using Finset.induction_on with
  | empty => simp [dg]
  | @insert e E he ih =>
    rw [Finset.sum_insert he, ← ih]
    obtain ⟨⟨c, d⟩, i⟩ := e
    have key : ∀ (x y : ℤ) (k : Bool), (if ((x, y), k) ∈ insert ((c, d), i) E then 1 else 0) =
        (if x = c ∧ y = d ∧ k = i then 1 else 0) + (if ((x, y), k) ∈ E then 1 else 0) := by
      intro x y k
      by_cases h : x = c ∧ y = d ∧ k = i
      · obtain ⟨rfl, rfl, rfl⟩ := h
        simp [he]
      · have : ((x, y), k) ≠ ((c, d), i) := fun h' => h (by
          simp only [Prod.mk.injEq] at h'; tauto)
        simp [Finset.mem_insert, this, h]
    unfold dg
    simp only [key]
    clear ih key he
    cases i <;> simp only [up, Prod.mk.injEq, reduceCtorEq, and_false, and_true, ite_false] <;>
      generalize (if ((a, b), false) ∈ E then 1 else 0) = p1 <;>
      generalize (if ((a - 1, b), false) ∈ E then 1 else 0) = p2 <;>
      generalize (if ((a, b), true) ∈ E then 1 else 0) = p3 <;>
      generalize (if ((a, b - 1), true) ∈ E then 1 else 0) = p4 <;>
      split_ifs <;> omega

/-- Each edge has two ends. -/
theorem sum_dg (E : Finset E2) : ∑ v ∈ vs E, dg E v.1 v.2 = 2 * E.card := by
  simp only [dg_eq_sum E, Prod.mk.eta]
  rw [Finset.sum_comm]
  have : ∀ e ∈ E, ∑ v ∈ vs E, ((if e.1 = v then 1 else 0) + (if up e = v then 1 else 0)) = 2 := by
    intro e he
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    have h1 : e.1 ∈ vs E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    have h2 : up e ∈ vs E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    simp [h1, h2]
  rw [Finset.sum_congr rfl this]
  simp [mul_comm]

/-- The number of edges minus the number of vertices, by degrees. -/
theorem euler (E : Finset E2) :
    2 * E.card + cnt E 1 = 2 * (vs E).card + cnt E 3 + 2 * cnt E 4 := by
  rw [← sum_dg]
  simp only [cnt, Finset.card_filter]
  rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h1 := mem_vs.1 (show (v.1, v.2) ∈ vs E from hv)
  have h2 := dg_le E v.1 v.2
  split_ifs <;> omega

/-! ## Enlarging a set of edges sevenfold -/

/-- If the enlarged points keep their degrees and `ext` lists the other points of degree `k`, the
number of points of degree `k` grows by the size of `ext`. -/
theorem cnt_transport {E E' : Finset E2} {k : ℕ} (hk : k ≠ 0) (ext : Finset (ℤ × ℤ))
    (h0 : ∀ a b, dg E' (7 * a) (7 * b) = dg E a b)
    (h1 : ∀ a b, ¬ (a % 7 = 0 ∧ b % 7 = 0) → (dg E' a b = k ↔ (a, b) ∈ ext))
    (h2 : ∀ a b, (a, b) ∈ ext → ¬ (a % 7 = 0 ∧ b % 7 = 0)) :
    cnt E' k = cnt E k + ext.card := by
  let φ : ℤ × ℤ → ℤ × ℤ := fun v => (7 * v.1, 7 * v.2)
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [φ, Prod.mk.injEq] at h ⊢
    omega
  have hset : (vs E').filter (fun v => dg E' v.1 v.2 = k) =
      ((vs E).filter fun v => dg E v.1 v.2 = k).image φ ∪ ext := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, mem_vs, φ, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨-, h⟩
      by_cases hm : a % 7 = 0 ∧ b % 7 = 0
      · left
        have e1 : a = 7 * (a / 7) := by omega
        have e2 : b = 7 * (b / 7) := by omega
        rw [e1, e2, h0] at h
        exact ⟨a / 7, b / 7, ⟨by omega, h⟩, e1.symm, e2.symm⟩
      · exact Or.inr ((h1 a b hm).1 h)
    · rintro (⟨c, d, ⟨-, h⟩, rfl, rfl⟩ | h)
      · rw [h0]; exact ⟨by omega, h⟩
      · have := (h1 a b (h2 a b h)).2 h
        exact ⟨by omega, this⟩
  rw [cnt, hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hφ, cnt]
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h h'
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
  simp only [φ, Prod.mk.injEq] at hv
  exact h2 a b h' (by omega)

end LatticeCycles
