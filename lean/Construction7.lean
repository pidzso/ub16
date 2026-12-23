/-
  "Leaves and branch points in the shadows of a cycle", Construction7.lean.
  The three shadows of the modified cycle and their numbers of branch points.
-/
import R.ub16.Construction3
import R.ub16.Construction6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LatticeCycles
open Shadows

/-! ## The three shadows as sets of unit edges -/

def pr₁ : P3 × Ax → Option E2
  | ((_, _, _), .X) => none
  | ((_, b, c), .Y) => some ((b, c), false)
  | ((_, b, c), .Z) => some ((b, c), true)
def pr₂ : P3 × Ax → Option E2
  | ((a, _, c), .X) => some ((a, c), false)
  | ((_, _, _), .Y) => none
  | ((a, _, c), .Z) => some ((a, c), true)
def pr₃ : P3 × Ax → Option E2
  | ((a, b, _), .X) => some ((a, b), false)
  | ((a, b, _), .Y) => some ((a, b), true)
  | ((_, _, _), .Z) => none

/-- The edges of the `yz`-, `xz`- and `xy`-shadow. -/
def E₁ (p0 : P3) (ds : List Dir) : Finset E2 := ((lows p0 ds).filterMap pr₁).toFinset
def E₂ (p0 : P3) (ds : List Dir) : Finset E2 := ((lows p0 ds).filterMap pr₂).toFinset
def E₃ (p0 : P3) (ds : List Dir) : Finset E2 := ((lows p0 ds).filterMap pr₃).toFinset

section
variable {p0 : P3} {ds : List Dir}

theorem mem_E₁ (r t : ℤ) : (((r, t), false) ∈ E₁ p0 ds ↔ ∃ x, St p0 ds (x, r, t) .Y) ∧
    (((r, t), true) ∈ E₁ p0 ds ↔ ∃ x, St p0 ds (x, r, t) .Z) := by
  simp only [E₁, List.mem_toFinset, List.mem_filterMap, St]
  constructor <;> constructor
  · rintro ⟨⟨⟨a, b, c⟩, i⟩, h, h'⟩
    cases i <;> simp only [pr₁, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h'
    obtain ⟨rfl, rfl⟩ := h'; exact ⟨a, h⟩
  · rintro ⟨x, h⟩; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨⟨a, b, c⟩, i⟩, h, h'⟩
    cases i <;> simp only [pr₁, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h'
    obtain ⟨rfl, rfl⟩ := h'; exact ⟨a, h⟩
  · rintro ⟨x, h⟩; exact ⟨_, h, rfl⟩

theorem mem_E₂ (r t : ℤ) : (((r, t), false) ∈ E₂ p0 ds ↔ ∃ y, St p0 ds (r, y, t) .X) ∧
    (((r, t), true) ∈ E₂ p0 ds ↔ ∃ y, St p0 ds (r, y, t) .Z) := by
  simp only [E₂, List.mem_toFinset, List.mem_filterMap, St]
  constructor <;> constructor
  · rintro ⟨⟨⟨a, b, c⟩, i⟩, h, h'⟩
    cases i <;> simp only [pr₂, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h'
    obtain ⟨rfl, rfl⟩ := h'; exact ⟨b, h⟩
  · rintro ⟨x, h⟩; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨⟨a, b, c⟩, i⟩, h, h'⟩
    cases i <;> simp only [pr₂, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h'
    obtain ⟨rfl, rfl⟩ := h'; exact ⟨b, h⟩
  · rintro ⟨x, h⟩; exact ⟨_, h, rfl⟩

theorem mem_E₃ (r t : ℤ) : (((r, t), false) ∈ E₃ p0 ds ↔ ∃ z, St p0 ds (r, t, z) .X) ∧
    (((r, t), true) ∈ E₃ p0 ds ↔ ∃ z, St p0 ds (r, t, z) .Y) := by
  simp only [E₃, List.mem_toFinset, List.mem_filterMap, St]
  constructor <;> constructor
  · rintro ⟨⟨⟨a, b, c⟩, i⟩, h, h'⟩
    cases i <;> simp only [pr₃, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h'
    obtain ⟨rfl, rfl⟩ := h'; exact ⟨c, h⟩
  · rintro ⟨x, h⟩; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨⟨a, b, c⟩, i⟩, h, h'⟩
    cases i <;> simp only [pr₃, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h'
    obtain ⟨rfl, rfl⟩ := h'; exact ⟨c, h⟩
  · rintro ⟨x, h⟩; exact ⟨_, h, rfl⟩

variable {D : Bool} {j vA vB uA uC : ℤ} (T : Slot (St p0 ds) D j vA vB uA uC)
include T

/-- In the `xz`-shadow an edge is replaced by a detour. -/
theorem new_E₂ (k : ℕ) (h0 : k ≠ 0) (h2 : k ≠ 2) :
    cnt (E₂ (seven p0) (new p0 ds D j vA vB uA uC)) k = cnt (E₂ p0 ds) k := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, (D = true ↔ e = 1) := ⟨if D then 1 else 0, by cases D <;> simp⟩
  have hB := T.hB
  have hC := T.hC
  have := detour (E := E₂ p0 ds) (E' := E₂ (seven p0) (new p0 ds D j vA vB uA uC)) (j := j)
    (h := uA) (s := 1) (D := D = true) (Or.inl rfl) ((mem_E₂ _ _).1.2 ⟨_, T.A⟩) ?_ ?_
  · rw [cnt_transport h0 ∅ this.1 ?_ (by simp), Finset.card_empty, add_zero]
    intro a b hab
    have := this.2 a b hab
    simp only [Finset.notMem_empty, iff_false]
    omega
  · intro r t
    rw [(mem_E₂ _ _).1]
    simp only [new_X T, Big, he]
    constructor
    · rintro ⟨y, ⟨h1, h2, h3, h4⟩ | ⟨h1, h | h | h⟩ | ⟨h0, h1, h | h | h⟩⟩
      · by_cases hh : t = 7 * uA ∧ (r = 7 * j + 2 ∨ (e = 1 ∧ r = 7 * j + 4))
        · exfalso
          have e1 : r / 7 = j := by omega
          have e2 : t / 7 = uA := by omega
          rw [e1, e2] at h3
          have := T.onlyU _ h3
          omega
        · exact Or.inl ⟨⟨h2, (mem_E₂ _ _).1.2 ⟨_, h3⟩⟩, hh⟩
      · exact Or.inr (Or.inl ⟨h1, h.2⟩)
      · exact Or.inr (Or.inl ⟨h1, h.2⟩)
      · refine Or.inl ⟨⟨by omega, ?_⟩, by omega⟩
        rw [show r / 7 = j by omega, show t / 7 = uC by omega]
        exact (mem_E₂ _ _).1.2 ⟨_, T.C⟩
      · exact Or.inr (Or.inr ⟨h0, h1, h.2⟩)
      · exact Or.inr (Or.inr ⟨h0, h1, h.2⟩)
      · refine Or.inl ⟨⟨by omega, ?_⟩, by omega⟩
        rw [show r / 7 = j by omega, show t / 7 = uC by omega]
        exact (mem_E₂ _ _).1.2 ⟨_, T.C⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
      · obtain ⟨y, hy⟩ := (mem_E₂ _ _).1.1 h2
        by_cases hh : y = vA ∧ t = 7 * uC ∧ (r = 7 * j + 2 ∨ (e = 1 ∧ r = 7 * j + 4))
        · obtain ⟨-, h4, h5 | ⟨h5, h6⟩⟩ := hh
          · exact ⟨7 * vA - 1, Or.inr (Or.inl ⟨h5, Or.inr (Or.inr ⟨rfl, h4⟩)⟩)⟩
          · exact ⟨7 * vA + 1, Or.inr (Or.inr ⟨h5, h6, Or.inr (Or.inr ⟨rfl, h4⟩)⟩)⟩
        · refine ⟨7 * y, Or.inl ⟨by omega, h1, ?_, by omega⟩⟩
          rwa [show 7 * y / 7 = y by omega]
      · exact ⟨7 * vB, Or.inr (Or.inl ⟨h1, Or.inr (Or.inl ⟨rfl, h2⟩)⟩)⟩
      · exact ⟨7 * vB, Or.inr (Or.inr ⟨h0, h1, Or.inr (Or.inl ⟨rfl, h2⟩)⟩)⟩
  · intro r t
    rw [(mem_E₂ _ _).2]
    simp only [new_Z T, Big, he]
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
      · exact Or.inl ⟨h1, (mem_E₂ _ _).2.2 ⟨_, h3⟩⟩
      · right; simp only [true_and, false_and, and_true, false_or, or_false, Int.reduceNeg, Int.reduceEq]; omega
    · rintro (⟨h1, h2⟩ | h)
      · obtain ⟨y, hy⟩ := (mem_E₂ _ _).2.1 h2
        refine ⟨7 * y, Or.inl ⟨h1, by omega, ?_⟩⟩
        rwa [show 7 * y / 7 = y by omega]
      · exact ⟨7 * vA, Or.inr (by omega)⟩

/-- In the `xy`-shadow an edge is replaced by a detour. -/
theorem new_E₃ (k : ℕ) (h0 : k ≠ 0) (h2 : k ≠ 2) :
    cnt (E₃ (seven p0) (new p0 ds D j vA vB uA uC)) k = cnt (E₃ p0 ds) k := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, (D = true ↔ e = 1) := ⟨if D then 1 else 0, by cases D <;> simp⟩
  have hB := T.hB
  have hC := T.hC
  have := detour (E := E₃ p0 ds) (E' := E₃ (seven p0) (new p0 ds D j vA vB uA uC)) (j := j)
    (h := vA) (s := -1) (D := D = true) (Or.inr rfl) ((mem_E₃ _ _).1.2 ⟨_, T.A⟩) ?_ ?_
  · rw [cnt_transport h0 ∅ this.1 ?_ (by simp), Finset.card_empty, add_zero]
    intro a b hab
    have := this.2 a b hab
    simp only [Finset.notMem_empty, iff_false]
    omega
  · intro r t
    rw [(mem_E₃ _ _).1]
    simp only [new_X T, Big, he]
    constructor
    · rintro ⟨z, ⟨h1, h2, h3, h4⟩ | ⟨h1, h | h | h⟩ | ⟨h0, h1, h | h | h⟩⟩
      · by_cases hh : t = 7 * vA ∧ (r = 7 * j + 2 ∨ (e = 1 ∧ r = 7 * j + 4))
        · exfalso
          have e1 : r / 7 = j := by omega
          have e2 : t / 7 = vA := by omega
          rw [e1, e2] at h3
          have := T.onlyV _ h3
          omega
        · exact Or.inl ⟨⟨h1, (mem_E₃ _ _).1.2 ⟨_, h3⟩⟩, hh⟩
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
      · refine Or.inl ⟨⟨by omega, ?_⟩, by omega⟩
        rw [show r / 7 = j by omega, show t / 7 = vB by omega]
        exact (mem_E₃ _ _).1.2 ⟨_, T.B⟩
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
      · exact Or.inr (Or.inr ⟨h0, h1, h.1⟩)
      · refine Or.inl ⟨⟨by omega, ?_⟩, by omega⟩
        rw [show r / 7 = j by omega, show t / 7 = vB by omega]
        exact (mem_E₃ _ _).1.2 ⟨_, T.B⟩
      · exact Or.inr (Or.inr ⟨h0, h1, h.1⟩)
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
      · obtain ⟨z, hz⟩ := (mem_E₃ _ _).1.1 h2
        by_cases hh : z = uA ∧ t = 7 * vB ∧ (r = 7 * j + 2 ∨ (e = 1 ∧ r = 7 * j + 4))
        · obtain ⟨-, h4, h5 | ⟨h5, h6⟩⟩ := hh
          · exact ⟨7 * uA + 1, Or.inr (Or.inl ⟨h5, Or.inr (Or.inl ⟨h4, rfl⟩)⟩)⟩
          · exact ⟨7 * uA + 1, Or.inr (Or.inr ⟨h5, h6, Or.inr (Or.inl ⟨h4, rfl⟩)⟩)⟩
        · refine ⟨7 * z, Or.inl ⟨h1, by omega, ?_, by omega⟩⟩
          rwa [show 7 * z / 7 = z by omega]
      · exact ⟨7 * uC, Or.inr (Or.inl ⟨h1, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩)⟩
      · exact ⟨7 * uC, Or.inr (Or.inr ⟨h0, h1, Or.inr (Or.inr ⟨h2, rfl⟩)⟩)⟩
  · intro r t
    rw [(mem_E₃ _ _).2]
    simp only [new_Y T, Big, he]
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, (mem_E₃ _ _).2.2 ⟨_, h3⟩⟩
      · right; simp only [true_and, false_and, and_true, false_or, or_false, Int.reduceNeg, Int.reduceEq]; omega
    · rintro (⟨h1, h2⟩ | h)
      · obtain ⟨z, hz⟩ := (mem_E₃ _ _).2.1 h2
        refine ⟨7 * z, Or.inl ⟨h1, by omega, ?_⟩⟩
        rwa [show 7 * z / 7 = z by omega]
      · exact ⟨7 * uC, Or.inr (by omega)⟩

/-- In the `yz`-shadow a branch point appears, of degree three with one new leaf or, if `D` holds, of
degree four with two new leaves. -/
theorem new_E₁ :
    cnt (E₁ (seven p0) (new p0 ds D j vA vB uA uC)) 1 = cnt (E₁ p0 ds) 1 + (if D then 2 else 1) ∧
    cnt (E₁ (seven p0) (new p0 ds D j vA vB uA uC)) 3 = cnt (E₁ p0 ds) 3 + (if D then 0 else 1) ∧
    cnt (E₁ (seven p0) (new p0 ds D j vA vB uA uC)) 4 = cnt (E₁ p0 ds) 4 + (if D then 1 else 0) := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, (D = true ↔ e = 1) := ⟨if D then 1 else 0, by cases D <;> simp⟩
  have hB := T.hB
  have hC := T.hC
  have := pendant (E := E₁ p0 ds) (E' := E₁ (seven p0) (new p0 ds D j vA vB uA uC)) (p := vA)
    (q := uA) (D := D = true) ((mem_E₁ _ _).2.2 T.rA) ?_ ?_
  · obtain ⟨h0, h1⟩ := this
    have c1 : ((7 * vA - 1, 7 * uA + 1) : ℤ × ℤ) ≠ (7 * vA + 1, 7 * uA + 1) := by simp; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [cnt_transport (by decide)
        (if D then {(7 * vA - 1, 7 * uA + 1), (7 * vA + 1, 7 * uA + 1)} else {(7 * vA - 1, 7 * uA + 1)})
        h0]
      · cases D <;> simp [Finset.card_pair c1]
      · intro a b hab
        rw [h1 a b hab]
        cases D <;> simp only [ite_true, ite_false, Bool.false_eq_true, eq_self, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, false_and, true_and, or_false] <;> split_ifs <;> first | omega | exact not_false | (rw [false_iff]; omega)
      · intro a b
        cases D <;> simp only [ite_true, ite_false, Bool.false_eq_true, eq_self, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · rw [cnt_transport (by decide) (if D then ∅ else {(7 * vA, 7 * uA + 1)}) h0]
      · cases D <;> simp
      · intro a b hab
        rw [h1 a b hab]
        cases D <;> simp only [ite_true, ite_false, Bool.false_eq_true, eq_self, Finset.notMem_empty,
          Finset.mem_singleton, Prod.mk.injEq, false_and, true_and, or_false, iff_false] <;>
          split_ifs <;> first | omega | exact not_false | (rw [false_iff]; omega)
      · intro a b
        cases D <;> simp only [ite_true, ite_false, Bool.false_eq_true, eq_self, Finset.notMem_empty,
          Finset.mem_singleton, Prod.mk.injEq, false_imp_iff] <;> omega
    · rw [cnt_transport (by decide) (if D then {(7 * vA, 7 * uA + 1)} else ∅) h0]
      · cases D <;> simp
      · intro a b hab
        rw [h1 a b hab]
        cases D <;> simp only [ite_true, ite_false, Bool.false_eq_true, eq_self, Finset.notMem_empty,
          Finset.mem_singleton, Prod.mk.injEq, false_and, true_and, or_false, iff_false] <;>
          split_ifs <;> first | omega | exact not_false | (rw [false_iff]; omega)
      · intro a b
        cases D <;> simp only [ite_true, ite_false, Bool.false_eq_true, eq_self, Finset.notMem_empty,
          Finset.mem_singleton, Prod.mk.injEq, false_imp_iff] <;> omega
  · intro r t
    rw [(mem_E₁ _ _).2]
    simp only [new_Z T, Big, he]
    constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3 | h3⟩⟩
      · exact ⟨h2, (mem_E₁ _ _).2.2 ⟨_, h3⟩⟩
      · refine ⟨by omega, ?_⟩
        rw [show r / 7 = vA by omega, show t / 7 = uA by omega]
        exact (mem_E₁ _ _).2.2 T.rA
      · refine ⟨by omega, ?_⟩
        rw [show r / 7 = vB by omega, show t / 7 = uA by omega]
        exact (mem_E₁ _ _).2.2 T.rB
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := (mem_E₁ _ _).2.1 h2
      refine ⟨7 * x, Or.inl ⟨by omega, h1, ?_⟩⟩
      rwa [show 7 * x / 7 = x by omega]
  · intro r t
    rw [(mem_E₁ _ _).1]
    simp only [new_Y T, Big, he]
    constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩⟩
      · exact Or.inl ⟨h2, (mem_E₁ _ _).1.2 ⟨_, h3⟩⟩
      · right; omega
      · left
        refine ⟨by omega, ?_⟩
        rw [show t / 7 = uC by omega]
        rcases h1 with h1 | h1
        · rw [show r / 7 = vA - 1 by omega]
          exact (mem_E₁ _ _).1.2 T.bC
        · rw [show r / 7 = vA by omega]
          exact (mem_E₁ _ _).1.2 (T.aC (he.2 h1.1))
    · rintro (⟨h1, h2⟩ | ⟨h1 | h1, h2⟩)
      · obtain ⟨x, hx⟩ := (mem_E₁ _ _).1.1 h2
        refine ⟨7 * x, Or.inl ⟨by omega, h1, ?_⟩⟩
        rwa [show 7 * x / 7 = x by omega]
      · exact ⟨7 * j + 2, Or.inr ⟨Or.inl ⟨Or.inl rfl, h1⟩, Or.inl h2⟩⟩
      · exact ⟨7 * j + 4, Or.inr ⟨Or.inr ⟨h1.1, Or.inl rfl, h1.2⟩, Or.inl h2⟩⟩
end
end LatticeCycles
