/-
  "Leaves and branch points in the shadows of a cycle", Construction6.lean.
  The unit edges covered by the modified cycle.
-/
import R.ub16.Construction5

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LatticeCycles
open Shadows

/-! ## The undirected steps after one modification -/

theorem edg_Y (D : Bool) (k : Kind) (x y z : ℤ) (a : Ax) :
    ((x, y, z), a) ∈ edg D k .Y ↔ a = .Y ∧ x = 0 ∧ 0 ≤ y ∧ y ≤ 6 ∧ z = 0 := by
  simp only [edg, lows, rep, List.replicate, sl, low, Dir.move, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h | h | h | h) <;> refine ⟨h.2, ?_⟩ <;> omega
  · rintro ⟨rfl, h⟩; simp only [and_true]; omega

theorem edg_Z (D : Bool) (k : Kind) (x y z : ℤ) (a : Ax) :
    ((x, y, z), a) ∈ edg D k .Z ↔ a = .Z ∧ x = 0 ∧ y = 0 ∧ 0 ≤ z ∧ z ≤ 6 := by
  simp only [edg, lows, rep, List.replicate, sl, low, Dir.move, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h | h | h | h) <;> refine ⟨h.2, ?_⟩ <;> omega
  · rintro ⟨rfl, h⟩; simp only [and_true]; omega

/-- The straight part of the word: all sevenths except the replaced ones. -/
def Strt (D : Bool) (x y z : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ 6 ∧ y = 0 ∧ z = 0 ∧ x ≠ 2 ∧ ¬ (D = true ∧ x = 4)

/-- The undirected steps of the word of kind `k` parallel to the axis `a`. -/
def Loc (D : Bool) (x y z : ℤ) : Kind → Ax → Prop
  | .N, .X => 0 ≤ x ∧ x ≤ 6 ∧ y = 0 ∧ z = 0
  | .N, .Y => False
  | .N, .Z => False
  | .A, .X => Strt D x y z ∨ (x = 2 ∧ y = -1 ∧ z = 1) ∨ (D = true ∧ x = 4 ∧ y = 1 ∧ z = 1)
  | .B, .X => Strt D x y z ∨ (x = 2 ∧ y = 0 ∧ z = 1) ∨ (D = true ∧ x = 4 ∧ y = 0 ∧ z = 1)
  | .C, .X => Strt D x y z ∨ (x = 2 ∧ y = -1 ∧ z = 0) ∨ (D = true ∧ x = 4 ∧ y = 1 ∧ z = 0)
  | .A, .Y => ((x = 2 ∨ x = 3) ∧ y = -1 ∧ z = 1) ∨
      (D = true ∧ (x = 4 ∨ x = 5) ∧ y = 0 ∧ z = 1)
  | .C, .Y => ((x = 2 ∨ x = 3) ∧ y = -1 ∧ z = 0) ∨
      (D = true ∧ (x = 4 ∨ x = 5) ∧ y = 0 ∧ z = 0)
  | .B, .Y => False
  | .C, .Z => False
  | .A, .Z => ((x = 2 ∨ x = 3) ∨ (D = true ∧ (x = 4 ∨ x = 5))) ∧ y = 0 ∧ z = 0
  | .B, .Z => ((x = 2 ∨ x = 3) ∨ (D = true ∧ (x = 4 ∨ x = 5))) ∧ y = 0 ∧ z = 0

theorem edg_X (D : Bool) (k : Kind) (x y z : ℤ) (a : Ax) :
    ((x, y, z), a) ∈ edg D k .X ↔ Loc D x y z k a := by
  cases D <;> cases k <;> cases a <;>
    simp only [edg, lows, rep, word, sl, low, Dir.move, List.map_cons, List.map_nil, Strt, Loc,
      List.cons_append, List.nil_append, Bool.false_eq_true, ite_true, ite_false,
      List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, reduceCtorEq, and_false,
      and_true, true_and, false_and, not_false_eq_true, iff_self] <;> omega

/-- Three parallel steps that can be modified together: the situation of Table 1, with
`(t, u, v) = (x, z, y)`. `S` is the set of undirected steps of the cycle. -/
structure Slot (S : P3 → Ax → Prop) (D : Bool) (j vA vB uA uC : ℤ) : Prop where
  A : S (j, vA, uA) .X
  B : S (j, vB, uA) .X
  C : S (j, vA, uC) .X
  hB : vB ≠ vA
  hC : uC ≠ uA
  onlyU : ∀ v, S (j, v, uA) .X → v = vA ∨ v = vB
  onlyV : ∀ u, S (j, vA, u) .X → u = uA ∨ u = uC
  rA : ∃ t, S (t, vA, uA) .Z
  rB : ∃ t, S (t, vB, uA) .Z
  bC : ∃ t, S (t, vA - 1, uC) .Y
  aC : D = true → ∃ t, S (t, vA, uC) .Y

/-- The kinds of the steps. -/
def kinds (j vA vB uA uC : ℤ) (l : P3) : Kind :=
  if l = (j, vA, uA) then .A else if l = (j, vB, uA) then .B else if l = (j, vA, uC) then .C else .N

section
variable {p0 : P3} {ds : List Dir} {D : Bool} {j vA vB uA uC : ℤ}

/-- The undirected steps of a walk, as a predicate. -/
def St (p0 : P3) (ds : List Dir) (l : P3) (a : Ax) : Prop := (l, a) ∈ lows p0 ds

/-- The modified walk. -/
def new (p0 : P3) (ds : List Dir) (D : Bool) (j vA vB uA uC : ℤ) : List Dir :=
  sub (wrd D (kinds j vA vB uA uC)) p0 ds

variable (T : Slot (St p0 ds) D j vA vB uA uC)
include T

theorem kinds_cases (l : P3) :
    (l = (j, vA, uA) ∧ kinds j vA vB uA uC l = .A) ∨ (l = (j, vB, uA) ∧ kinds j vA vB uA uC l = .B) ∨
    (l = (j, vA, uC) ∧ kinds j vA vB uA uC l = .C) ∨
    (l ≠ (j, vA, uA) ∧ l ≠ (j, vB, uA) ∧ l ≠ (j, vA, uC) ∧ kinds j vA vB uA uC l = .N) := by
  have h1 := T.hB
  have h2 := T.hC
  unfold kinds
  split_ifs with a b c <;> simp_all

omit T in
theorem kA : kinds j vA vB uA uC (j, vA, uA) = .A := by simp [kinds]
theorem kB : kinds j vA vB uA uC (j, vB, uA) = .B := by simp [kinds, T.hB]
theorem kC : kinds j vA vB uA uC (j, vA, uC) = .C := by
  have := T.hC; have := T.hB; simp [kinds, *, Ne.symm]

theorem new_Y (x y z : ℤ) : St (seven p0) (new p0 ds D j vA vB uA uC) (x, y, z) .Y ↔
    (x % 7 = 0 ∧ z % 7 = 0 ∧ St p0 ds (x / 7, y / 7, z / 7) .Y) ∨
    ((((x = 7 * j + 2 ∨ x = 7 * j + 3) ∧ y = 7 * vA - 1) ∨
      (D = true ∧ (x = 7 * j + 4 ∨ x = 7 * j + 5) ∧ y = 7 * vA)) ∧
      (z = 7 * uA + 1 ∨ z = 7 * uC)) := by
  cases D
  all_goals
    simp only [Bool.false_eq_true, true_and, false_and, and_false, or_false, false_or]
    unfold St new
    rw [mem_lows_sub]
    constructor
    · rintro ⟨⟨l1, l2, l3⟩, b, hl, ⟨⟨i1, i2, i3⟩, a⟩, hi, hr, rfl⟩
      simp only [shift, seven, Prod.mk.injEq] at hr
      cases b with
      | Z => rw [edg_Z] at hi; exact absurd hi.1 (by decide)
      | Y =>
        rw [edg_Y] at hi
        obtain ⟨rfl, rfl, rfl⟩ : l1 = x / 7 ∧ l2 = y / 7 ∧ l3 = z / 7 := by omega
        exact Or.inl ⟨by omega, by omega, hl⟩
      | X =>
        rw [edg_X] at hi
        rcases kinds_cases T (l1, l2, l3) with ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨-, -, -, hk⟩ <;>
          simp only [hk, Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true] at hi <;>
          simp only [Prod.mk.injEq] at h <;> right <;> omega
    · rintro (⟨h1, h2, h⟩ | ⟨h, h3 | h3⟩)
      · exact ⟨_, _, h, ((0, y % 7, 0), .Y), (edg_Y _ _ _ _ _ _).2 ⟨rfl, by omega⟩, by
          simp only [shift, seven, Prod.mk.injEq]; omega, rfl⟩
      · refine ⟨_, _, T.A, ((x - 7 * j, y - 7 * vA, z - 7 * uA), .Y), ?_, by
          simp only [shift, seven, Prod.mk.injEq]; omega, rfl⟩
        rw [edg_X, kA]
        simp only [Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true]
        omega
      · refine ⟨_, _, T.C, ((x - 7 * j, y - 7 * vA, z - 7 * uC), .Y), ?_, by
          simp only [shift, seven, Prod.mk.injEq]; omega, rfl⟩
        rw [edg_X, kC T]
        simp only [Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true]
        omega

theorem new_Z (x y z : ℤ) : St (seven p0) (new p0 ds D j vA vB uA uC) (x, y, z) .Z ↔
    (x % 7 = 0 ∧ y % 7 = 0 ∧ St p0 ds (x / 7, y / 7, z / 7) .Z) ∨
    (((x = 7 * j + 2 ∨ x = 7 * j + 3) ∨ (D = true ∧ (x = 7 * j + 4 ∨ x = 7 * j + 5))) ∧
      z = 7 * uA ∧ (y = 7 * vA ∨ y = 7 * vB)) := by
  cases D
  all_goals
    simp only [Bool.false_eq_true, true_and, false_and, and_false, or_false, false_or]
    unfold St new
    rw [mem_lows_sub]
    constructor
    · rintro ⟨⟨l1, l2, l3⟩, b, hl, ⟨⟨i1, i2, i3⟩, a⟩, hi, hr, rfl⟩
      simp only [shift, seven, Prod.mk.injEq] at hr
      cases b with
      | Y => rw [edg_Y] at hi; exact absurd hi.1 (by decide)
      | Z =>
        rw [edg_Z] at hi
        obtain ⟨rfl, rfl, rfl⟩ : l1 = x / 7 ∧ l2 = y / 7 ∧ l3 = z / 7 := by omega
        exact Or.inl ⟨by omega, by omega, hl⟩
      | X =>
        rw [edg_X] at hi
        rcases kinds_cases T (l1, l2, l3) with ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨-, -, -, hk⟩ <;>
          simp only [hk, Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true] at hi <;>
          simp only [Prod.mk.injEq] at h <;> right <;> omega
    · rintro (⟨h1, h2, h⟩ | ⟨h, h2, h3 | h3⟩)
      · exact ⟨_, _, h, ((0, 0, z % 7), .Z), (edg_Z _ _ _ _ _ _).2 ⟨rfl, by omega⟩, by
          simp only [shift, seven, Prod.mk.injEq]; omega, rfl⟩
      · refine ⟨_, _, T.A, ((x - 7 * j, y - 7 * vA, z - 7 * uA), .Z), ?_, by
          simp only [shift, seven, Prod.mk.injEq]; omega, rfl⟩
        rw [edg_X, kA]
        simp only [Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true]
        omega
      · refine ⟨_, _, T.B, ((x - 7 * j, y - 7 * vB, z - 7 * uA), .Z), ?_, by
          simp only [shift, seven, Prod.mk.injEq]; omega, rfl⟩
        rw [edg_X, kB T]
        simp only [Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true]
        omega

theorem new_X (x y z : ℤ) : St (seven p0) (new p0 ds D j vA vB uA uC) (x, y, z) .X ↔
    (y % 7 = 0 ∧ z % 7 = 0 ∧ St p0 ds (x / 7, y / 7, z / 7) .X ∧
      ¬ ((x = 7 * j + 2 ∨ (D = true ∧ x = 7 * j + 4)) ∧
        ((y = 7 * vA ∧ z = 7 * uA) ∨ (y = 7 * vB ∧ z = 7 * uA) ∨ (y = 7 * vA ∧ z = 7 * uC)))) ∨
    (x = 7 * j + 2 ∧ ((y = 7 * vA - 1 ∧ z = 7 * uA + 1) ∨ (y = 7 * vB ∧ z = 7 * uA + 1) ∨
      (y = 7 * vA - 1 ∧ z = 7 * uC))) ∨
    (D = true ∧ x = 7 * j + 4 ∧ ((y = 7 * vA + 1 ∧ z = 7 * uA + 1) ∨
      (y = 7 * vB ∧ z = 7 * uA + 1) ∨ (y = 7 * vA + 1 ∧ z = 7 * uC))) := by
  have t1 := T.hB
  have t2 := T.hC
  have mk : ∀ l : P3, (l, Ax.X) ∈ lows p0 ds →
      ((x - 7 * l.1, y - 7 * l.2.1, z - 7 * l.2.2), Ax.X) ∈ edg D (kinds j vA vB uA uC l) .X →
      ∃ l b, (l, b) ∈ lows p0 ds ∧ ∃ i ∈ edg D (kinds j vA vB uA uC l) b,
        (x, y, z) = shift (seven l) i.1 ∧ Ax.X = i.2 := fun l hl hi =>
    ⟨l, _, hl, _, hi, by simp only [shift, seven, Prod.mk.injEq]; omega, rfl⟩
  cases D
  all_goals
    simp only [Bool.false_eq_true, true_and, false_and, and_false, or_false, false_or]
    unfold St new
    rw [mem_lows_sub]
    constructor
    · rintro ⟨⟨l1, l2, l3⟩, b, hl, ⟨⟨i1, i2, i3⟩, a⟩, hi, hr, rfl⟩
      simp only [shift, seven, Prod.mk.injEq] at hr
      cases b with
      | Y => rw [edg_Y] at hi; exact absurd hi.1 (by decide)
      | Z => rw [edg_Z] at hi; exact absurd hi.1 (by decide)
      | X =>
        rw [edg_X] at hi
        have str : 0 ≤ i1 ∧ i1 ≤ 6 ∧ i2 = 0 ∧ i3 = 0 → (l1, l2, l3) = (x / 7, y / 7, z / 7) := by
          intro h; simp only [Prod.mk.injEq]; omega
        rcases kinds_cases T (l1, l2, l3) with ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨g1, g2, g3, hk⟩ <;>
          simp only [hk, Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true] at hi
        · rcases hi with hi | hi
          · refine Or.inl ⟨by omega, by omega, str (by omega) ▸ hl, ?_⟩
            simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; right; omega
        · rcases hi with hi | hi
          · refine Or.inl ⟨by omega, by omega, str (by omega) ▸ hl, ?_⟩
            simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; right; omega
        · rcases hi with hi | hi
          · refine Or.inl ⟨by omega, by omega, str (by omega) ▸ hl, ?_⟩
            simp only [Prod.mk.injEq] at h; omega
          · simp only [Prod.mk.injEq] at h; right; omega
        · refine Or.inl ⟨by omega, by omega, str (by omega) ▸ hl, ?_⟩
          simp only [Prod.mk.injEq, ne_eq] at g1 g2 g3; omega
    · rintro (⟨h1, h2, h, hne⟩ | h)
      · refine mk _ h ?_
        rw [edg_X]
        rcases kinds_cases T (x / 7, y / 7, z / 7) with ⟨g, hk⟩ | ⟨g, hk⟩ | ⟨g, hk⟩ |
            ⟨g1, g2, g3, hk⟩ <;> simp only [hk, Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
          not_false_eq_true]
        · simp only [Prod.mk.injEq] at g; left; omega
        · simp only [Prod.mk.injEq] at g; left; omega
        · simp only [Prod.mk.injEq] at g; left; omega
        · omega
      · have hc : (z = 7 * uA + 1 ∧ y ≠ 7 * vB) ∨ (z = 7 * uA + 1 ∧ y = 7 * vB) ∨ z = 7 * uC := by
          omega
        rcases hc with hc | hc | hc
        · refine mk _ T.A ?_
          rw [edg_X, kA]
          simp only [Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
            not_false_eq_true]
          omega
        · refine mk _ T.B ?_
          rw [edg_X, kB T]
          simp only [Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
            not_false_eq_true]
          omega
        · refine mk _ T.C ?_
          rw [edg_X, kC T]
          simp only [Loc, Strt, Bool.false_eq_true, true_and, false_and, and_true, and_false, or_false, false_or,
            not_false_eq_true]
          omega

end
end LatticeCycles
