/-
  "Leaves and branch points in the shadows of a cycle", Construction2.lean.
  The modified shadow: attaching a new leaf edge at an interior point of an edge.
-/
import R.ub16.Construction1

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LatticeCycles

/-- A point as seven times a point plus remainders. -/
theorem split7 (r : ℤ) : ∃ a α : ℤ, r = 7 * a + α ∧ 0 ≤ α ∧ α < 7 :=
  ⟨r / 7, r % 7, by omega, by omega, by omega⟩

/-- The edges of the enlarged set that lie on the old edge `((a, b), i)`. -/
def Big (E : Finset E2) (r s : ℤ) : Bool → Prop
  | false => s % 7 = 0 ∧ ((r / 7, s / 7), false) ∈ E
  | true => r % 7 = 0 ∧ ((r / 7, s / 7), true) ∈ E

variable {E E' : Finset E2}

/-- **An edge is replaced by a detour.** The edge from `(j, h)` to `(j + 1, h)` gets a detour on its
third seventh, towards the side `s = 1` or `s = -1`, and if `D` holds another one on its fifth
seventh, towards the side `1`. All degrees are kept and the new points have degree two. -/
theorem detour {j h s : ℤ} {D : Prop} [Decidable D] (hs : s = 1 ∨ s = -1) (he : ((j, h), false) ∈ E)
    (hF : ∀ r t, ((r, t), false) ∈ E' ↔
      (Big E r t false ∧ ¬ (t = 7 * h ∧ (r = 7 * j + 2 ∨ (D ∧ r = 7 * j + 4)))) ∨
      (r = 7 * j + 2 ∧ t = 7 * h + s) ∨ (D ∧ r = 7 * j + 4 ∧ t = 7 * h + 1))
    (hT : ∀ r t, ((r, t), true) ∈ E' ↔ Big E r t true ∨
      ((r = 7 * j + 2 ∨ r = 7 * j + 3) ∧ ((s = 1 ∧ t = 7 * h) ∨ (s = -1 ∧ t = 7 * h - 1))) ∨
      (D ∧ (r = 7 * j + 4 ∨ r = 7 * j + 5) ∧ t = 7 * h)) :
    (∀ a b, dg E' (7 * a) (7 * b) = dg E a b) ∧
    ∀ a b, ¬ (a % 7 = 0 ∧ b % 7 = 0) → dg E' a b = 0 ∨ dg E' a b = 2 := by
  have d1 : ∀ a : ℤ, 7 * a / 7 = a := by omega
  have d2 : ∀ a : ℤ, (7 * a - 1) / 7 = a - 1 := by omega
  constructor
  · intro a b
    show _ + _ + _ + _ = _ + _ + _ + _
    simp only [hF, hT, Big, d1, d2]
    congr 1
    · congr 1
      · congr 1
        · refine if_congr ?_ rfl rfl
          constructor
          · rintro (h | h | h)
            · exact h.1.2
            · omega
            · omega
          · exact fun h => Or.inl ⟨⟨by omega, h⟩, by omega⟩
        · refine if_congr ?_ rfl rfl
          constructor
          · rintro (h | h | h)
            · exact h.1.2
            · omega
            · omega
          · exact fun h => Or.inl ⟨⟨by omega, h⟩, by omega⟩
      · refine if_congr ?_ rfl rfl
        constructor
        · rintro (h | h | h)
          · exact h.2
          · omega
          · omega
        · exact fun h => Or.inl ⟨by omega, h⟩
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro (h | h | h)
        · exact h.2
        · omega
        · omega
      · exact fun h => Or.inl ⟨by omega, h⟩
  · intro r t hrt
    obtain ⟨a, α, rfl, h1, h2⟩ := split7 r
    obtain ⟨b, β, rfl, h3, h4⟩ := split7 t
    have e1 : (7 * a + α) / 7 = a := by omega
    have e2 : (7 * b + β) / 7 = b := by omega
    by_cases hα : α = 0
    · -- on a vertical line
      have e3 : (7 * b + β - 1) / 7 = b := by omega
      have f1 : ((7 * a + α, 7 * b + β), false) ∉ E' := by rw [hF]; unfold Big; omega
      have f2 : ((7 * a + α - 1, 7 * b + β), false) ∉ E' := by rw [hF]; unfold Big; omega
      have f3 : ((7 * a + α, 7 * b + β), true) ∈ E' ↔ ((a, b), true) ∈ E := by
        rw [hT]; unfold Big; rw [e1, e2]
        exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd h (by omega)),
          fun h => Or.inl ⟨by omega, h⟩⟩
      have f4 : ((7 * a + α, 7 * b + β - 1), true) ∈ E' ↔ ((a, b), true) ∈ E := by
        rw [hT]; unfold Big; rw [e1, e3]
        exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd h (by omega)),
          fun h => Or.inl ⟨by omega, h⟩⟩
      unfold dg
      simp only [f1, f2, f3, f4, ite_false]
      split_ifs <;> simp
    · have e3 : (7 * a + α - 1) / 7 = a := by omega
      have f3 : ((7 * a + α, 7 * b + β), true) ∈ E' ↔
          ((α = 2 ∨ α = 3) ∧ a = j ∧
            ((s = 1 ∧ 7 * b + β = 7 * h) ∨ (s = -1 ∧ 7 * b + β = 7 * h - 1))) ∨
          (D ∧ (α = 4 ∨ α = 5) ∧ a = j ∧ 7 * b + β = 7 * h) := by
        rw [hT]; unfold Big
        by_cases hD : D <;> simp only [hD, true_and, false_and, or_false] <;> omega
      have f4 : ((7 * a + α, 7 * b + β - 1), true) ∈ E' ↔
          ((α = 2 ∨ α = 3) ∧ a = j ∧
            ((s = 1 ∧ 7 * b + β = 7 * h + 1) ∨ (s = -1 ∧ 7 * b + β = 7 * h))) ∨
          (D ∧ (α = 4 ∨ α = 5) ∧ a = j ∧ 7 * b + β = 7 * h + 1) := by
        rw [hT]; unfold Big
        by_cases hD : D <;> simp only [hD, true_and, false_and, or_false] <;> omega
      by_cases near : a = j ∧ (7 * h - 1 ≤ 7 * b + β ∧ 7 * b + β ≤ 7 * h + 1)
      · obtain ⟨rfl, n1, n2⟩ := near
        have f1 : ((7 * a + α, 7 * b + β), false) ∈ E' ↔
            (7 * b + β = 7 * h ∧ ¬ (α = 2 ∨ (D ∧ α = 4))) ∨ (α = 2 ∧ 7 * b + β = 7 * h + s) ∨
            (D ∧ α = 4 ∧ 7 * b + β = 7 * h + 1) := by
          rw [hF]; unfold Big; rw [e1, e2]
          have : 7 * b + β = 7 * h → ((a, b), false) ∈ E := fun g => by
            rw [show b = h by omega]; exact he
          by_cases hD : D <;> simp only [hD, true_and, false_and, or_false] <;> constructor <;>
            intro g
          · omega
          · rcases g with g | g
            · exact Or.inl ⟨⟨by omega, this g.1⟩, by omega⟩
            · right; omega
          · omega
          · rcases g with g | g
            · exact Or.inl ⟨⟨by omega, this g.1⟩, by omega⟩
            · right; omega
        have f2 : ((7 * a + α - 1, 7 * b + β), false) ∈ E' ↔
            (7 * b + β = 7 * h ∧ ¬ (α = 3 ∨ (D ∧ α = 5))) ∨ (α = 3 ∧ 7 * b + β = 7 * h + s) ∨
            (D ∧ α = 5 ∧ 7 * b + β = 7 * h + 1) := by
          rw [hF]; unfold Big; rw [e3, e2]
          have : 7 * b + β = 7 * h → ((a, b), false) ∈ E := fun g => by
            rw [show b = h by omega]; exact he
          by_cases hD : D <;> simp only [hD, true_and, false_and, or_false] <;> constructor <;>
            intro g
          · omega
          · rcases g with g | g
            · exact Or.inl ⟨⟨by omega, this g.1⟩, by omega⟩
            · right; omega
          · omega
          · rcases g with g | g
            · exact Or.inl ⟨⟨by omega, this g.1⟩, by omega⟩
            · right; omega
        generalize 7 * b + β = t at *
        unfold dg
        simp only [f1, f2, f3, f4]
        have ht : t = 7 * h - 1 ∨ t = 7 * h ∨ t = 7 * h + 1 := by omega
        have hα' : α = 1 ∨ α = 2 ∨ α = 3 ∨ α = 4 ∨ α = 5 ∨ α = 6 := by omega
        clear f1 f2 f3 f4 hF hT hrt e1 e2 e3 n1 n2
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
          rcases hα' with rfl | rfl | rfl | rfl | rfl | rfl <;> by_cases hD : D <;> simp [hD] <;> omega
      · have f1 : ((7 * a + α, 7 * b + β), false) ∈ E' ↔ β = 0 ∧ ((a, b), false) ∈ E := by
          rw [hF]; unfold Big; rw [e1, e2]
          exact ⟨fun g => g.elim (fun g => ⟨by omega, g.1.2⟩) (fun g => absurd g (by omega)),
            fun g => Or.inl ⟨⟨by omega, g.2⟩, by omega⟩⟩
        have f2 : ((7 * a + α - 1, 7 * b + β), false) ∈ E' ↔ β = 0 ∧ ((a, b), false) ∈ E := by
          rw [hF]; unfold Big; rw [e3, e2]
          exact ⟨fun g => g.elim (fun g => ⟨by omega, g.1.2⟩) (fun g => absurd g (by omega)),
            fun g => Or.inl ⟨⟨by omega, g.2⟩, by omega⟩⟩
        have g3 : ((7 * a + α, 7 * b + β), true) ∉ E' := by rw [f3]; omega
        have g4 : ((7 * a + α, 7 * b + β - 1), true) ∉ E' := by rw [f4]; omega
        unfold dg
        simp only [f1, f2, g3, g4, ite_false]
        split_ifs <;> simp

end LatticeCycles
