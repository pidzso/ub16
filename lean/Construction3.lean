/-
  "Leaves and branch points in the shadows of a cycle", Construction3.lean.
  The modified shadow with a branch point of degree four.
-/
import R.ub16.Construction2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LatticeCycles

variable {E E' : Finset E2}

/-- **New leaves.** The enlarged set gets a new edge at the first interior point of the old edge from
`(p, q)` in the second direction, on the side `-1`, and if `D` holds another one on the side `1`. -/
theorem pendant {p q : ℤ} {D : Prop} [Decidable D] (he : ((p, q), true) ∈ E)
    (hT : ∀ r t, ((r, t), true) ∈ E' ↔ Big E r t true)
    (hF : ∀ r t, ((r, t), false) ∈ E' ↔ Big E r t false ∨
      ((r = 7 * p - 1 ∨ (D ∧ r = 7 * p)) ∧ t = 7 * q + 1)) :
    (∀ a b, dg E' (7 * a) (7 * b) = dg E a b) ∧
    ∀ a b, ¬ (a % 7 = 0 ∧ b % 7 = 0) → dg E' a b =
      if b = 7 * q + 1 ∧ a = 7 * p then (if D then 4 else 3)
      else if b = 7 * q + 1 ∧ (a = 7 * p - 1 ∨ (D ∧ a = 7 * p + 1)) then 1
      else if (((a / 7, b / 7), false) ∈ E ∧ b % 7 = 0) ∨ (((a / 7, b / 7), true) ∈ E ∧ a % 7 = 0)
        then 2 else 0 := by
  have d1 : ∀ a : ℤ, 7 * a / 7 = a := by omega
  have d2 : ∀ a : ℤ, (7 * a - 1) / 7 = a - 1 := by omega
  constructor
  · intro a b
    show _ + _ + _ + _ = _ + _ + _ + _
    simp only [hF, hT, Big, d1, d2]
    congr 1
    · congr 1
      · congr 1
        · refine if_congr ⟨?_, fun h => Or.inl ⟨by omega, h⟩⟩ rfl rfl
          rintro (h | h)
          · exact h.2
          · omega
        · refine if_congr ⟨?_, fun h => Or.inl ⟨by omega, h⟩⟩ rfl rfl
          rintro (h | h)
          · exact h.2
          · omega
      · exact if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl
    · exact if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl
  · intro r t hrt
    obtain ⟨a, α, rfl, h1, h2⟩ := split7 r
    obtain ⟨b, β, rfl, h3, h4⟩ := split7 t
    have e1 : (7 * a + α) / 7 = a := by omega
    have e2 : (7 * b + β) / 7 = b := by omega
    unfold dg
    simp only [hF, hT, Big]
    by_cases hD : D
    all_goals
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := by omega
        have e3 : (7 * b + β - 1) / 7 = b := by omega
        have hab : a = p → b = q → ((a, b), true) ∈ E := by rintro rfl rfl; exact he
        simp only [e1, e2, e3, hD, true_and, false_and, or_false, and_false, ite_true, ite_false]
        by_cases hP : ((a, b), true) ∈ E
        · simp only [hP, and_true, true_and]
          split_ifs <;> omega
        · have hab' : ¬ (a = p ∧ b = q) := fun h => hP (hab h.1 h.2)
          simp only [hP, and_false, false_and, or_false]
          split_ifs <;> omega
      · have e3 : (7 * a + α - 1) / 7 = a := by omega
        simp only [e1, e2, e3, hD, true_and, false_and, or_false, and_false, ite_true, ite_false]
        by_cases hP : ((a, b), false) ∈ E
        · simp only [hP, and_true, true_and]
          split_ifs <;> omega
        · simp only [hP, and_false, false_and, false_or]
          split_ifs <;> omega

end LatticeCycles
