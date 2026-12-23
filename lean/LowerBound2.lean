/-
  "Leaves and branch points in the shadows of a cycle", LowerBound2.lean.
  Two crossing lattice paths in a box share a vertex.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

namespace LatticeCycles

/-! ## Two crossing lattice paths in a box share a vertex -/

/-- `(p, q)` and `(p', q')` are one unit apart in `ℤ²`. -/
def Unit2 (p q p' q' : ℤ) : Prop :=
  (p = p' ∧ (q' = q + 1 ∨ q = q' + 1)) ∨ (q = q' ∧ (p' = p + 1 ∨ p = p' + 1))

theorem tele (F : ℕ → ZMod 2) {c d : ℕ} (h : c ≤ d) :
    ∑ l ∈ Finset.Ico c d, (F l + F (l + 1)) = F c + F d := by
  induction d, h using Nat.le_induction with
  | base => simp [CharTwo.add_self_eq_zero]
  | succ d h ih =>
    rw [Finset.sum_Ico_succ_top h, ih]
    have := CharTwo.add_self_eq_zero (F d)
    linear_combination this

/-- The number, modulo two, of horizontal steps of the path `(g l, f l)`, `c ≤ l ≤ d`, between the
columns `h` and `h + 1` and below height `v`. -/
def below (f g : ℕ → ℤ) (c d : ℕ) (h v : ℤ) : ZMod 2 :=
  ∑ l ∈ Finset.Ico c d,
    if ((g l = h ∧ g (l + 1) = h + 1) ∨ (g l = h + 1 ∧ g (l + 1) = h)) ∧ f l < v then 1 else 0

variable {f g : ℕ → ℤ} {c d : ℕ}

theorem below_vert (hu : ∀ l, c ≤ l → l < d → Unit2 (f l) (g l) (f (l + 1)) (g (l + 1)))
    {h v : ℤ} (ha : ∀ l, c ≤ l → l ≤ d → ¬ (f l = v ∧ g l = h)) :
    below f g c d h (v + 1) = below f g c d h v := by
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Ico] at hl
  have h1 := hu l hl.1 hl.2
  have h2 := ha l hl.1 hl.2.le
  have h3 := ha (l + 1) (by omega) hl.2
  unfold Unit2 at h1
  exact if_congr (by omega) rfl rfl

theorem below_horiz (hcd : c ≤ d)
    (hu : ∀ l, c ≤ l → l < d → Unit2 (f l) (g l) (f (l + 1)) (g (l + 1)))
    {h v : ℤ} (ha : ∀ l, c ≤ l → l ≤ d → ¬ (f l = v ∧ g l = h + 1)) :
    below f g c d (h + 1) v + below f g c d h v =
      (if g c = h + 1 ∧ f c < v then 1 else 0) + (if g d = h + 1 ∧ f d < v then 1 else 0) := by
  rw [← tele (fun l => if g l = h + 1 ∧ f l < v then (1 : ZMod 2) else 0) hcd, below, below,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Ico] at hl
  have h1 := hu l hl.1 hl.2
  have h2 := ha l hl.1 hl.2.le
  have h3 := ha (l + 1) (by omega) hl.2
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold Unit2 at h1
  split_ifs <;> first | omega | simp [h11]

theorem below_top (hcd : c ≤ d)
    (hu : ∀ l, c ≤ l → l < d → Unit2 (f l) (g l) (f (l + 1)) (g (l + 1)))
    {h v : ℤ} (hv : ∀ l, c ≤ l → l ≤ d → f l ≤ v)
    (ha : ∀ l, c ≤ l → l ≤ d → ¬ (f l = v ∧ g l = h)) :
    below f g c d h v = (if g c ≤ h then 1 else 0) + (if g d ≤ h then 1 else 0) := by
  rw [← tele (fun l => if g l ≤ h then (1 : ZMod 2) else 0) hcd, below]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Ico] at hl
  have h1 := hu l hl.1 hl.2
  have h2 := ha l hl.1 hl.2.le
  have h3 := ha (l + 1) (by omega) hl.2
  have h4 := hv l hl.1 hl.2.le
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold Unit2 at h1
  split_ifs <;> first | omega | simp [h11]

/-- **Lemma 3 of Bose et al. on the lattice.** In the box `m ≤ f ≤ M`, `m' ≤ g ≤ M'` a lattice path
from `f = m` to `f = M` and a lattice path from `g = m'` to `g = M'` have a common vertex. -/
theorem cross {F H : ℕ → ℤ} {a b : ℕ} {m M m' M' : ℤ} (hcd : c ≤ d) (hab : a ≤ b)
    (hgM : m' < M')
    (hu : ∀ l, c ≤ l → l < d → Unit2 (f l) (g l) (f (l + 1)) (g (l + 1)))
    (hU : ∀ l, a ≤ l → l < b → Unit2 (F l) (H l) (F (l + 1)) (H (l + 1)))
    (hf : ∀ l, c ≤ l → l ≤ d → m ≤ f l ∧ f l ≤ M ∧ m' ≤ g l ∧ g l ≤ M')
    (hF : ∀ l, a ≤ l → l ≤ b → m ≤ F l ∧ F l ≤ M ∧ m' ≤ H l ∧ H l ≤ M')
    (hg : (g c = m' ∧ g d = M') ∨ (g c = M' ∧ g d = m'))
    (hFe : (F a = m ∧ F b = M) ∨ (F a = M ∧ F b = m)) :
    ∃ i j, a ≤ i ∧ i ≤ b ∧ c ≤ j ∧ j ≤ d ∧ F i = f j ∧ H i = g j := by
  by_contra hcon
  push Not at hcon
  -- `r` is the height of the end of the crossing path on the side `g = M'`
  obtain ⟨r, hr, hrm⟩ : ∃ r : ℤ, (∀ h v : ℤ, m' ≤ h →
      (if g c = h + 1 ∧ f c < v then (1 : ZMod 2) else 0) + (if g d = h + 1 ∧ f d < v then 1 else 0)
        = if M' = h + 1 ∧ r < v then 1 else 0) ∧ (m ≤ r ∧ r ≤ M ∧ ∃ j, c ≤ j ∧ j ≤ d ∧ f j = r ∧ g j = M') := by
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨f d, fun h v hh => ?_, (hf d hcd le_rfl).1, (hf d hcd le_rfl).2.1, d, hcd, le_rfl, rfl, h2⟩
      split_ifs <;> first | omega | simp
    · refine ⟨f c, fun h v hh => ?_, (hf c le_rfl hcd).1, (hf c le_rfl hcd).2.1, c, le_rfl, hcd, rfl, h1⟩
      split_ifs <;> first | omega | simp
  let C : ℤ → ℤ → ZMod 2 := fun h v => below f g c d h v + if M' = h ∧ r < v then 1 else 0
  obtain ⟨hr1, hr2, j0, j1, j2, j3, j4⟩ := hrm
  have two : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  have vert : ∀ h v, (∀ l, c ≤ l → l ≤ d → ¬ (f l = v ∧ g l = h)) → C h (v + 1) = C h v := by
    intro h v ha
    have := ha j0 j1 j2
    simp only [C, below_vert hu ha]
    congr 1
    exact if_congr (by omega) rfl rfl
  have horiz : ∀ h v, m' ≤ h → h + 1 ≤ M' → (∀ l, c ≤ l → l ≤ d → ¬ (f l = v ∧ g l = h + 1)) →
      C (h + 1) v = C h v := by
    intro h v h1 h2 ha
    have e := below_horiz hcd hu ha
    rw [hr h v h1] at e
    have e2 : (if M' = h ∧ r < v then (1 : ZMod 2) else 0) = 0 := ite_eq_right (by omega)
    simp only [C, e2]
    have := two (if M' = h + 1 ∧ r < v then (1 : ZMod 2) else 0)
    have := two (below f g c d h v)
    linear_combination e + this - (two (below f g c d h v)) + ‹(if M' = h + 1 ∧ r < v then (1 : ZMod 2) else 0) + _ = 0› - two (below f g c d h v)
  have const : ∀ l, a ≤ l → l ≤ b → C (H l) (F l) = C (H a) (F a) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ l hl ih =>
      intro hb
      rw [← ih (by omega)]
      have n1 : ∀ k, c ≤ k → k ≤ d → ¬ (f k = F l ∧ g k = H l) := fun k h1 h2 h3 =>
        hcon l k hl (by omega) h1 h2 h3.1.symm h3.2.symm
      have n2 : ∀ k, c ≤ k → k ≤ d → ¬ (f k = F (l + 1) ∧ g k = H (l + 1)) := fun k h1 h2 h3 =>
        hcon (l + 1) k (by omega) hb h1 h2 h3.1.symm h3.2.symm
      have b1 := hF l hl (by omega)
      have b2 := hF (l + 1) (by omega) hb
      rcases hU l hl (by omega) with ⟨e, h | h⟩ | ⟨e, h | h⟩
      · rw [← e, h]; rw [← e, h] at n2; exact horiz _ _ b1.2.2.1 (by omega) n2
      · rw [← e, h]; rw [h] at n1; exact (horiz _ _ b2.2.2.1 (by omega) n1).symm
      · rw [← e, h]; exact vert _ _ n1
      · rw [← e, h]; rw [← e] at n2; exact (vert _ _ n2).symm
  have bot : ∀ h, C h m = 0 := by
    intro h
    have : below f g c d h m = 0 := Finset.sum_eq_zero fun l hl => by
      rw [Finset.mem_Ico] at hl
      have := hf l hl.1 hl.2.le
      exact ite_eq_right (by omega)
    simp only [C, this]
    rw [ite_eq_right (by omega), add_zero]
  have top : ∀ h, m' ≤ h → h ≤ M' → (∀ l, c ≤ l → l ≤ d → ¬ (f l = M ∧ g l = h)) → C h M = 1 := by
    intro h h1 h2 ha
    have e := below_top hcd hu (fun l i j => (hf l i j).2.1) ha
    have := ha j0 j1 j2
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [C, e]
    split_ifs <;> first | omega | simp [h11]
  have na : ∀ k, c ≤ k → k ≤ d → ¬ (f k = F a ∧ g k = H a) := fun k h1 h2 h3 =>
    hcon a k le_rfl hab h1 h2 h3.1.symm h3.2.symm
  have nb : ∀ k, c ≤ k → k ≤ d → ¬ (f k = F b ∧ g k = H b) := fun k h1 h2 h3 =>
    hcon b k hab le_rfl h1 h2 h3.1.symm h3.2.symm
  have ba := hF a le_rfl hab
  have bb := hF b hab le_rfl
  have hc := const b hab le_rfl
  rcases hFe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, bot, top _ bb.2.2.1 bb.2.2.2 (by rw [← h2]; exact nb)] at hc
    exact absurd hc (by decide)
  · rw [h1, h2, bot, top _ ba.2.2.1 ba.2.2.2 (by rw [← h1]; exact na)] at hc
    exact absurd hc (by decide)

end LatticeCycles
