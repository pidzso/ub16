/-
  "Leaves and branch points in the shadows of a cycle": the linear algebra in the proof of
  Corollary 3.2 (projections along three linearly independent directions).

  Points of R^3 are functions `Fin 3 → ℝ`; coordinate `i` is `u i`. The coordinate projections
  `π_yz`, `π_xz`, `π_xy` of the paper, here `π_i` for `i = 0, 1, 2`, are modelled by
  `coordProj i u`, which sets coordinate `i` to zero; its image
  is the coordinate plane `{x | x i = 0}`. A plane `H` not parallel to `v` is given as a level set
  `{h | φ h = c}` of a linear functional `φ` with `φ v ≠ 0` (every plane of R^3 is such a level
  set of a nonzero functional, and it is parallel to `v` exactly when `φ v = 0`). The projection
  along `v` onto `H` is `projAlong φ c v`.

  Only this linear algebra is formalized; the topological part of Corollary 3.2 (homeomorphisms
  preserve arcs, cycles, dendrites and leaves, and Theorem 1.1 for arbitrary cycles) is not.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace ShadowDirections

/-- Points of `ℝ³`. -/
abbrev R3 := Fin 3 → ℝ

/-- The `i`-th unit vector `e_i`. -/
def e (i : Fin 3) : R3 := Pi.single i 1

/-- The coordinate projection `π_i`: forget coordinate `i` (set it to `0`). -/
def coordProj (i : Fin 3) (u : R3) : R3 := Function.update u i 0

/-- The projection along `v` onto the plane `{h | φ h = c}`: the point where the line
`u + ℝ v` meets the plane (when `φ v ≠ 0`). -/
noncomputable def projAlong (φ : R3 →ₗ[ℝ] ℝ) (c : ℝ) (v u : R3) : R3 :=
  u - ((φ u - c) / φ v) • v

/-- For linearly independent `v₁, v₂, v₃` there is a linear automorphism `A` of `ℝ³` with
`A vᵢ = eᵢ`. -/
theorem exists_aut (v : Fin 3 → R3) (hv : LinearIndependent ℝ v) :
    ∃ A : R3 ≃ₗ[ℝ] R3, ∀ i, A (v i) = e i := by
  let b : Module.Basis (Fin 3) ℝ R3 := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  refine ⟨b.equivFun, fun i => ?_⟩
  have hb : b i = v i := by simp [b]
  rw [← hb]
  funext j
  rw [Module.Basis.equivFun_self]
  by_cases h : j = i
  · subst h; simp [e]
  · simp [e, h, Ne.symm h]

/-- `projAlong φ c v u` lies in the plane `{h | φ h = c}`. -/
theorem projAlong_mem {φ : R3 →ₗ[ℝ] ℝ} {c : ℝ} {v : R3} (hv : φ v ≠ 0) (u : R3) :
    φ (projAlong φ c v u) = c := by
  simp only [projAlong, map_sub, map_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ hv]
  ring

/-- `projAlong φ c v u` lies on the line `u + ℝ v`. -/
theorem projAlong_on_line (φ : R3 →ₗ[ℝ] ℝ) (c : ℝ) (v u : R3) :
    ∃ t : ℝ, projAlong φ c v u = u + t • v :=
  ⟨-((φ u - c) / φ v), by rw [projAlong, neg_smul, sub_eq_add_neg]⟩

/-- It is the only point of the plane on that line. -/
theorem projAlong_unique {φ : R3 →ₗ[ℝ] ℝ} {c : ℝ} {v : R3} (hv : φ v ≠ 0) (u : R3) (t : ℝ)
    (hh : φ (u + t • v) = c) : projAlong φ c v u = u + t • v := by
  simp only [map_add, map_smul, smul_eq_mul] at hh
  have h1 : t * φ v = -(φ u - c) := by linarith
  have ht : t = -((φ u - c) / φ v) := by
    rw [← neg_div, eq_div_iff hv]; exact h1
  rw [ht, projAlong, neg_smul, sub_eq_add_neg]

/-- Two points have the same image under `π_i` iff they differ by a multiple of `e_i`. -/
theorem coordProj_eq_iff (i : Fin 3) (x y : R3) :
    coordProj i x = coordProj i y ↔ ∃ t : ℝ, x - y = t • e i := by
  constructor
  · intro h
    refine ⟨x i - y i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [e]
    · have := congrFun h j
      simp only [coordProj, Function.update_of_ne hj] at this
      simp [e, hj, this]
  · rintro ⟨t, ht⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [coordProj]
    · have := congrFun ht j
      simp only [e, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, hj, ite_false, smul_eq_mul,
        mul_zero, sub_eq_zero] at this
      simp only [coordProj, Function.update_of_ne hj, this]

/-- If `A v = e_i`, then `π_i (A u) = π_i (A w)` iff `u - w ∈ ℝ v`. -/
theorem coordProj_aut_eq_iff (A : R3 ≃ₗ[ℝ] R3) (v : R3) (i : Fin 3) (hA : A v = e i)
    (u w : R3) : coordProj i (A u) = coordProj i (A w) ↔ ∃ t : ℝ, u - w = t • v := by
  rw [coordProj_eq_iff]
  refine exists_congr fun t => ?_
  rw [← map_sub, ← hA, ← map_smul]
  exact A.injective.eq_iff

/-- **Corollary 3.2, linear-algebra part** (the proof in the paper). Let `v₁, v₂, v₃` be
linearly independent and, for each `i`, let `Hᵢ = {h | φᵢ h = cᵢ}` be a plane not parallel to
`vᵢ` (`φᵢ vᵢ ≠ 0`) and `pᵢ = projAlong φᵢ cᵢ vᵢ` the projection along `vᵢ` onto `Hᵢ`. Then there
is a linear automorphism `A` with `A vᵢ = eᵢ`, and for each `i`, with `Mᵢ = π_i ∘ A` restricted
to `Hᵢ`:
* `pᵢ` maps into `Hᵢ`;
* `pᵢ u = pᵢ w` iff `u - w ∈ ℝ vᵢ` iff `π_i (A u) = π_i (A w)`;
* `Mᵢ` is injective on `Hᵢ` and maps `Hᵢ` onto the coordinate plane `{x | x i = 0}`
  (an affine isomorphism of planes);
* `π_i ∘ A = Mᵢ ∘ pᵢ`, hence `π_i (A S) = Mᵢ (pᵢ S)` for every set `S` (for instance a cycle). -/
theorem corollary_3_2_linear (v : Fin 3 → R3) (hv : LinearIndependent ℝ v)
    (φ : Fin 3 → (R3 →ₗ[ℝ] ℝ)) (c : Fin 3 → ℝ) (hφ : ∀ i, φ i (v i) ≠ 0) :
    ∃ A : R3 ≃ₗ[ℝ] R3, (∀ i, A (v i) = e i) ∧ ∀ i : Fin 3,
      (∀ u, φ i (projAlong (φ i) (c i) (v i) u) = c i) ∧
      (∀ u w, projAlong (φ i) (c i) (v i) u = projAlong (φ i) (c i) (v i) w ↔
          ∃ t : ℝ, u - w = t • v i) ∧
      (∀ u w, coordProj i (A u) = coordProj i (A w) ↔ ∃ t : ℝ, u - w = t • v i) ∧
      Set.InjOn (fun h => coordProj i (A h)) {h | φ i h = c i} ∧
      (fun h => coordProj i (A h)) '' {h | φ i h = c i} = {x | x i = 0} ∧
      (∀ u, coordProj i (A u) = coordProj i (A (projAlong (φ i) (c i) (v i) u))) ∧
      ∀ S : Set R3, (fun u => coordProj i (A u)) '' S =
        (fun h => coordProj i (A h)) '' (projAlong (φ i) (c i) (v i) '' S) := by
  obtain ⟨A, hA⟩ := exists_aut v hv
  refine ⟨A, hA, fun i => ?_⟩
  have hcomp : ∀ u, coordProj i (A u) = coordProj i (A (projAlong (φ i) (c i) (v i) u)) := by
    intro u
    rw [coordProj_aut_eq_iff A (v i) i (hA i)]
    exact ⟨(φ i u - c i) / φ i (v i), by rw [projAlong, sub_sub_cancel]⟩
  refine ⟨projAlong_mem (hφ i), ?_, coordProj_aut_eq_iff A (v i) i (hA i), ?_, ?_, hcomp, ?_⟩
  · intro u w
    constructor
    · intro h
      refine ⟨(φ i u - c i) / φ i (v i) - (φ i w - c i) / φ i (v i), ?_⟩
      rw [sub_smul]
      exact sub_eq_sub_iff_sub_eq_sub.mp h
    · rintro ⟨t, ht⟩
      have hu : u = w + t • v i := by rw [← ht]; abel
      have key : projAlong (φ i) (c i) (v i) w =
          u + (-t - (φ i w - c i) / φ i (v i)) • v i := by
        rw [hu, projAlong]; module
      rw [key]
      exact projAlong_unique (hφ i) u _ (by rw [← key]; exact projAlong_mem (hφ i) w)
  · intro h hh h' hh' heq
    obtain ⟨t, ht⟩ := (coordProj_aut_eq_iff A (v i) i (hA i) h h').mp heq
    have h0 : t * φ i (v i) = 0 := by
      have := congrArg (φ i) ht
      simp only [map_sub, map_smul, smul_eq_mul] at this
      have hh1 : φ i h = c i := hh
      have hh2 : φ i h' = c i := hh'
      rw [hh1, hh2, sub_self] at this
      exact this.symm
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact h1
      · exact absurd h1 (hφ i)
    rw [ht0, zero_smul, sub_eq_zero] at ht
    exact ht
  · ext x
    constructor
    · rintro ⟨h, -, rfl⟩
      simp [coordProj]
    · intro hx
      refine ⟨projAlong (φ i) (c i) (v i) (A.symm x), projAlong_mem (hφ i) _, ?_⟩
      simp only
      rw [← hcomp, LinearEquiv.apply_symm_apply, coordProj]
      exact Function.update_eq_self_iff.mpr hx.symm
  · intro S
    rw [Set.image_image]
    exact Set.image_congr fun u _ => hcomp u

end ShadowDirections

#print axioms ShadowDirections.exists_aut
#print axioms ShadowDirections.projAlong_mem
#print axioms ShadowDirections.projAlong_on_line
#print axioms ShadowDirections.projAlong_unique
#print axioms ShadowDirections.coordProj_eq_iff
#print axioms ShadowDirections.coordProj_aut_eq_iff
#print axioms ShadowDirections.corollary_3_2_linear
