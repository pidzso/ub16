/-
  "Leaves and branch points in the shadows of a cycle", LowerBound6.lean.
  From direction strings to coordinates; Theorem 1.1 for lattice cycles.
-/
import R.ub16.LowerBound5
import R.ub16.Basic

set_option autoImplicit false

namespace LatticeCycles
open SimpleGraph Shadows

/-! ## From direction strings to coordinates -/

/-- The vertex `v_i` of the walk. -/
def pos (p : P3) (ds : List Dir) (i : ℕ) : P3 := finish p (ds.take i)

theorem pos_zero (p : P3) (ds : List Dir) : pos p ds 0 = p := rfl

theorem pos_cons (p : P3) (d : Dir) (ds : List Dir) (i : ℕ) :
    pos p (d :: ds) (i + 1) = pos (d.move p) ds i := rfl

theorem vertices_eq (ds : List Dir) : ∀ p : P3,
    vertices p ds = (List.range ds.length).map (pos p ds) := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih =>
    intro p
    rw [vertices, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem steps_eq (ds : List Dir) : ∀ p : P3,
    steps p ds = (List.range ds.length).map (fun i => (pos p ds i, pos p ds (i + 1))) := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih =>
    intro p
    rw [steps, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- `q` is reached from `p` by a unit step along an axis. -/
def UnitStep (p q : P3) : Prop :=
  (q.1 = p.1 ∧ Unit2 p.2.1 p.2.2 q.2.1 q.2.2) ∨
    (q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1))

theorem move_unit (d : Dir) (p : P3) : UnitStep p (d.move p) := by
  obtain ⟨a, b, c⟩ := p
  cases d <;> simp [UnitStep, Unit2, Dir.move]

theorem pos_unit (ds : List Dir) : ∀ (p : P3) (i : ℕ), i < ds.length →
    UnitStep (pos p ds i) (pos p ds (i + 1)) := by
  induction ds with
  | nil => intro p i h; simp at h
  | cons d ds ih =>
    intro p i h
    cases i with
    | zero => exact move_unit d p
    | succ i => exact ih (d.move p) i (by simpa using h)

section cycle
variable {p0 : P3} {ds : List Dir} {n : ℕ}

/-- The periodic sequence of vertices of a lattice cycle. -/
def vtx (p0 : P3) (ds : List Dir) (n : ℕ) (i : ℕ) : P3 := pos p0 ds (i % n)

theorem vtx_succ (h : IsLatticeCycle p0 ds n) (hn : 0 < n) (i : ℕ) :
    vtx p0 ds n (i + 1) = pos p0 ds (i % n + 1) := by
  unfold vtx
  have h1 := Nat.mod_lt i hn
  rcases (Nat.succ_le_of_lt h1).eq_or_lt with h2 | h2
  · have h2' : i % n + 1 = n := h2
    have : (i + 1) % n = 0 := by
      rw [Nat.add_mod, ← Nat.add_mod_mod, Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod] at *
      rw [← Nat.mod_add_mod, h2', Nat.mod_self]
    rw [this, h2', pos_zero, pos, ← h.1, List.take_length]
    exact h.2.1.symm
  · have : (i + 1) % n = i % n + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h2]
    rw [this]

theorem vtx_unit (h : IsLatticeCycle p0 ds n) (hn : 0 < n) (i : ℕ) :
    UnitStep (vtx p0 ds n i) (vtx p0 ds n (i + 1)) := by
  rw [vtx_succ h hn]
  exact pos_unit ds p0 _ (by rw [h.1]; exact Nat.mod_lt i hn)

theorem vtx_inj (h : IsLatticeCycle p0 ds n) (hn : 0 < n) {i j : ℕ}
    (hij : vtx p0 ds n i = vtx p0 ds n j) : i % n = j % n := by
  have h2 := h.2.2
  rw [vertices_eq] at h2
  exact List.inj_on_of_nodup_map h2 (by simpa [h.1] using Nat.mod_lt i hn)
    (by simpa [h.1] using Nat.mod_lt j hn) hij

theorem vtx_mem (h : IsLatticeCycle p0 ds n) (hn : 0 < n) (i : ℕ) :
    vtx p0 ds n i ∈ vertices p0 ds := by
  rw [vertices_eq, List.mem_map]
  exact ⟨i % n, by simpa [h.1] using Nat.mod_lt i hn, rfl⟩

theorem cyc (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) :
    Cyc n (fun i => (vtx p0 ds n i).1) (fun i => (vtx p0 ds n i).2.1)
      (fun i => (vtx p0 ds n i).2.2) where
  three := by omega
  per i := by simp [vtx]
  inj i j h1 h2 h3 := vtx_inj h (by omega) (Prod.ext h1 (Prod.ext h2 h3))
  step i := vtx_unit h (by omega) i

/-- The shadow graph of a lattice cycle along `π`, as the image of the cycle. -/
def shadow (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) (π : P3 → P2)
    (hπ : ∀ p q, UnitStep p q → π p = π q ∨ Unit2 (π p).1 (π p).2 (π q).1 (π q).2) :
    Shadow (fun i => (π (vtx p0 ds n i)).1) (fun i => (π (vtx p0 ds n i)).2)
      (shadowGraph π p0 ds) where
  w i := ⟨π (vtx p0 ds n i), by
    simp only [shadowV, List.mem_toFinset]
    exact List.mem_map_of_mem (vtx_mem h (by omega) i)⟩
  lazy i := by
    by_cases he : π (vtx p0 ds n i) = π (vtx p0 ds n (i + 1))
    · exact Or.inl (Subtype.ext he.symm)
    · refine Or.inr ⟨he, ?_⟩
      simp only [shadowE, List.mem_toFinset, List.mem_filter, List.mem_map]
      refine ⟨⟨(vtx p0 ds n i, vtx p0 ds n (i + 1)), ?_, rfl⟩, by simpa using he⟩
      rw [steps_eq, List.mem_map]
      exact ⟨i % n, by simpa [h.1] using Nat.mod_lt i (by omega : 0 < n), by
        rw [vtx_succ h (by omega)]; rfl⟩
  surj := by
    rintro ⟨u, hu⟩
    simp only [shadowV, List.mem_toFinset, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    rw [vertices_eq, List.mem_map] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨i, Subtype.ext ?_⟩
    simp only [List.mem_range, h.1] at hi
    simp only [vtx, Nat.mod_eq_of_lt hi]
  f u := u.1.1
  g u := u.1.2
  fw _ := rfl
  gw _ := rfl
  inj u v h1 h2 := Subtype.ext (Prod.ext h1 h2)
  adj := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨hne, he⟩
    simp only [shadowE, List.mem_toFinset, List.mem_filter, List.mem_map] at he
    obtain ⟨⟨ab, hab, he⟩, -⟩ := he
    rw [steps_eq, List.mem_map] at hab
    obtain ⟨i, hi, rfl⟩ := hab
    have hs := hπ _ _ (pos_unit ds p0 i (by simpa using hi))
    simp only [Sym2.eq_iff] at he
    simp only at hne
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs.resolve_left hne
    · have := hs.resolve_left (Ne.symm hne)
      unfold Unit2 at *
      simp only
      omega

theorem unit₁ (p q : P3) (h : UnitStep p q) :
    π₁ p = π₁ q ∨ Unit2 (π₁ p).1 (π₁ p).2 (π₁ q).1 (π₁ q).2 := by
  simp only [π₁, Prod.mk.injEq]; unfold UnitStep Unit2 at *; omega
theorem unit₂ (p q : P3) (h : UnitStep p q) :
    π₂ p = π₂ q ∨ Unit2 (π₂ p).1 (π₂ p).2 (π₂ q).1 (π₂ q).2 := by
  simp only [π₂, Prod.mk.injEq]; unfold UnitStep Unit2 at *; omega
theorem unit₃ (p q : P3) (h : UnitStep p q) :
    π₃ p = π₃ q ∨ Unit2 (π₃ p).1 (π₃ p).2 (π₃ q).1 (π₃ q).2 := by
  simp only [π₃, Prod.mk.injEq]; unfold UnitStep Unit2 at *; omega

/-- Interchanging the first two coordinates. -/
theorem Cyc.swap₁₂ {x y z : ℕ → ℤ} (C : Cyc n x y z) : Cyc n y x z where
  three := C.three
  per i := by have := C.per i; tauto
  inj i j h1 h2 h3 := C.inj i j h2 h1 h3
  step i := by have := C.step i; unfold Unit2 at *; omega

theorem card_leaves (π : P3 → P2) (p0 : P3) (ds : List Dir) :
    (ShadowTrees.leaves (shadowGraph π p0 ds)).card = (sLeaves π p0 ds).card := by
  refine Finset.card_bij (fun w _ => w.1) ?_ (fun a _ b _ h => Subtype.ext h) ?_
  · intro w hw
    simp only [ShadowTrees.leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [shadow_degree] at hw
    exact Finset.mem_filter.2 ⟨w.2, hw⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    refine ⟨⟨q, h1⟩, ?_, rfl⟩
    simp only [ShadowTrees.leaves, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [shadow_degree]; exact h2

/-- A shadow without a cycle and with two leaves has no vertex of degree three or more. -/
theorem degree_le_two (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) (π : P3 → P2)
    (hπ : ∀ p q, UnitStep p q → π p = π q ∨ Unit2 (π p).1 (π p).2 (π q).1 (π q).2)
    (hA : (shadowGraph π p0 ds).IsAcyclic) (h2 : (sLeaves π p0 ds).card = 2)
    (v : {p // p ∈ shadowV π p0 ds}) : (shadowGraph π p0 ds).degree v ≤ 2 := by
  have hT : (shadowGraph π p0 ds).IsTree := ⟨(shadow h hn π hπ).connected, hA⟩
  rw [← card_leaves] at h2
  have hE : 0 < (shadowGraph π p0 ds).edgeFinset.card := by
    have h1 := hT.card_edgeFinset
    have := Finset.card_le_univ (ShadowTrees.leaves (shadowGraph π p0 ds))
    omega
  have := (ShadowTrees.branchPoints_eq_empty_iff _ hT hE).2 h2
  by_contra hv
  have hm : v ∈ ShadowTrees.branchPoints (shadowGraph π p0 ds) := by
    simp only [ShadowTrees.branchPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [this] at hm
  exact absurd hm (Finset.notMem_empty v)

/-- **Theorem 1.1 for lattice cycles.** If the three shadows of a lattice cycle have no cycle and
one of them is a path, then one of the other two has at least four leaves. -/
theorem theorem_1_1 (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n)
    (h₁ : (shadowGraph π₁ p0 ds).IsAcyclic) (h₂ : (shadowGraph π₂ p0 ds).IsAcyclic)
    (h₃ : (shadowGraph π₃ p0 ds).IsAcyclic) :
    ((sLeaves π₁ p0 ds).card = 2 → 4 ≤ (sLeaves π₂ p0 ds).card ∨ 4 ≤ (sLeaves π₃ p0 ds).card) ∧
    ((sLeaves π₂ p0 ds).card = 2 → 4 ≤ (sLeaves π₁ p0 ds).card ∨ 4 ≤ (sLeaves π₃ p0 ds).card) ∧
    ((sLeaves π₃ p0 ds).card = 2 → 4 ≤ (sLeaves π₁ p0 ds).card ∨ 4 ≤ (sLeaves π₂ p0 ds).card) := by
  have C := cyc h hn
  let S₁ := shadow h hn π₁ unit₁
  let S₂ := shadow h hn π₂ unit₂
  let S₃ := shadow h hn π₃ unit₃
  simp only [← card_leaves]
  refine ⟨fun h2 => ?_, fun h2 => ?_, fun h2 => ?_⟩ <;> rw [card_leaves] at h2
  · exact (four_leaves C S₁ S₃ S₂ h₁ h₃ h₂ (degree_le_two h hn π₁ unit₁ h₁ h2)).symm
  · exact (four_leaves C.swap₁₂ S₂ S₃.swap S₁ h₂ h₃ h₁ (degree_le_two h hn π₂ unit₂ h₂ h2)).symm
  · exact (four_leaves C.swap.swap₁₂ S₃ S₂.swap S₁.swap h₃ h₂ h₁
      (degree_le_two h hn π₃ unit₃ h₃ h2)).symm

end cycle
end LatticeCycles

#print axioms LatticeCycles.theorem_1_1
