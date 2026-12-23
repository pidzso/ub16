/-
  "Leaves and branch points in the shadows of a cycle", Construction9.lean.
  The unit edges and the shadow graph: numbers of vertices of each degree, when the shadow is a
  tree, its number of leaves, and the degrees of its branch points.
-/
import R.ub16.LowerBound7
import R.ub16.Construction8

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LatticeCycles
open Shadows

/-! ## The unit edges and the shadow graph -/

/-- An edge as an unordered pair of points. -/
def ed (e : E2) : Sym2 P2 := s(e.1, up e)

theorem ed_inj : Function.Injective ed := by
  rintro ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩ h
  cases i <;> cases j <;>
    simp only [ed, up, Sym2.eq_iff, Prod.mk.injEq, and_true] at h ⊢ <;> omega

theorem mem_ed {E : Finset E2} {a b c d : ℤ} : s(((a, b) : P2), (c, d)) ∈ E.image ed ↔
    (((a, b), false) ∈ E ∧ c = a + 1 ∧ d = b) ∨ (((a - 1, b), false) ∈ E ∧ c = a - 1 ∧ d = b) ∨
    (((a, b), true) ∈ E ∧ c = a ∧ d = b + 1) ∨ (((a, b - 1), true) ∈ E ∧ c = a ∧ d = b - 1) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, y⟩, i⟩, h, h'⟩
    cases i <;> simp only [ed, up, Sym2.eq_iff, Prod.mk.injEq] at h' <;>
      rcases h' with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · exact Or.inl ⟨h, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨by simpa using h, by simp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simpa using h, rfl, by simp⟩))
  · rintro (⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩)
    · exact ⟨_, h, rfl⟩
    · refine ⟨_, h, ?_⟩; simp only [ed, up, sub_add_cancel]; exact Sym2.eq_swap
    · exact ⟨_, h, rfl⟩
    · refine ⟨_, h, ?_⟩; simp only [ed, up, sub_add_cancel]; exact Sym2.eq_swap

theorem steps_sl (ds : List Dir) : ∀ p : P3,
    steps p ds = (sl p ds).map fun e => (e.1, e.2.move e.1) := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih => intro p; rw [steps, ih]; rfl

/-- `E` is the set of unit edges of the shadow under `π`. -/
def Fit (π : P3 → P2) (p0 : P3) (ds : List Dir) (E : Finset E2) : Prop :=
  shadowE π p0 ds = E.image ed

theorem fit_of {π : P3 → P2} {pr : P3 × Ax → Option E2} (p0 : P3) (ds : List Dir)
    (h1 : ∀ e : P3 × Dir, pr (low e) = none → π (e.2.move e.1) = π e.1)
    (h2 : ∀ (e : P3 × Dir) f, pr (low e) = some f → s(π e.1, π (e.2.move e.1)) = ed f) :
    Fit π p0 ds ((lows p0 ds).filterMap pr).toFinset := by
  have hnd : ∀ f : E2, ¬ (ed f).IsDiag := by
    rintro ⟨⟨a, b⟩, i⟩; cases i <;> simp [ed, up]
  ext z
  simp only [shadowE, steps_sl, lows, List.mem_toFinset, List.mem_filter, List.mem_map,
    Finset.mem_image, List.mem_filterMap, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, ⟨e, he, rfl⟩, rfl⟩, hd⟩
    cases hp : pr (low e) with
    | none => exact absurd (by simp [h1 e hp]) hd
    | some f => exact ⟨f, ⟨_, ⟨e, he, rfl⟩, hp⟩, (h2 e f hp).symm⟩
  · rintro ⟨f, ⟨_, ⟨e, he, rfl⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨e, he, rfl⟩, h2 e f hp⟩, hnd f⟩

theorem fit₁ (p0 : P3) (ds : List Dir) : Fit π₁ p0 ds (E₁ p0 ds) := by
  refine fit_of p0 ds ?_ ?_
  · rintro ⟨⟨a, b, c⟩, d⟩ h; cases d <;> simp_all [low, pr₁, π₁, Dir.move]
  · rintro ⟨⟨a, b, c⟩, d⟩ f h
    cases d <;> simp only [low, pr₁, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp [ed, up, π₁, Dir.move, Sym2.eq_iff, Prod.mk.injEq]
theorem fit₂ (p0 : P3) (ds : List Dir) : Fit π₂ p0 ds (E₂ p0 ds) := by
  refine fit_of p0 ds ?_ ?_
  · rintro ⟨⟨a, b, c⟩, d⟩ h; cases d <;> simp_all [low, pr₂, π₂, Dir.move]
  · rintro ⟨⟨a, b, c⟩, d⟩ f h
    cases d <;> simp only [low, pr₂, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp [ed, up, π₂, Dir.move, Sym2.eq_iff, Prod.mk.injEq]
theorem fit₃ (p0 : P3) (ds : List Dir) : Fit π₃ p0 ds (E₃ p0 ds) := by
  refine fit_of p0 ds ?_ ?_
  · rintro ⟨⟨a, b, c⟩, d⟩ h; cases d <;> simp_all [low, pr₃, π₃, Dir.move]
  · rintro ⟨⟨a, b, c⟩, d⟩ f h
    cases d <;> simp only [low, pr₃, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp [ed, up, π₃, Dir.move, Sym2.eq_iff, Prod.mk.injEq]

section
variable {π : P3 → P2} {p0 : P3} {ds : List Dir} {n : ℕ} {E : Finset E2}

theorem vtx_mem_of_step (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) :
    shadowE π p0 ds ⊆ (shadowV π p0 ds).sym2 := by
  intro z hz
  simp only [shadowE, List.mem_toFinset, List.mem_filter, List.mem_map] at hz
  obtain ⟨⟨⟨a, b⟩, hs, rfl⟩, -⟩ := hz
  rw [steps_eq, List.mem_map] at hs
  obtain ⟨i, hi, hab⟩ := hs
  have hi' : i < n := by rw [← h.1]; simpa using hi
  have hm : ∀ i, π (vtx p0 ds n i) ∈ shadowV π p0 ds := fun i => by
    simp only [shadowV, List.mem_toFinset, List.mem_map]
    exact ⟨_, vtx_mem h (by omega) i, rfl⟩
  have e1 : pos p0 ds i = vtx p0 ds n i := by unfold vtx; rw [Nat.mod_eq_of_lt hi']
  have e2 : pos p0 ds (i + 1) = vtx p0 ds n (i + 1) := by
    unfold vtx
    rcases Nat.lt_or_ge (i + 1) n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
    · obtain rfl : n = i + 1 := by omega
      rw [Nat.mod_self, pos_zero]
      unfold pos
      rw [← h.1, List.take_length]; exact h.2.1
  simp only [Prod.mk.injEq] at hab
  rw [Finset.mk_mem_sym2_iff, ← hab.1, ← hab.2, e1, e2]
  exact ⟨hm _, hm _⟩

theorem vs_eq (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) (F : Fit π p0 ds E) (hE : E.Nonempty) :
    vs E = shadowV π p0 ds := by
  have key : ∀ f ∈ E, f.1 ∈ shadowV π p0 ds ∧ up f ∈ shadowV π p0 ds := by
    intro f hf
    have : ed f ∈ shadowE π p0 ds := by rw [F]; exact Finset.mem_image_of_mem _ hf
    exact Finset.mk_mem_sym2_iff.1 (vtx_mem_of_step h hn this)
  have edge : ∀ p q, s(p, q) ∈ shadowE π p0 ds → p ∈ vs E := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hpq
    rw [F, mem_ed] at hpq
    rw [mem_vs]
    unfold dg
    rcases hpq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h, ite_true] <;> omega
  ext p
  constructor
  · intro hp
    simp only [vs, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · exact (key f hf).1
    · exact (key f hf).2
  · intro hp
    obtain ⟨f, hf⟩ := hE
    have hq : f.1 ∈ vs E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)
    rcases Relation.ReflTransGen.cases_head (shadow_connected π p0 ds p hp f.1 (key f hf).1) with
      h1 | ⟨r, h1, -⟩
    · rwa [h1]
    · exact edge _ _ h1

theorem sdeg_eq (F : Fit π p0 ds E) (hV : vs E = shadowV π p0 ds) (a b : ℤ) :
    sdeg π p0 ds (a, b) = dg E a b := by
  have hmem : ∀ c d, s(((a, b) : P2), (c, d)) ∈ shadowE π p0 ds → (c, d) ∈ shadowV π p0 ds := by
    intro c d h
    rw [Sym2.eq_swap, F, mem_ed] at h
    rw [← hV, mem_vs]
    unfold dg
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h, ite_true] <;> omega
  have e : (shadowV π p0 ds).filter (fun q => s(((a, b) : P2), q) ∈ shadowE π p0 ds) =
      ({(a + 1, b), (a - 1, b), (a, b + 1), (a, b - 1)} : Finset P2).filter
        (fun q => s(((a, b) : P2), q) ∈ shadowE π p0 ds) := by
    ext ⟨c, d⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, h⟩
      rw [F, mem_ed] at h
      omega
    · rintro ⟨-, h⟩; exact ⟨hmem _ _ h, h⟩
  change ((shadowV π p0 ds).filter (fun q => s(((a, b) : P2), q) ∈ shadowE π p0 ds)).card = _
  rw [e, Finset.card_filter, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  have F' : shadowE π p0 ds = E.image ed := F
  simp only [F', mem_ed]
  unfold dg
  have o1 : ¬ (a + 1 = a - 1) := by omega
  have o2 : ¬ (a - 1 = a + 1) := by omega
  have o3 : ¬ (a = a + 1) := by omega
  have o4 : ¬ (a = a - 1) := by omega
  have o5 : ¬ (b = b + 1) := by omega
  have o6 : ¬ (b = b - 1) := by omega
  have o7 : ¬ (b + 1 = b - 1) := by omega
  have o8 : ¬ (b - 1 = b + 1) := by omega
  have o9 : ¬ (a + 1 = a) := by omega
  have o10 : ¬ (a - 1 = a) := by omega
  simp only [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, and_true, and_false, false_and, or_false,
    false_or, true_and]
  omega

/-- Number of vertices of degree `k` in a shadow graph. -/
def num (π : P3 → P2) (p0 : P3) (ds : List Dir) (k : ℕ) : ℕ :=
  ((shadowV π p0 ds).filter fun v => sdeg π p0 ds v = k).card

theorem num_eq (F : Fit π p0 ds E) (hV : vs E = shadowV π p0 ds) (k : ℕ) :
    num π p0 ds k = cnt E k := by
  unfold num cnt
  rw [hV]
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  rw [← sdeg_eq F hV]

/-- The shadow graph is a tree with exactly `c.1` branch points of degree three and `c.2` of degree
four; there are no branch points of higher degree. -/
def TreeWith (π : P3 → P2) (p0 : P3) (ds : List Dir) (c : ℕ × ℕ) : Prop :=
  (shadowGraph π p0 ds).IsTree ∧ num π p0 ds 3 = c.1 ∧ num π p0 ds 4 = c.2

theorem treeWith_of_tr (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) (F : Fit π p0 ds E) {c : ℕ × ℕ}
    (t : Tr E c) : TreeWith π p0 ds c := by
  obtain ⟨t1, t2, t3⟩ := t
  have hE : E.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    simp [cnt, vs] at t3
    omega
  have hV := vs_eq h hn F hE
  refine ⟨?_, by rw [num_eq F hV]; exact t1, by rw [num_eq F hV]; exact t2⟩
  refine shadow_isTree π p0 ds (vtx_mem_of_step h hn) ?_
  have e := euler E
  rw [F, Finset.card_image_of_injective _ ed_inj, ← hV]
  omega

theorem nonempty_of_leaf (F : Fit π p0 ds E) (hl : 0 < (sLeaves π p0 ds).card) : E.Nonempty := by
  obtain ⟨p, hp⟩ := Finset.card_pos.1 hl
  have hd := (Finset.mem_filter.1 hp).2
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (by unfold deg at hd; rw [hd]; exact one_pos)
  have := (Finset.mem_filter.1 hq).2
  rw [F] at this
  obtain ⟨f, hf, -⟩ := Finset.mem_image.1 this
  exact ⟨f, hf⟩

/-- In a shadow of a lattice cycle with at least one leaf every branch point has degree three or
four: the number of branch points is the number of vertices of degree three plus that of degree
four. -/
theorem card_sBranch (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) (F : Fit π p0 ds E)
    (hl : 0 < (sLeaves π p0 ds).card) :
    (sBranch π p0 ds).card = num π p0 ds 3 + num π p0 ds 4 := by
  have hV := vs_eq h hn F (nonempty_of_leaf F hl)
  unfold num
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨a, b⟩
    have h4 := dg_le E a b
    simp only [sBranch, branchPts, Finset.mem_union, Finset.mem_filter]
    have e : deg (shadowV π p0 ds) (shadowE π p0 ds) (a, b) = dg E a b := sdeg_eq F hV a b
    simp only [sdeg, e]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (by omega : dg E a b = 3 ∨ dg E a b = 4) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  · refine Finset.disjoint_filter.2 fun v _ h1 h2 => ?_
    omega

/-- In a tree shadow with at least one leaf the number of leaves is `2 + p + 2 q`. -/
theorem leaves_of_treeWith (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) (F : Fit π p0 ds E)
    (hl : 0 < (sLeaves π p0 ds).card) {c : ℕ × ℕ} (t : TreeWith π p0 ds c) :
    (sLeaves π p0 ds).card = 2 + c.1 + 2 * c.2 := by
  obtain ⟨t0, t1, t2⟩ := t
  have hE := nonempty_of_leaf F hl
  have hV := vs_eq h hn F hE
  have e := euler E
  have hc : (shadowE π p0 ds).card + 1 = (shadowV π p0 ds).card := by
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 t0).2
    rw [graphOf_card_edges (vtx_mem_of_step h hn) (shadowE_not_isDiag π p0 ds)] at h1
    simpa using h1
  rw [F, Finset.card_image_of_injective _ ed_inj, ← hV] at hc
  have hl' : (sLeaves π p0 ds).card = cnt E 1 := num_eq F hV 1
  rw [num_eq F hV] at t1 t2
  omega
end
end LatticeCycles
