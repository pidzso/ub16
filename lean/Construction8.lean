/-
  "Leaves and branch points in the shadows of a cycle", Construction8.lean.
  Rotating the coordinates and repeating the modification: Lemma 5.1.
-/
import R.ub16.Construction7

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LatticeCycles
open Shadows

/-! ## Rotating the coordinates -/

/-- `(x, y, z) ↦ (y, z, x)`. -/
def rotP (p : P3) : P3 := (p.2.1, p.2.2, p.1)
def rotD : Dir → Dir
  | .X => .Z | .Y => .X | .Z => .Y | .x => .z | .y => .x | .z => .y
def rotA : Ax → Ax
  | .X => .Z | .Y => .X | .Z => .Y

theorem rotP_inj : Function.Injective rotP := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [rotP, Prod.mk.injEq] at h ⊢; tauto
theorem rotA_inj : Function.Injective rotA := by decide
theorem rotP_surj (p : P3) : ∃ q, rotP q = p := ⟨(p.2.2, p.1, p.2.1), rfl⟩
theorem rotA_surj (a : Ax) : ∃ b, rotA b = a := by revert a; decide

theorem move_rot (d : Dir) (p : P3) : (rotD d).move (rotP p) = rotP (d.move p) := by
  obtain ⟨a, b, c⟩ := p; cases d <;> rfl

theorem low_rot (e : P3 × Dir) : low (rotP e.1, rotD e.2) = (rotP (low e).1, rotA (low e).2) := by
  obtain ⟨⟨a, b, c⟩, d⟩ := e; cases d <;> rfl

/-- The rotated direction string. -/
def rot (ds : List Dir) : List Dir := ds.map rotD

theorem sl_rot (ds : List Dir) : ∀ p : P3,
    sl (rotP p) (rot ds) = (sl p ds).map fun e => (rotP e.1, rotD e.2) := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih =>
    intro p
    show (rotP p, rotD d) :: sl ((rotD d).move (rotP p)) (rot ds) = _
    rw [move_rot, ih]; rfl

theorem finish_rot (ds : List Dir) : ∀ p : P3, finish (rotP p) (rot ds) = rotP (finish p ds) := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih =>
    intro p
    show finish ((rotD d).move (rotP p)) (rot ds) = _
    rw [move_rot, ih]; rfl

section
variable {p0 : P3} {ds : List Dir} {n : ℕ}

theorem cycle_rot (h : IsLatticeCycle p0 ds n) : IsLatticeCycle (rotP p0) (rot ds) n := by
  refine ⟨by simp [rot, h.1], by rw [finish_rot, h.2.1], ?_⟩
  have h2 := h.2.2
  rw [vertices_eq_sl] at h2 ⊢
  rw [sl_rot, List.map_map]
  have := h2.map rotP_inj
  rwa [List.map_map] at this

theorem St_rot (l : P3) (a : Ax) :
    St (rotP p0) (rot ds) (rotP l) (rotA a) ↔ St p0 ds l a := by
  have : lows (rotP p0) (rot ds) = (lows p0 ds).map fun f => (rotP f.1, rotA f.2) := by
    rw [lows, sl_rot, lows, List.map_map, List.map_map]
    exact List.map_congr_left fun e _ => low_rot e
  unfold St
  rw [this, List.mem_map]
  constructor
  · rintro ⟨⟨l', a'⟩, h, h'⟩
    simp only [Prod.mk.injEq] at h'
    rwa [← rotP_inj h'.1, ← rotA_inj h'.2]
  · exact fun h => ⟨_, h, rfl⟩

theorem cnt_swap {E E' : Finset E2} (h : ∀ a b, (((a, b), false) ∈ E' ↔ ((b, a), true) ∈ E) ∧
    (((a, b), true) ∈ E' ↔ ((b, a), false) ∈ E)) (k : ℕ) (hk : k ≠ 0) : cnt E' k = cnt E k := by
  have hd : ∀ a b, dg E' a b = dg E b a := by
    intro a b
    unfold dg
    simp only [(h _ _).1, (h _ _).2]
    omega
  refine Finset.card_bij (fun v _ => (v.2, v.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hv
    simp only [Finset.mem_filter, mem_vs, hd] at hv ⊢
    exact hv
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢; tauto
  · rintro ⟨a, b⟩ hv
    refine ⟨(b, a), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_vs, hd] at hv ⊢
    exact hv

theorem rot_E₁ (k : ℕ) (hk : k ≠ 0) : cnt (E₁ (rotP p0) (rot ds)) k = cnt (E₂ p0 ds) k := by
  refine cnt_swap (fun a b => ⟨?_, ?_⟩) k hk
  · rw [(mem_E₁ _ _).1, (mem_E₂ _ _).2]
    exact exists_congr fun x => St_rot (b, x, a) .Z
  · rw [(mem_E₁ _ _).2, (mem_E₂ _ _).1]
    exact exists_congr fun x => St_rot (b, x, a) .X

theorem rot_E₂ (k : ℕ) (hk : k ≠ 0) : cnt (E₂ (rotP p0) (rot ds)) k = cnt (E₃ p0 ds) k := by
  refine cnt_swap (fun a b => ⟨?_, ?_⟩) k hk
  · rw [(mem_E₂ _ _).1, (mem_E₃ _ _).2]
    exact exists_congr fun x => St_rot (b, a, x) .Y
  · rw [(mem_E₂ _ _).2, (mem_E₃ _ _).1]
    exact exists_congr fun x => St_rot (b, a, x) .X

theorem rot_E₃ : E₃ (rotP p0) (rot ds) = E₁ p0 ds := by
  ext ⟨⟨a, b⟩, i⟩
  cases i
  · rw [(mem_E₃ _ _).1, (mem_E₁ _ _).1]
    exact exists_congr fun x => St_rot (x, a, b) .Y
  · rw [(mem_E₃ _ _).2, (mem_E₁ _ _).2]
    exact exists_congr fun x => St_rot (x, a, b) .Z

theorem rot3 : rotP (rotP (rotP p0)) = p0 ∧ rot (rot (rot ds)) = ds := by
  refine ⟨rfl, ?_⟩
  have : rotD ∘ rotD ∘ rotD = id := by funext d; cases d <;> rfl
  simp only [rot, List.map_map, this, List.map_id]
end

/-! ## Later additions remain possible -/

/-- `m` units along the axis `a`. -/
def ev (m : ℤ) : Ax → P3
  | .X => (m, 0, 0) | .Y => (0, m, 0) | .Z => (0, 0, m)
/-- The coordinate along the axis `a`. -/
def co (r : P3) : Ax → ℤ
  | .X => r.1 | .Y => r.2.1 | .Z => r.2.2

/-- The first, fourth and last seventh of each old step are steps of the new cycle, and there are no
others in the fourth layer of a slab. -/
structure Per (S S' : P3 → Ax → Prop) : Prop where
  keep : ∀ l a, S l a → ∀ m : ℤ, m = 0 ∨ m = 3 ∨ m = 6 → S' (shift (seven l) (ev m a)) a
  back : ∀ r a i, S' r a → co r a = 7 * i + 3 → ∃ l, S l a ∧ r = shift (seven l) (ev 3 a)

theorem Per.rot {p p' : P3} {ds ds' : List Dir} (h : Per (St p ds) (St p' ds')) :
    Per (St (rotP p) (rot ds)) (St (rotP p') (LatticeCycles.rot ds')) := by
  have e : ∀ l a m, shift (seven (rotP l)) (ev m (rotA a)) = rotP (shift (seven l) (ev m a)) := by
    rintro ⟨x, y, z⟩ a m; cases a <;> rfl
  constructor
  · intro l a hl m hm
    obtain ⟨l, rfl⟩ := rotP_surj l
    obtain ⟨a, rfl⟩ := rotA_surj a
    rw [e, St_rot]
    exact h.keep l a ((St_rot _ _).1 hl) m hm
  · intro r a i hr hi
    obtain ⟨r, rfl⟩ := rotP_surj r
    obtain ⟨a, rfl⟩ := rotA_surj a
    obtain ⟨l, h1, h2⟩ := h.back r a i ((St_rot _ _).1 hr) (by
      obtain ⟨x, y, z⟩ := r; cases a <;> exact hi)
    exact ⟨rotP l, (St_rot _ _).2 h1, by rw [e, h2]⟩

theorem Slot.persist {S S' : P3 → Ax → Prop} (P : Per S S') {F : Bool} {j vA vB uA uC : ℤ}
    (T : Slot S F j vA vB uA uC) : Slot S' F (7 * j + 3) (7 * vA) (7 * vB) (7 * uA) (7 * uC) := by
  have k : ∀ x y z a m, S (x, y, z) a → m = 0 ∨ m = 3 ∨ m = 6 →
      S' (shift (seven (x, y, z)) (ev m a)) a := fun x y z a m h hm => P.keep _ a h m hm
  have b : ∀ x y z, S' (7 * x + 3, y, z) .X → ∃ v u, S (x, v, u) .X ∧ y = 7 * v ∧ z = 7 * u := by
    intro x y z h
    obtain ⟨⟨l1, l2, l3⟩, h1, h2⟩ := P.back _ .X x h rfl
    simp only [shift, seven, ev, Prod.mk.injEq] at h2
    obtain rfl : l1 = x := by omega
    exact ⟨l2, l3, h1, by omega, by omega⟩
  have hB := T.hB
  have hC := T.hC
  constructor
  · have := k _ _ _ _ 3 T.A (by simp); simpa [shift, seven, ev] using this
  · have := k _ _ _ _ 3 T.B (by simp); simpa [shift, seven, ev] using this
  · have := k _ _ _ _ 3 T.C (by simp); simpa [shift, seven, ev] using this
  · omega
  · omega
  · intro v hv
    obtain ⟨v', u', h1, h2, h3⟩ := b _ _ _ hv
    obtain rfl : u' = uA := by omega
    have := T.onlyU _ h1; omega
  · intro u hu
    obtain ⟨v', u', h1, h2, h3⟩ := b _ _ _ hu
    obtain rfl : v' = vA := by omega
    have := T.onlyV _ h1; omega
  · obtain ⟨t, ht⟩ := T.rA
    exact ⟨7 * t, by have := k _ _ _ _ 0 ht (by simp); simpa [shift, seven, ev] using this⟩
  · obtain ⟨t, ht⟩ := T.rB
    exact ⟨7 * t, by have := k _ _ _ _ 0 ht (by simp); simpa [shift, seven, ev] using this⟩
  · obtain ⟨t, ht⟩ := T.bC
    refine ⟨7 * t, ?_⟩
    have := k _ _ _ _ 6 ht (by simp)
    simp only [shift, seven, ev, add_zero] at this
    rwa [show 7 * (vA - 1) + 6 = 7 * vA - 1 by ring] at this
  · intro hF
    obtain ⟨t, ht⟩ := T.aC hF
    exact ⟨7 * t, by have := k _ _ _ _ 0 ht (by simp); simpa [shift, seven, ev] using this⟩

theorem Slot.weaken {S : P3 → Ax → Prop} {F D : Bool} {j vA vB uA uC : ℤ}
    (T : Slot S F j vA vB uA uC) (h : D = true → F = true) : Slot S D j vA vB uA uC :=
  ⟨T.A, T.B, T.C, T.hB, T.hC, T.onlyU, T.onlyV, T.rA, T.rB, T.bC, fun hD => T.aC (h hD)⟩

theorem per_new {p0 : P3} {ds : List Dir} {D : Bool} {j vA vB uA uC : ℤ}
    (T : Slot (St p0 ds) D j vA vB uA uC) :
    Per (St p0 ds) (St (seven p0) (new p0 ds D j vA vB uA uC)) := by
  constructor
  · rintro ⟨x, y, z⟩ a h m hm
    cases a
    · show St _ _ (7 * x + m, 7 * y + 0, 7 * z + 0) .X
      rw [new_X T]
      refine Or.inl ⟨by omega, by omega, ?_, by omega⟩
      rwa [show (7 * x + m) / 7 = x by omega, show (7 * y + 0) / 7 = y by omega,
        show (7 * z + 0) / 7 = z by omega]
    · show St _ _ (7 * x + 0, 7 * y + m, 7 * z + 0) .Y
      rw [new_Y T]
      refine Or.inl ⟨by omega, by omega, ?_⟩
      rwa [show (7 * x + 0) / 7 = x by omega, show (7 * y + m) / 7 = y by omega,
        show (7 * z + 0) / 7 = z by omega]
    · show St _ _ (7 * x + 0, 7 * y + 0, 7 * z + m) .Z
      rw [new_Z T]
      refine Or.inl ⟨by omega, by omega, ?_⟩
      rwa [show (7 * x + 0) / 7 = x by omega, show (7 * y + 0) / 7 = y by omega,
        show (7 * z + m) / 7 = z by omega]
  · rintro ⟨x, y, z⟩ a i h hi
    cases a <;> simp only [co] at hi
    · rw [new_X T] at h
      rcases h with h | h | h
      · exact ⟨_, h.2.2.1, by simp only [shift, seven, ev, Prod.mk.injEq]; omega⟩
      · omega
      · omega
    · rw [new_Y T] at h
      rcases h with h | h
      · exact ⟨_, h.2.2, by simp only [shift, seven, ev, Prod.mk.injEq]; omega⟩
      · omega
    · rw [new_Z T] at h
      rcases h with h | h
      · exact ⟨_, h.2.2, by simp only [shift, seven, ev, Prod.mk.injEq]; omega⟩
      · omega

/-! ## Prescribing the branch points -/

/-- `E` has `p` points of degree three, `q` of degree four and as many leaves as a tree with these
branch points. -/
def Tr (E : Finset E2) (c : ℕ × ℕ) : Prop :=
  cnt E 3 = c.1 ∧ cnt E 4 = c.2 ∧ cnt E 1 = 2 + c.1 + 2 * c.2

/-- The first shadow can be modified as in Table 1. -/
def Sl (F : Bool) (p0 : P3) (ds : List Dir) : Prop :=
  ∃ j vA vB uA uC, Slot (St p0 ds) F j vA vB uA uC

/-- A lattice cycle with the given numbers of branch points in which each shadow can be modified. -/
def Good (F : Bool) (c₁ c₂ c₃ : ℕ × ℕ) : Prop :=
  ∃ p0 ds n, IsLatticeCycle p0 ds n ∧ 4 ≤ n ∧ Tr (E₁ p0 ds) c₁ ∧ Tr (E₂ p0 ds) c₂ ∧
    Tr (E₃ p0 ds) c₃ ∧ Sl F p0 ds ∧ Sl F (rotP p0) (rot ds) ∧
    Sl F (rotP (rotP p0)) (rot (rot ds))

theorem Good.rot {F : Bool} {c₁ c₂ c₃ : ℕ × ℕ} (h : Good F c₁ c₂ c₃) : Good F c₂ c₃ c₁ := by
  obtain ⟨p0, ds, n, h1, h2, t1, t2, t3, s1, s2, s3⟩ := h
  refine ⟨rotP p0, LatticeCycles.rot ds, n, cycle_rot h1, h2, ?_, ?_, ?_, s2, s3, ?_⟩
  · unfold Tr; rw [rot_E₁ _ (by decide), rot_E₁ _ (by decide), rot_E₁ _ (by decide)]; exact t2
  · unfold Tr; rw [rot_E₂ _ (by decide), rot_E₂ _ (by decide), rot_E₂ _ (by decide)]; exact t3
  · rw [rot_E₃]; exact t1
  · rw [(rot3 (p0 := p0) (ds := ds)).1, (rot3 (p0 := p0) (ds := ds)).2]; exact s1

/-- **Lemma 5.1 on the lattice**, one step: one more branch point in the first shadow, of degree
three (`D = false`) or, if the edges allow it, of degree four (`D = true`). -/
theorem Good.add {F D : Bool} (hD : D = true → F = true) {p q : ℕ} {c₂ c₃ : ℕ × ℕ}
    (h : Good F (p, q) c₂ c₃) :
    Good F (p + (if D then 0 else 1), q + (if D then 1 else 0)) c₂ c₃ := by
  obtain ⟨p0, ds, n, h1, h2, t1, t2, t3, ⟨j, vA, vB, uA, uC, s1⟩, ⟨_, _, _, _, _, s2⟩,
    ⟨_, _, _, _, _, s3⟩⟩ := h
  have T := s1.weaken hD
  have P := per_new T
  obtain ⟨g1, g2⟩ := sub_cycle h1 h2 D (kinds j vA vB uA uC)
  refine ⟨seven p0, new p0 ds D j vA vB uA uC, _, g1, g2, ?_, ?_, ?_,
    ⟨_, _, _, _, _, s1.persist P⟩, ⟨_, _, _, _, _, s2.persist P.rot⟩,
    ⟨_, _, _, _, _, s3.persist P.rot.rot⟩⟩
  · obtain ⟨a1, a2, a3⟩ := new_E₁ T
    obtain ⟨b1, b2, b3⟩ := t1
    simp only at b1 b2 b3
    unfold Tr
    rw [a1, a2, a3, b1, b2, b3]
    cases D <;> simp <;> omega
  · unfold Tr
    rw [new_E₂ T _ (by decide) (by decide), new_E₂ T _ (by decide) (by decide),
      new_E₂ T _ (by decide) (by decide)]
    exact t2
  · unfold Tr
    rw [new_E₃ T _ (by decide) (by decide), new_E₃ T _ (by decide) (by decide),
      new_E₃ T _ (by decide) (by decide)]
    exact t3

/-- Any number of additions in the first shadow. -/
theorem Good.add_first {F : Bool} {p q : ℕ} {c₂ c₃ : ℕ × ℕ} (h : Good F (p, q) c₂ c₃) (a b : ℕ)
    (hb : b ≠ 0 → F = true) : Good F (p + a, q + b) c₂ c₃ := by
  have h1 : Good F (p + a, q) c₂ c₃ := by
    induction a with
    | zero => exact h
    | succ a ih => have := ih.add (D := false) (by simp); simpa [add_assoc] using this
  induction b with
  | zero => exact h1
  | succ b ih =>
    have hF := hb (by simp)
    have := (ih fun _ => hF).add (D := true) (fun _ => hF)
    simpa [add_assoc] using this

/-- **Lemma 5.1 on the lattice**: any numbers of additions in the three shadows. -/
theorem lemma_5_1 {F : Bool} {c₁ c₂ c₃ : ℕ × ℕ} (h : Good F c₁ c₂ c₃) (a₁ a₂ a₃ : ℕ × ℕ)
    (hF : F = false → a₁.2 = 0 ∧ a₂.2 = 0 ∧ a₃.2 = 0) :
    Good F (c₁ + a₁) (c₂ + a₂) (c₃ + a₃) := by
  have f : ∀ b : ℕ, (F = false → b = 0) → b ≠ 0 → F = true := fun b h1 h2 => by
    cases F
    · exact absurd (h1 rfl) h2
    · rfl
  have h1 := (h.add_first a₁.1 a₁.2 (f _ fun e => (hF e).1)).rot
  have h2 := (h1.add_first a₂.1 a₂.2 (f _ fun e => (hF e).2.1)).rot
  exact (h2.add_first a₃.1 a₃.2 (f _ fun e => (hF e).2.2)).rot

end LatticeCycles
