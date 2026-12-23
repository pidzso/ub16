/-
  "Leaves and branch points in the shadows of a cycle", Construction5.lean.
  The modified walk is again a lattice cycle.
-/
import R.ub16.Construction4

set_option autoImplicit false

namespace LatticeCycles
open Shadows

theorem seven_move (p : P3) (d : Dir) :
    shift (seven p) (seven (d.move (0, 0, 0))) = seven (d.move p) := by
  obtain ⟨a, b, c⟩ := p
  cases d <;> simp only [Dir.move, shift, seven, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem seven_off (p : P3) (d : Dir) (i : P3) :
    shift (seven p) (shift (off d) i) = shift (seven (low (p, d)).1) i := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨x, y, z⟩ := i
  cases d <;> simp only [off, low, shift, seven, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem low_axis (e : P3 × Dir) : (low e).2 = axis e.2 := by
  obtain ⟨⟨a, b, c⟩, d⟩ := e; cases d <;> rfl

/-- Two letters give the same undirected step only if they are equal or run through it in opposite
directions. -/
theorem low_eq {e e' : P3 × Dir} (h : low e = low e') :
    e = e' ∨ (e.2.move e.1 = e'.1 ∧ e'.2.move e'.1 = e.1) := by
  obtain ⟨⟨a, b, c⟩, d⟩ := e
  obtain ⟨⟨a', b', c'⟩, d'⟩ := e'
  cases d <;> cases d' <;> simp only [low, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h <;>
    simp only [Dir.move, Prod.mk.injEq, reduceCtorEq, and_false, and_true, false_or, or_false] <;>
    omega

theorem sl_eq (ds : List Dir) : ∀ (p : P3), ∀ e ∈ sl p ds,
    ∃ i, i < ds.length ∧ e.1 = pos p ds i ∧ e.2.move e.1 = pos p ds (i + 1) := by
  induction ds with
  | nil => intro p e h; simp [sl] at h
  | cons d ds ih =>
    intro p e h
    rw [sl, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, rfl, rfl⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih _ e h
      exact ⟨i + 1, by simpa using h1, h2, h3⟩

section
variable {p0 : P3} {ds : List Dir} {n : ℕ}

theorem low_inj (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) {e e' : P3 × Dir} (he : e ∈ sl p0 ds)
    (he' : e' ∈ sl p0 ds) (hl : low e = low e') : e = e' := by
  rcases low_eq hl with h1 | ⟨h1, h2⟩
  · exact h1
  exfalso
  obtain ⟨i, i1, i2, i3⟩ := sl_eq ds p0 e he
  obtain ⟨j, j1, j2, j3⟩ := sl_eq ds p0 e' he'
  rw [h.1] at i1 j1
  have v : ∀ k, k < n → vtx p0 ds n k = pos p0 ds k ∧ vtx p0 ds n (k + 1) = pos p0 ds (k + 1) :=
    fun k hk => ⟨by rw [vtx, Nat.mod_eq_of_lt hk], by rw [vtx_succ h (by omega), Nat.mod_eq_of_lt hk]⟩
  have a1 := vtx_inj h (by omega) (i := i + 1) (j := j) (by
    rw [(v i i1).2, (v j j1).1, ← i3, ← j2, h1])
  have a2 := vtx_inj h (by omega) (i := j + 1) (j := i) (by
    rw [(v j j1).2, (v i i1).1, ← j3, ← i2, h2])
  rw [Nat.mod_eq_of_lt j1] at a1
  rw [Nat.mod_eq_of_lt i1] at a2
  have b1 : (i + 1) % n = i + 1 ∨ (i + 1 = n ∧ (i + 1) % n = 0) := by
    rcases (Nat.succ_le_of_lt i1).eq_or_lt with h | h
    · exact Or.inr ⟨h, by rw [show i + 1 = n from h, Nat.mod_self]⟩
    · exact Or.inl (Nat.mod_eq_of_lt h)
  have b2 : (j + 1) % n = j + 1 ∨ (j + 1 = n ∧ (j + 1) % n = 0) := by
    rcases (Nat.succ_le_of_lt j1).eq_or_lt with h | h
    · exact Or.inr ⟨h, by rw [show j + 1 = n from h, Nat.mod_self]⟩
    · exact Or.inl (Nat.mod_eq_of_lt h)
  omega

/-- The word for the step from `p` in direction `d`, the kind being chosen by its lower end. -/
def wrd (D : Bool) (K : P3 → Kind) (p : P3) (d : Dir) : List Dir := rep D (K (low (p, d)).1) d

theorem wrd_finish (D : Bool) (K : P3 → Kind) (p : P3) (d : Dir) :
    finish (seven p) (wrd D K p d) = seven (d.move p) := by
  have := finish_shift (seven p) (wrd D K p d) (0, 0, 0)
  rw [shift_zero] at this
  rw [this, wrd, rep_finish, seven_move]

theorem vertices_shift (c : P3) (w : List Dir) :
    vertices c w = (vertices (0, 0, 0) w).map (shift c) := by
  have := sl_shift c w (0, 0, 0)
  rw [shift_zero] at this
  rw [vertices_eq_sl, vertices_eq_sl, this, List.map_map, List.map_map]
  rfl

theorem shift_inj (c : P3) : Function.Injective (shift c) := by
  rintro ⟨a, b, e⟩ ⟨a', b', e'⟩ h
  simp only [shift, Prod.mk.injEq] at h ⊢
  omega

theorem mem_wrd (D : Bool) (K : P3 → Kind) (e : P3 × Dir) (r : P3)
    (hr : r ∈ vertices (seven e.1) (wrd D K e.1 e.2)) :
    r = seven e.1 ∨ ∃ o, Near (low e).2 o ∧ r = shift (seven (low e).1) o := by
  rw [vertices_shift, List.mem_map] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  rcases rep_vertices D _ e.2 o ho with rfl | ⟨i, hi, rfl⟩
  · exact Or.inl (shift_zero _)
  · exact Or.inr ⟨i, by rw [low_axis]; exact inn_near _ _ _ i hi, seven_off e.1 e.2 i⟩

/-- **The enlarged and modified walk is a lattice cycle.** -/
theorem sub_cycle (h : IsLatticeCycle p0 ds n) (hn : 4 ≤ n) (D : Bool) (K : P3 → Kind) :
    IsLatticeCycle (seven p0) (sub (wrd D K) p0 ds) (sub (wrd D K) p0 ds).length ∧
      4 ≤ (sub (wrd D K) p0 ds).length := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · rw [finish_sub (wrd_finish D K), h.2.1]
  · rw [vertices_eq_sl, sl_sub (wrd_finish D K), List.map_flatMap]
    simp only [← vertices_eq_sl]
    rw [List.nodup_flatMap]
    have hnd : ((sl p0 ds).map Prod.fst).Nodup := by rw [← vertices_eq_sl]; exact h.2.2
    refine ⟨fun e _ => ?_, ?_⟩
    · rw [vertices_shift]
      exact (rep_nodup _ _ _).map (shift_inj _)
    · refine (List.Nodup.of_map _ hnd).pairwise_of_forall_ne fun e he e' he' hne => ?_
      show List.Disjoint _ _
      intro r hr hr'
      rcases mem_wrd D K e r hr with h1 | ⟨o, h1, h2⟩ <;>
        rcases mem_wrd D K e' r hr' with h1' | ⟨o', h1', h2'⟩
      · have : e.1 = e'.1 := by
          have := h1.symm.trans h1'
          obtain ⟨⟨a, b, c⟩, d⟩ := e
          obtain ⟨⟨a', b', c'⟩, d'⟩ := e'
          simp only [seven, Prod.mk.injEq] at this ⊢
          omega
        exact hne (List.inj_on_of_nodup_map hnd he he' this)
      · exact near_ne h1' (h2'.symm.trans h1)
      · exact near_ne h1 (h2.symm.trans h1')
      · have := near_unique h1 h1' (h2.symm.trans h2')
        exact hne (low_inj h hn he he' (Prod.ext this.1 this.2))
  · have := length_sub (W := wrd D K) (fun p d => rep_ne _ _ _) ds p0
    have := h.1
    omega

/-- The undirected steps of the new walk. -/
theorem mem_lows_sub (D : Bool) (K : P3 → Kind) (r : P3) (a : Ax) :
    (r, a) ∈ lows (seven p0) (sub (wrd D K) p0 ds) ↔
      ∃ l b, (l, b) ∈ lows p0 ds ∧ ∃ i ∈ edg D (K l) b, r = shift (seven l) i.1 ∧ a = i.2 := by
  have key : ∀ e : P3 × Dir, ∀ f : P3 × Ax,
      f ∈ lows (seven e.1) (wrd D K e.1 e.2) ↔
        ∃ i ∈ edg D (K (low e).1) (low e).2, f = (shift (seven (low e).1) i.1, i.2) := by
    intro e f
    have h1 := sl_shift (seven e.1) (wrd D K e.1 e.2) (0, 0, 0)
    rw [shift_zero] at h1
    have h2 : lows (seven e.1) (wrd D K e.1 e.2) =
        (lows (0, 0, 0) (wrd D K e.1 e.2)).map fun g => (shift (seven e.1) g.1, g.2) := by
      rw [lows, h1, lows, List.map_map, List.map_map]
      exact List.map_congr_left fun g _ => low_shift _ _ _
    obtain ⟨r1, r2⟩ := rep_edges D (K (low e).1) e.2
    rw [h2, List.mem_map, low_axis]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨i, hi, rfl⟩ := r1 g hg
      exact ⟨i, hi, by simp only [seven_off]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, r2 i hi, by simp only [seven_off]⟩
  rw [lows, sl_sub (wrd_finish D K), List.map_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hf⟩
    obtain ⟨i, hi, hfi⟩ := (key e _).1 hf
    simp only [Prod.mk.injEq] at hfi
    exact ⟨_, _, List.mem_map_of_mem he, i, hi, hfi⟩
  · rintro ⟨l, b, hl, i, hi, rfl, rfl⟩
    obtain ⟨e, he, hel⟩ := List.mem_map.1 hl
    refine ⟨e, he, (key e _).2 ⟨i, ?_, ?_⟩⟩ <;> rw [hel]
    exact hi
end

end LatticeCycles
