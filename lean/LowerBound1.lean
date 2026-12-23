/-
  "Leaves and branch points in the shadows of a cycle", LowerBound1.lean.
  Lazy walks in graphs and trees: first and last visits, and vertices that a walk cannot avoid.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace LatticeCycles
open SimpleGraph

variable {W : Type} {G : SimpleGraph W}

/-! ## Walks that may pause -/

/-- Each step of `w` stays in place or moves along an edge. -/
def Lazy (G : SimpleGraph W) (w : ℕ → W) : Prop :=
  ∀ i, w (i + 1) = w i ∨ G.Adj (w i) (w (i + 1))

theorem Lazy.exists_walk {w : ℕ → W} (hw : Lazy G w) {i j : ℕ} (hij : i ≤ j) :
    ∃ p : G.Walk (w i) (w j), ∀ z ∈ p.support, ∃ k, i ≤ k ∧ k ≤ j ∧ w k = z := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨.nil, fun z hz => ⟨i, le_rfl, le_rfl, by simpa [eq_comm] using hz⟩⟩
  | succ j hij ih =>
    obtain ⟨p, hp⟩ := ih
    have key : ∀ z ∈ p.support, ∃ k, i ≤ k ∧ k ≤ j + 1 ∧ w k = z := fun z hz => by
      obtain ⟨k, a, b, c⟩ := hp z hz
      exact ⟨k, a, by omega, c⟩
    rcases hw j with h | h
    · rw [h]; exact ⟨p, key⟩
    · refine ⟨p.concat h, fun z hz => ?_⟩
      rw [Walk.support_concat] at hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | hz
      · exact key z hz
      · exact ⟨j + 1, by omega, le_rfl, hz.symm⟩

theorem Lazy.exists_path {w : ℕ → W} (hw : Lazy G w) {i j : ℕ} (hij : i ≤ j) :
    ∃ p : G.Walk (w i) (w j), p.IsPath ∧ ∀ z ∈ p.support, ∃ k, i ≤ k ∧ k ≤ j ∧ w k = z := by
  classical
  obtain ⟨p, hp⟩ := hw.exists_walk hij
  exact ⟨p.bypass, p.bypass_isPath, fun z hz => hp z (p.support_bypass_subset_support hz)⟩

/-- From a time with `p` to a later time with `q` there is a passage from a `p`-time to a `q`-time
with neither in between. -/
theorem exists_pass (p q : ℕ → Prop) (hpq : ∀ i, p i → ¬ q i) :
    ∀ d s t : ℕ, t - s = d → s ≤ t → p s → q t →
      ∃ i j, s ≤ i ∧ i < j ∧ j ≤ t ∧ p i ∧ q j ∧ ∀ k, i < k → k < j → ¬ p k ∧ ¬ q k := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s t hd hst hs ht
    have hne : s ≠ t := by rintro rfl; exact hpq s hs ht
    by_cases h : ∃ k, s < k ∧ k < t ∧ (p k ∨ q k)
    · obtain ⟨k, h1, h2, h3⟩ := h
      rcases h3 with h3 | h3
      · obtain ⟨i, j, a, b, c, e⟩ := ih (t - k) (by omega) k t rfl h2.le h3 ht
        exact ⟨i, j, by omega, b, c, e⟩
      · obtain ⟨i, j, a, b, c, e⟩ := ih (k - s) (by omega) s k rfl h1.le hs h3
        exact ⟨i, j, a, b, by omega, e⟩
    · push Not at h
      exact ⟨s, t, le_rfl, by omega, le_rfl, hs, ht, fun k a b => h k a b⟩

/-! ## Strands -/

/-- `A` at height `m` and `B` at height `M` are joined by a path of `G` that meets these two
heights only at its ends. -/
def StrandPair (G : SimpleGraph W) (ht : W → ℤ) (m M : ℤ) (A B : W) : Prop :=
  ht A = m ∧ ht B = M ∧ ∃ p : G.Walk A B, p.IsPath ∧
    ∀ z ∈ p.support, (ht z = m → z = A) ∧ (ht z = M → z = B)

theorem strandPair_up {w : ℕ → W} (hw : Lazy G w) {ht : W → ℤ} {m M : ℤ} (hmM : m ≠ M)
    {i j : ℕ} (hij : i < j) (hi : ht (w i) = m) (hj : ht (w j) = M)
    (hb : ∀ k, i < k → k < j → ht (w k) ≠ m ∧ ht (w k) ≠ M) :
    StrandPair G ht m M (w i) (w j) := by
  obtain ⟨p, hp, hs⟩ := hw.exists_path hij.le
  refine ⟨hi, hj, p, hp, fun z hz => ?_⟩
  obtain ⟨k, h1, h2, rfl⟩ := hs z hz
  constructor
  · intro h
    rcases h1.eq_or_lt with rfl | h1
    · rfl
    rcases h2.eq_or_lt with rfl | h2
    · exact absurd (h.symm.trans hj) hmM
    exact absurd h (hb k h1 h2).1
  · intro h
    rcases h2.eq_or_lt with rfl | h2
    · rfl
    rcases h1.eq_or_lt with rfl | h1
    · exact absurd (hi.symm.trans h) hmM
    exact absurd h (hb k h1 h2).2

theorem StrandPair.symm {ht : W → ℤ} {m M : ℤ} {A B : W} (h : StrandPair G ht m M A B) :
    StrandPair G ht M m B A := by
  obtain ⟨h1, h2, p, hp, hs⟩ := h
  refine ⟨h2, h1, p.reverse, hp.reverse, fun z hz => ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hz
  exact ⟨(hs z hz).2, (hs z hz).1⟩

/-! ## Branch-free pieces of a tree -/

section degree
variable [Fintype W] [DecidableEq W] [DecidableRel G.Adj]

/-- The neighbours of an interior vertex of degree at most two are the two next to it on the
path. -/
theorem nbr_getVert {A B : W} (p : G.Walk A B) (hp : p.IsPath) {l : ℕ} (hl : l + 1 < p.length)
    {u : W} (hd : G.degree (p.getVert (l + 1)) ≤ 2) (hu : G.Adj (p.getVert (l + 1)) u) :
    u = p.getVert l ∨ u = p.getVert (l + 1 + 1) := by
  have a1 := p.adj_getVert_succ (i := l) (by omega)
  have a2 := p.adj_getVert_succ (i := l + 1) (by omega)
  have hne : p.getVert l ≠ p.getVert (l + 1 + 1) := fun h => by
    have := hp.getVert_injOn (by simp; omega) (by simp; omega) h
    omega
  have hsub : ({p.getVert l, p.getVert (l + 1 + 1)} : Finset W) ⊆
      G.neighborFinset (p.getVert (l + 1)) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simpa using a1.symm
    · simpa using a2
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hne, card_neighborFinset_eq_degree]; exact hd)
  have hu' : u ∈ G.neighborFinset (p.getVert (l + 1)) := by simpa using hu
  rw [← heq] at hu'
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hu'

/-- An interior vertex of degree at most two has all its neighbours on the path. -/
theorem nbr_mem {A B : W} (p : G.Walk A B) (hp : p.IsPath) {z u : W} (hz : z ∈ p.support)
    (hA : z ≠ A) (hB : z ≠ B) (hd : G.degree z ≤ 2) (hu : G.Adj z u) : u ∈ p.support := by
  obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.1 hz
  have h0 : l ≠ 0 := by rintro rfl; exact hA (by simp)
  have h1 : l ≠ p.length := by rintro rfl; exact hB (by simp)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rcases nbr_getVert p hp (by omega) hd hu with rfl | rfl <;> exact Walk.getVert_mem_support _ _

/-- A walk between the ends of a branch-free path that avoids the ends in between stays on the
path. -/
theorem stay (hG : G.IsAcyclic) {A B : W} (hAB : A ≠ B) (p : G.Walk A B) (hp : p.IsPath)
    (hd : ∀ z ∈ p.support, z ≠ A → z ≠ B → G.degree z ≤ 2)
    {w : ℕ → W} (hw : Lazy G w) {i j : ℕ} (hi : w i = A) (hj : w j = B)
    (hb : ∀ k, i < k → k < j → w k ≠ A ∧ w k ≠ B) :
    ∀ k, i + 1 ≤ k → k < j → w k ∈ p.support := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h1
    have hadj : G.Adj A (w (i + 1)) := by
      rcases hw i with h | h
      · exact absurd (h.trans hi) (hb _ (by omega) h1).1
      · rwa [hi] at h
    subst hj
    obtain ⟨q, hq, hs⟩ := hw.exists_path h1.le
    have hA : A ∉ q.support := fun h => by
      obtain ⟨k, a, b, c⟩ := hs A h
      rcases b.eq_or_lt with rfl | b
      · exact hAB c.symm
      · exact (hb k (by omega) b).1 c
    have hc : (Walk.cons hadj q).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hq, hA⟩
    have := congrArg Subtype.val ((hG.subsingleton_path _ _).elim (⟨p, hp⟩ : G.Path A _) ⟨_, hc⟩)
    simp only at this
    rw [this, Walk.support_cons]
    exact List.mem_cons_of_mem _ q.start_mem_support
  | succ k hk ih =>
    intro h1
    have hm := ih (by omega)
    rcases hw k with h | h
    · rwa [h]
    · have := hb k (by omega) (by omega)
      exact nbr_mem p hp hm this.1 this.2 (hd _ hm this.1 this.2) h

/-- Two paths that leave `x` by the same edge and stop at their first vertex in `E` stop at the
same vertex if no vertex before that is a branch point. -/
theorem ray (E : W → Prop) {x u e f : W} (h : G.Adj x u) (p : G.Walk u e) (q : G.Walk u f)
    (hp : (Walk.cons h p).IsPath) (hq : (Walk.cons h q).IsPath) (he : E e) (hf : E f)
    (hpE : ∀ z ∈ p.support, E z → z = e) (hqE : ∀ z ∈ q.support, E z → z = f)
    (hd : ∀ z ∈ p.support, ¬ E z → G.degree z ≤ 2) : e = f := by
  induction p generalizing x with
  | nil => exact hqE _ q.start_mem_support he
  | @cons u y e h1 p ih =>
    have hue : u ≠ e := by
      rintro rfl
      have := (Walk.cons_isPath_iff _ _).1 ((Walk.cons_isPath_iff _ _).1 hp).1
      exact this.2 p.end_mem_support
    have hEu : ¬ E u := fun hE => hue (hpE u (by simp) hE)
    cases q with
    | nil => exact absurd hf hEu
    | @cons _ y' _ h2 q =>
      have p1 := (Walk.cons_isPath_iff _ _).1 hp
      have q1 := (Walk.cons_isPath_iff _ _).1 hq
      have hy : x ≠ y := by
        rintro rfl; exact p1.2 (by simp)
      have hy' : x ≠ y' := by
        rintro rfl; exact q1.2 (by simp)
      have hyy : y = y' := by
        by_contra hne
        have hsub : ({x, y, y'} : Finset W) ⊆ G.neighborFinset u := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · simpa using h.symm
          · simpa using h1
          · simpa using h2
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, Finset.card_eq_three.2 ⟨x, y, y', hy, hy', hne, rfl⟩] at hc
        have := hd u (by simp) hEu
        omega
      subst hyy
      exact ih h1 q p1.1 q1.1 he
        (fun z hz => hpE z (by simp [hz])) (fun z hz => hqE z (by simp [hz]))
        (fun z hz => hd z (by simp [hz]))

omit [Fintype W] [DecidableRel G.Adj] in
/-- A path through an interior vertex `v` leaves `v` along two different edges. -/
theorem split {A B v : W} (p : G.Walk A B) (hp : p.IsPath) (hv : v ∈ p.support)
    (hA : v ≠ A) (hB : v ≠ B) :
    ∃ (a b : W) (ha : G.Adj v a) (hb : G.Adj v b) (r : G.Walk a A) (s : G.Walk b B),
      a ≠ b ∧ (Walk.cons ha r).IsPath ∧ (Walk.cons hb s).IsPath ∧
      (∀ z ∈ r.support, z ∈ p.support ∧ z ≠ v) ∧ (∀ z ∈ s.support, z ∈ p.support ∧ z ≠ v) ∧
      (∀ z ∈ r.support, z ∉ s.support) := by
  obtain ⟨p1, p2, rfl⟩ := Walk.mem_support_iff_exists_append.1 hv
  have h1 : p1.reverse.IsPath := (Walk.IsPath.of_append_left hp).reverse
  have h2 := Walk.IsPath.of_append_right hp
  have hmem : ∀ z ∈ p1.reverse.support, z ∈ (p1.append p2).support := fun z hz => by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact Walk.mem_support_append_iff _ _ |>.2 (Or.inl hz)
  have hmem2 : ∀ z ∈ p2.support, z ∈ (p1.append p2).support := fun z hz =>
    Walk.mem_support_append_iff _ _ |>.2 (Or.inr hz)
  have hdis : ∀ z ∈ p1.reverse.support, z ∈ p2.support → z = v := fun z hz hz2 => by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    by_contra hne
    have hnd := hp.support_nodup
    rw [Walk.support_append] at hnd
    have ht : z ∈ p2.support.tail := by
      cases p2 with
      | nil => exact absurd (by simpa using hz2) hne
      | cons h p2 => simpa [hne] using hz2
    exact (List.disjoint_of_nodup_append hnd) hz ht
  generalize p1.reverse = q1 at *
  cases q1 with
  | nil => exact absurd rfl hA
  | cons ha r =>
    cases p2 with
    | nil => exact absurd rfl hB
    | cons hb s =>
      have r1 := (Walk.cons_isPath_iff _ _).1 h1
      have s1 := (Walk.cons_isPath_iff _ _).1 h2
      refine ⟨_, _, ha, hb, r, s, ?_, h1, h2, ?_, ?_, ?_⟩
      · rintro rfl
        exact ha.ne (hdis _ (by simp) (by simp)).symm
      · exact fun z hz => ⟨hmem z (by simp [hz]), fun h => r1.2 (h ▸ hz)⟩
      · exact fun z hz => ⟨hmem2 z (by simp [hz]), fun h => s1.2 (h ▸ hz)⟩
      · intro z hz hz2
        have := hdis z (by simp [hz]) (by simp [hz2])
        exact r1.2 (this ▸ hz)

/-- Two strands through the only branch point, of degree three, share an end. -/
theorem strands_share_end {ht : W → ℤ} {m M : ℤ} (hmM : m ≠ M) {v : W}
    (h3 : G.degree v ≤ 3) (h1 : ∀ u, u ≠ v → G.degree u ≤ 2)
    {A B A' B' : W} (hA : ht A = m) (hB : ht B = M) (hA' : ht A' = m) (hB' : ht B' = M)
    (p : G.Walk A B) (hp : p.IsPath) (hs : ∀ z ∈ p.support, (ht z = m → z = A) ∧ (ht z = M → z = B))
    (q : G.Walk A' B') (hq : q.IsPath)
    (hs' : ∀ z ∈ q.support, (ht z = m → z = A') ∧ (ht z = M → z = B'))
    (hv : v ∈ p.support) (hvA : v ≠ A) (hvB : v ≠ B)
    (hv' : v ∈ q.support) (hvA' : v ≠ A') (hvB' : v ≠ B') : A = A' ∨ B = B' := by
  obtain ⟨a, b, ha, hb, r, s, hab, r1, s1, r2, s2, rs⟩ := split p hp hv hvA hvB
  obtain ⟨a', b', ha', hb', r', s', hab', r1', s1', r2', s2', rs'⟩ := split q hq hv' hvA' hvB'
  let E : W → Prop := fun z => ht z = m ∨ ht z = M
  have key : ∀ {c e f : W} (hc : G.Adj v c) (t : G.Walk c e) (t' : G.Walk c f),
      (Walk.cons hc t).IsPath → (Walk.cons hc t').IsPath → E e → E f →
      (∀ z ∈ t.support, E z → z = e) → (∀ z ∈ t'.support, E z → z = f) →
      (∀ z ∈ t.support, z ≠ v) → e = f := fun hc t t' i1 i2 i3 i4 i5 i6 i7 =>
    ray E hc t t' i1 i2 i3 i4 i5 i6 (fun z hz _ => h1 z (i7 z hz))
  have er : ∀ z ∈ r.support, E z → z = A := fun z hz hE => hE.elim (hs z (r2 z hz).1).1
    fun h => absurd s.end_mem_support ((hs z (r2 z hz).1).2 h ▸ rs z hz)
  have es : ∀ z ∈ s.support, E z → z = B := fun z hz hE => hE.elim
    (fun h => absurd hz ((hs z (s2 z hz).1).1 h ▸ rs A r.end_mem_support)) (hs z (s2 z hz).1).2
  have er' : ∀ z ∈ r'.support, E z → z = A' := fun z hz hE => hE.elim (hs' z (r2' z hz).1).1
    fun h => absurd s'.end_mem_support ((hs' z (r2' z hz).1).2 h ▸ rs' z hz)
  have es' : ∀ z ∈ s'.support, E z → z = B' := fun z hz hE => hE.elim
    (fun h => absurd hz ((hs' z (s2' z hz).1).1 h ▸ rs' A' r'.end_mem_support))
      (hs' z (s2' z hz).1).2
  have hc : a = a' ∨ a = b' ∨ b = a' ∨ b = b' := by
    by_contra hcon
    push Not at hcon
    have hsub : ({a, b, a', b'} : Finset W) ⊆ G.neighborFinset v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simpa
    have h4 := Finset.card_le_card hsub
    have : ({a, b, a', b'} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab']
      · simp [hcon.2.2.1, hcon.2.2.2]
      · simp [hab, hcon.1, hcon.2.1]
    rw [card_neighborFinset_eq_degree] at h4
    omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl (key ha r r' r1 r1' (Or.inl hA) (Or.inl hA') er er' fun z hz => (r2 z hz).2)
  · have := key ha r s' r1 s1' (Or.inl hA) (Or.inr hB') er es' fun z hz => (r2 z hz).2
    exact absurd (hA.symm.trans (this ▸ hB')) hmM
  · have := key hb s r' s1 r1' (Or.inr hB) (Or.inl hA') es er' fun z hz => (s2 z hz).2
    exact absurd (hA'.symm.trans (this ▸ hB)) hmM
  · exact Or.inr (key hb s s' s1 s1' (Or.inr hB) (Or.inr hB') es es' fun z hz => (s2 z hz).2)

end degree
end LatticeCycles
