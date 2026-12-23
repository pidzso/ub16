/-
  "Leaves and branch points in the shadows of a cycle", LowerBound4.lean.
  A finite tree without branch points is a path; strands of a path shadow.
-/
import R.ub16.LowerBound1
import R.ub16.LowerBound2

set_option autoImplicit false

namespace LatticeCycles
open SimpleGraph

variable {W : Type} {G : SimpleGraph W}

/-! ## A tree without branch points is a path -/

/-- `ρ 0, …, ρ K` lists the vertices of `G` along a path, `idx` is the position in the list. -/
structure Listing (G : SimpleGraph W) (K : ℕ) (ρ : ℕ → W) (idx : W → ℕ) : Prop where
  idx_le : ∀ u, idx u ≤ K
  ρ_idx : ∀ u, ρ (idx u) = u
  idx_ρ : ∀ l, l ≤ K → idx (ρ l) = l
  step : ∀ l, l < K → G.Adj (ρ l) (ρ (l + 1))
  adj : ∀ u v, G.Adj u v → idx v = idx u + 1 ∨ idx u = idx v + 1

theorem exists_listing [Fintype W] [DecidableEq W] [DecidableRel G.Adj] [Nontrivial W]
    (hG : G.IsTree) (hd : ∀ v, G.degree v ≤ 2) : ∃ K ρ idx, Listing G K ρ idx := by
  classical
  obtain ⟨A, hA⟩ := hG.exists_vert_degree_one_of_nontrivial
  let Q : ℕ → Prop := fun k => ∃ (B : W) (p : G.Walk A B), p.IsPath ∧ p.length = k
  have hQ0 : Q 0 := ⟨A, .nil, by simp, rfl⟩
  have hQ := Nat.findGreatest_spec (P := Q) (Nat.zero_le (Fintype.card W)) hQ0
  obtain ⟨B, p, hp, hlen⟩ := hQ
  have hmax : ∀ (C : W) (q : G.Walk A C), q.IsPath → q.length ≤ p.length := fun C q hq => by
    rw [hlen]
    exact Nat.le_findGreatest hq.length_lt.le ⟨C, q, hq, rfl⟩
  have hB : ∀ u, G.Adj B u → u ∈ p.support := fun u hu => by
    by_contra h
    have := hmax u (p.concat hu) (hp.concat h hu)
    rw [Walk.length_concat] at this
    omega
  have hpos : 0 < p.length := by
    obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj A).1 (by omega)
    have := hmax u (.cons hu .nil) (by simp [hu.ne])
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  -- neighbours of a vertex other than `B`
  have hn : ∀ l u, l < p.length → G.Adj (p.getVert l) u →
      u = p.getVert (l + 1) ∨ ∃ k, l = k + 1 ∧ u = p.getVert k := by
    intro l u hl hu
    cases l with
    | zero =>
      left
      have h1 := p.adj_getVert_succ hl
      rw [Walk.getVert_zero] at hu h1
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hA
      have e1 : u ∈ G.neighborFinset A := by simpa using hu
      have e2 : p.getVert (0 + 1) ∈ G.neighborFinset A := by simpa using h1
      rw [hc, Finset.mem_singleton] at e1 e2
      rw [e1, e2]
    | succ l =>
      rcases nbr_getVert p hp hl (hd _) hu with h | h
      · exact Or.inr ⟨l, rfl, h⟩
      · exact Or.inl h
  have hcl : ∀ u v, u ∈ p.support → G.Adj u v → v ∈ p.support := by
    intro u v hu huv
    obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.1 hu
    rcases hl.eq_or_lt with rfl | hl
    · rw [Walk.getVert_length] at huv; exact hB v huv
    · rcases hn l v hl huv with rfl | ⟨k, -, rfl⟩ <;> exact Walk.getVert_mem_support _ _
  have hall : ∀ u, u ∈ p.support := by
    intro u
    obtain ⟨q⟩ := hG.connected.preconnected A u
    have : ∀ {a b : W} (q : G.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h q ih => exact fun ha => ih (hcl _ _ ha h)
    exact this q p.start_mem_support
  choose idx h1 h2 using fun u => Walk.mem_support_iff_exists_getVert.1 (hall u)
  have hinj : ∀ l, l ≤ p.length → idx (p.getVert l) = l := fun l hl =>
    hp.getVert_injOn (h2 _) hl (h1 _)
  refine ⟨p.length, p.getVert, idx, h2, h1, hinj, fun l hl => p.adj_getVert_succ hl, ?_⟩
  have half : ∀ u v, G.Adj u v → idx u < p.length → idx v = idx u + 1 ∨ idx u = idx v + 1 := by
    intro u v huv hl
    rw [← h1 u] at huv
    rcases hn _ v hl huv with h | ⟨k, h, h'⟩
    · left; rw [h, hinj _ (by omega)]
    · right; rw [h', hinj _ (by omega), h]
  intro u v huv
  rcases (h2 u).eq_or_lt with h | h
  · have hv : idx v < p.length := lt_of_le_of_ne (h2 v) fun h' =>
      huv.ne (by rw [← h1 u, ← h1 v, h, h'])
    exact (half v u huv.symm hv).symm
  · exact half u v huv h

/-- A walk visits every vertex listed between its ends. -/
theorem Listing.between {K : ℕ} {ρ : ℕ → W} {idx : W → ℕ} (L : Listing G K ρ idx) {A B : W}
    (p : G.Walk A B) (l : ℕ) (hl : (idx A ≤ l ∧ l ≤ idx B) ∨ (idx B ≤ l ∧ l ≤ idx A)) :
    ρ l ∈ p.support := by
  induction p with
  | @nil u =>
    have : l = idx u := by omega
    rw [this, L.ρ_idx]; simp
  | @cons u v w h p ih =>
    by_cases he : l = idx u
    · rw [he, L.ρ_idx]; simp
    · have := L.adj _ _ h
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ (ih (by omega))

/-! ## Lemma 4 of Bose et al. on the lattice -/

/-- Positions `i`, `j` are the ends of a strand of the list `F`. -/
def Str (F : ℕ → ℤ) (m M : ℤ) (i j : ℕ) : Prop :=
  F i = m ∧ F j = M ∧ ∀ l, (i < l ∧ l < j) ∨ (j < l ∧ l < i) → F l ≠ m ∧ F l ≠ M

/-- Two different strands of a lattice path have no common vertex. -/
theorem Str.disjoint {F H : ℕ → ℤ} {K : ℕ} {m M : ℤ} (hmM : m < M)
    (hU : ∀ l, l < K → Unit2 (F l) (H l) (F (l + 1)) (H (l + 1)))
    (hinj : ∀ k l, k ≤ K → l ≤ K → F k = F l → H k = H l → k = l)
    (hF : ∀ l, l ≤ K → m ≤ F l ∧ F l ≤ M) {i j i' j' : ℕ} (hi : i ≤ K) (hj : j ≤ K) (hi' : i' ≤ K)
    (hj' : j' ≤ K) (s : Str F m M i j) (s' : Str F m M i' j') (hne : ¬ (i = i' ∧ j = j')) :
    max i j < min i' j' ∨ max i' j' < min i j := by
  obtain ⟨a1, a2, a3⟩ := s
  obtain ⟨b1, b2, b3⟩ := s'
  have turn : ∀ k, k + 2 ≤ K → F k ≠ F (k + 1) → F (k + 1 + 1) ≠ F (k + 1) →
      (F (k + 1) = m ∨ F (k + 1) = M) → False := by
    intro k hk h1 h2 h3
    have u1 := hU k (by omega)
    have u2 := hU (k + 1) (by omega)
    have c1 := hF k (by omega)
    have c2 := hF (k + 1 + 1) (by omega)
    unfold Unit2 at u1 u2
    have := hinj k (k + 1 + 1) (by omega) (by omega) (by omega) (by omega)
    omega
  have n1 := a3 i'
  have n2 := a3 j'
  have n3 := b3 i
  have n4 := b3 j
  have e1 : i ≠ j := by rintro rfl; omega
  have e2 : i' ≠ j' := by rintro rfl; omega
  have e3 : i ≠ j' := by rintro rfl; omega
  have e4 : j ≠ i' := by rintro rfl; omega
  -- inside a strand, next to an end, the height is different from that of the end
  have near : ∀ p q, Str F m M p q → ∀ k, (p < k ∧ k ≤ q ∨ q ≤ k ∧ k < p → F k ≠ m) ∧
      (q < k ∧ k ≤ p ∨ p ≤ k ∧ k < q → F k ≠ M) := by
    intro p q ⟨c1, c2, c3⟩ k
    constructor
    · intro h
      by_cases hk : k = q
      · rw [hk]; omega
      · exact (c3 k (by omega)).1
    · intro h
      by_cases hk : k = p
      · rw [hk]; omega
      · exact (c3 k (by omega)).2
  have na := near i j ⟨a1, a2, a3⟩
  have nb := near i' j' ⟨b1, b2, b3⟩
  have k1 : i ≠ i' := by
    rintro rfl
    have hop : (j < i ∧ i < j') ∨ (j' < i ∧ i < j) := by omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rcases hop with h | h
    · exact turn k (by omega) (by rw [a1]; exact (na k).1 (by omega))
        (by rw [a1]; exact (nb (k + 1 + 1)).1 (by omega)) (Or.inl a1)
    · exact turn k (by omega) (by rw [a1]; exact (nb k).1 (by omega))
        (by rw [a1]; exact (na (k + 1 + 1)).1 (by omega)) (Or.inl a1)
  have k2 : j ≠ j' := by
    rintro rfl
    have hop : (i < j ∧ j < i') ∨ (i' < j ∧ j < i) := by omega
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rcases hop with h | h
    · exact turn k (by omega) (by rw [a2]; exact (na k).2 (by omega))
        (by rw [a2]; exact (nb (k + 1 + 1)).2 (by omega)) (Or.inr a2)
    · exact turn k (by omega) (by rw [a2]; exact (nb k).2 (by omega))
        (by rw [a2]; exact (na (k + 1 + 1)).2 (by omega)) (Or.inr a2)
  omega

/-- **Lemma 4 of Bose et al. on the lattice**, for a path given as a list of vertices: it does not
have two strands in each of the two directions. -/
theorem no_two_two {F H : ℕ → ℤ} {K : ℕ} {m M m' M' : ℤ} (hmM : m < M) (hmM' : m' < M')
    (hU : ∀ l, l < K → Unit2 (F l) (H l) (F (l + 1)) (H (l + 1)))
    (hinj : ∀ k l, k ≤ K → l ≤ K → F k = F l → H k = H l → k = l)
    (hF : ∀ l, l ≤ K → m ≤ F l ∧ F l ≤ M ∧ m' ≤ H l ∧ H l ≤ M')
    {i j i' j' p q p' q' : ℕ} (hi : i ≤ K) (hj : j ≤ K) (hi' : i' ≤ K) (hj' : j' ≤ K)
    (hp : p ≤ K) (hq : q ≤ K) (hp' : p' ≤ K) (hq' : q' ≤ K)
    (s : Str F m M i j) (s' : Str F m M i' j') (hne : ¬ (i = i' ∧ j = j'))
    (r : Str H m' M' p q) (r' : Str H m' M' p' q') (hne' : ¬ (p = p' ∧ q = q')) : False := by
  have d1 := Str.disjoint hmM hU hinj (fun l h => ⟨(hF l h).1, (hF l h).2.1⟩) hi hj hi' hj' s s' hne
  have d2 := Str.disjoint (F := H) (H := F) hmM'
    (fun l h => by have := hU l h; unfold Unit2 at *; omega)
    (fun k l a b c e => hinj k l a b e c) (fun l h => (hF l h).2.2) hp hq hp' hq' r r' hne'
  have meet : ∀ a b c e, a ≤ K → b ≤ K → c ≤ K → e ≤ K → Str F m M a b → Str H m' M' c e →
      ∃ k, min a b ≤ k ∧ k ≤ max a b ∧ min c e ≤ k ∧ k ≤ max c e := by
    intro a b c e ha hb hc he ⟨s1, s2, _⟩ ⟨r1, r2, _⟩
    obtain ⟨k, l, k1, k2, l1, l2, e1, e2⟩ := cross (f := F) (g := H) (F := F) (H := H)
      (a := min a b) (b := max a b) (c := min c e) (d := max c e) (m := m) (M := M)
      (by omega) (by omega) hmM' (fun l _ h => hU l (by omega)) (fun l _ h => hU l (by omega))
      (fun l _ h => hF l (by omega)) (fun l _ h => hF l (by omega))
      (by rcases le_total c e with h | h <;> simp [h, r1, r2])
      (by rcases le_total a b with h | h <;> simp [h, s1, s2])
    have := hinj k l (by omega) (by omega) e1 e2
    exact ⟨k, k1, k2, by omega, by omega⟩
  obtain ⟨k1, _⟩ := meet i j p q hi hj hp hq s r
  obtain ⟨k2, _⟩ := meet i j p' q' hi hj hp' hq' s r'
  obtain ⟨k3, _⟩ := meet i' j' p q hi' hj' hp hq s' r
  obtain ⟨k4, _⟩ := meet i' j' p' q' hi' hj' hp' hq' s' r'
  omega

end LatticeCycles
