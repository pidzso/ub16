/-
  "Leaves and branch points in the shadows of a cycle", LowerBound5.lean.
  The combinatorial core of Theorem 1.1: a path shadow forces four leaves in another shadow.
-/
import R.ub16.LowerBound3
import R.ub16.LowerBound4
import R.ub16.LeafFormula

set_option autoImplicit false

namespace LatticeCycles
open SimpleGraph

variable {n : ℕ} {x y z : ℕ → ℤ} {a b : ℕ → ℤ}

theorem Shadow.connected {W : Type} {G : SimpleGraph W} (S : Shadow a b G) : G.Connected := by
  have : Nonempty W := ⟨S.w 0⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨i, rfl⟩ := S.surj u
  obtain ⟨j, rfl⟩ := S.surj v
  rcases le_total i j with h | h
  · exact ⟨(S.lazy.exists_walk h).choose⟩
  · exact ⟨(S.lazy.exists_walk h).choose.reverse⟩

/-- If the second coordinate of a lattice cycle is constant, its shadow along that coordinate has a
cycle. -/
theorem Cyc.not_const (C : Cyc n x y z) {W : Type} {G : SimpleGraph W} (S : Shadow x z G)
    (hG : G.IsAcyclic) : ∃ i j, y i ≠ y j := by
  by_contra hcon
  push Not at hcon
  have hn := C.three
  have hinj : ∀ i j, S.w i = S.w j → i % n = j % n := fun i j h =>
    C.inj i j (by rw [← S.fw, ← S.fw, h]) (hcon i j) (by rw [← S.gw, ← S.gw, h])
  have hadj : ∀ i, G.Adj (S.w i) (S.w (i + 1)) := fun i => by
    rcases S.lazy i with h | h
    · have h1 := hinj _ _ h
      have h2 := (Nat.modEq_iff_dvd' (Nat.le_succ i)).1 h1.symm
      have := Nat.le_of_dvd (by omega) h2
      omega
    · exact h
  obtain ⟨q, hq, hs⟩ := S.lazy.exists_path (i := 1) (j := n - 1) (by omega)
  have h0 : S.w 0 ∉ q.support := fun h => by
    obtain ⟨k, h1, h2, h3⟩ := hs _ h
    have := hinj _ _ h3
    rw [Nat.mod_eq_of_lt (by omega : k < n), Nat.zero_mod] at this
    omega
  have hlast : G.Adj (S.w 0) (S.w (n - 1)) := by
    have := hadj (n - 1)
    rw [show n - 1 + 1 = 0 + n by omega] at this
    rw [show S.w 0 = S.w (0 + n) from S.w_eq (C.per 0).1.symm (C.per 0).2.2.symm]
    exact this.symm
  have p1 : (Walk.cons (hadj 0) q).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hq, h0⟩
  have p2 : (Walk.cons hlast .nil).IsPath := by simp [hlast.ne]
  have e := congrArg Subtype.val
    ((hG.subsingleton_path _ _).elim (⟨_, p1⟩ : G.Path (S.w 0) (S.w (n - 1))) ⟨_, p2⟩)
  have e' := congrArg Walk.support e
  have hm : S.w 1 ∈ (Walk.cons hlast (.nil : G.Walk _ _)).support := by
    rw [← e']; simp
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h
  · have := hinj _ _ h
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.zero_mod] at this
    omega
  · have := hinj _ _ h
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at this
    omega

section
variable {W : Type} {G : SimpleGraph W}

/-- A strand of the path gives a strand of its list of vertices. -/
theorem Listing.str {K : ℕ} {ρ : ℕ → W} {idx : W → ℕ} (L : Listing G K ρ idx) {ht : W → ℤ}
    {m M : ℤ} {A B : W} (h : StrandPair G ht m M A B) :
    Str (fun l => ht (ρ l)) m M (idx A) (idx B) := by
  obtain ⟨h1, h2, p, hp, hs⟩ := h
  refine ⟨by simp only [L.ρ_idx, h1], by simp only [L.ρ_idx, h2], fun l hl => ?_⟩
  have hK : l ≤ K := by
    have := L.idx_le A
    have := L.idx_le B
    omega
  have hm := hs _ (L.between p l (by omega))
  constructor
  · intro h
    have := L.idx_ρ l hK
    rw [hm.1 h] at this
    omega
  · intro h
    have := L.idx_ρ l hK
    rw [hm.2 h] at this
    omega

/-- **Lemma 4 of Bose et al. on the lattice**, for path shadows. -/
theorem one_strand [Fintype W] [DecidableEq W] [DecidableRel G.Adj] (S : Shadow a b G)
    (hG : G.IsAcyclic) (hd : ∀ v, G.degree v ≤ 2) {m M m' M' : ℤ} (hmM : m < M) (hmM' : m' < M')
    (ha : ∀ k, m ≤ a k ∧ a k ≤ M) (hb : ∀ k, m' ≤ b k ∧ b k ≤ M') :
    (∀ A B A' B', StrandPair G S.f m M A B → StrandPair G S.f m M A' B' → A = A' ∧ B = B') ∨
    (∀ A B A' B', StrandPair G S.g m' M' A B → StrandPair G S.g m' M' A' B' →
      A = A' ∧ B = B') := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨A, B, A', B', s, s', hne⟩ := h1
  obtain ⟨P, Q, P', Q', r, r', hne'⟩ := h2
  have hAB : A ≠ B := by rintro rfl; have := s.1; have := s.2.1; omega
  have : Nontrivial W := ⟨A, B, hAB⟩
  obtain ⟨K, ρ, idx, L⟩ := exists_listing ⟨S.connected, hG⟩ hd
  have back : ∀ u v, idx u = idx v → u = v := fun u v h => by
    rw [← L.ρ_idx u, ← L.ρ_idx v, h]
  refine no_two_two (F := fun l => S.f (ρ l)) (H := fun l => S.g (ρ l)) hmM hmM'
    (fun l hl => S.adj _ _ (L.step l hl)) ?_ ?_ (L.idx_le A) (L.idx_le B) (L.idx_le A')
    (L.idx_le B') (L.idx_le P) (L.idx_le Q) (L.idx_le P') (L.idx_le Q') (L.str s) (L.str s') ?_
    (L.str r) (L.str r') ?_
  · intro k l hk hl e1 e2
    rw [← L.idx_ρ k hk, ← L.idx_ρ l hl, S.inj _ _ e1 e2]
  · intro l _
    obtain ⟨k, hk⟩ := S.surj (ρ l)
    simp only [← hk, S.fw, S.gw]
    exact ⟨(ha k).1, (ha k).2, (hb k).1, (hb k).2⟩
  · exact fun h => hne (back _ _ h.1) (back _ _ h.2)
  · exact fun h => hne' (back _ _ h.1) (back _ _ h.2)

/-- In a tree with at most three leaves, at most one vertex is a branch point, and its degree is
three. -/
theorem few_leaves [Fintype W] [DecidableEq W] [DecidableRel G.Adj] [Nontrivial W] (hG : G.IsTree)
    (h : (ShadowTrees.leaves G).card ≤ 3) :
    (∀ v, G.degree v ≤ 3) ∧ ∀ u v, 3 ≤ G.degree u → 3 ≤ G.degree v → u = v := by
  have hE : 0 < G.edgeFinset.card := by
    have := hG.card_edgeFinset
    have := Fintype.one_lt_card (α := W)
    omega
  have hf := ShadowTrees.leaf_formula G hG hE
  have hs : ∑ v ∈ ShadowTrees.branchPoints G, (G.degree v - 2) ≤ 1 := by omega
  have hm : ∀ v, 3 ≤ G.degree v → v ∈ ShadowTrees.branchPoints G := fun v hv => by
    simpa [ShadowTrees.branchPoints] using hv
  constructor
  · intro v
    by_contra hv
    have := Finset.single_le_sum (f := fun v => G.degree v - 2) (fun _ _ => Nat.zero_le _)
      (hm v (by omega))
    omega
  · intro u v hu hv
    by_contra hne
    have hsub : ({u, v} : Finset W) ⊆ ShadowTrees.branchPoints G := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hm _ hu
      · exact hm _ hv
    have h1 := Finset.sum_le_sum_of_subset (f := fun v => G.degree v - 2) hsub
    rw [Finset.sum_pair hne] at h1
    omega

end

/-- **Theorem 1.1 for lattice cycles**, by coordinates: if the three shadows have no cycle and the
`yz`-shadow is a path, the `xy`-shadow or the `xz`-shadow has at least four leaves. -/
theorem four_leaves (C : Cyc n x y z) {W₁ W₂ W₃ : Type}
    {P : SimpleGraph W₁} {T : SimpleGraph W₂} {T' : SimpleGraph W₃}
    [Fintype W₁] [DecidableEq W₁] [DecidableRel P.Adj]
    [Fintype W₂] [DecidableEq W₂] [DecidableRel T.Adj]
    [Fintype W₃] [DecidableEq W₃] [DecidableRel T'.Adj]
    (S : Shadow y z P) (R : Shadow x y T) (R' : Shadow x z T')
    (hP : P.IsAcyclic) (hT : T.IsAcyclic) (hT' : T'.IsAcyclic) (hd : ∀ v, P.degree v ≤ 2) :
    4 ≤ (ShadowTrees.leaves T).card ∨ 4 ≤ (ShadowTrees.leaves T').card := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨i₀, i₁, hy⟩ := C.exists_minmax
  obtain ⟨j₀, j₁, hz⟩ := C.swap.exists_minmax
  have ny : y i₀ < y i₁ := by
    obtain ⟨i, j, h⟩ := C.not_const R' hT'
    have := hy i; have := hy j; omega
  have nz : z j₀ < z j₁ := by
    obtain ⟨i, j, h⟩ := C.swap.not_const R hT
    have := hz i; have := hz j; omega
  have nt : Nontrivial W₂ := ⟨R.w i₀, R.w i₁, fun h => by
    have := R.gw i₀; rw [h, R.gw] at this; omega⟩
  have nt' : Nontrivial W₃ := ⟨R'.w j₀, R'.w j₁, fun h => by
    have := R'.gw j₀; rw [h, R'.gw] at this; omega⟩
  have f := few_leaves ⟨R.connected, hT⟩ (by omega)
  have f' := few_leaves ⟨R'.connected, hT'⟩ (by omega)
  rcases one_strand S hP hd ny nz hy hz with h | h
  · exact two_strands C S R hT f.1 f.2 ny hy rfl rfl h
  · exact two_strands C.swap S.swap R' hT' f'.1 f'.2 nz hz rfl rfl h

end LatticeCycles
