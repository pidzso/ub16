/-
  "Leaves and branch points in the shadows of a cycle", LowerBound3.lean.
  A lattice cycle and its three shadows in coordinates.
-/
import R.ub16.LowerBound1
import R.ub16.LowerBound2

set_option autoImplicit false

namespace LatticeCycles
open SimpleGraph

/-! ## A lattice cycle and its shadows, by coordinates -/

/-- `i ↦ (x i, y i, z i)` runs around a lattice cycle with `n` steps: it has period `n`, repeats no
vertex within a period, and each step changes exactly one coordinate, by one. -/
structure Cyc (n : ℕ) (x y z : ℕ → ℤ) : Prop where
  three : 3 ≤ n
  per : ∀ i, x (i + n) = x i ∧ y (i + n) = y i ∧ z (i + n) = z i
  inj : ∀ i j, x i = x j → y i = y j → z i = z j → i % n = j % n
  step : ∀ i, (x (i + 1) = x i ∧ Unit2 (y i) (z i) (y (i + 1)) (z (i + 1))) ∨
    (y (i + 1) = y i ∧ z (i + 1) = z i ∧ (x (i + 1) = x i + 1 ∨ x i = x (i + 1) + 1))

/-- `G` is the shadow graph of the walk `i ↦ (a i, b i)` in the plane; `f`, `g` are the coordinates
of its vertices. -/
structure Shadow (a b : ℕ → ℤ) {W : Type} (G : SimpleGraph W) where
  w : ℕ → W
  lazy : Lazy G w
  surj : ∀ u, ∃ i, w i = u
  f : W → ℤ
  g : W → ℤ
  fw : ∀ i, f (w i) = a i
  gw : ∀ i, g (w i) = b i
  inj : ∀ u v, f u = f v → g u = g v → u = v
  adj : ∀ u v, G.Adj u v → Unit2 (f u) (g u) (f v) (g v)

/-- The same shadow with its two coordinates interchanged. -/
def Shadow.swap {a b : ℕ → ℤ} {W : Type} {G : SimpleGraph W} (S : Shadow a b G) : Shadow b a G where
  w := S.w
  lazy := S.lazy
  surj := S.surj
  f := S.g
  g := S.f
  fw := S.gw
  gw := S.fw
  inj u v h1 h2 := S.inj u v h2 h1
  adj u v h := by have := S.adj u v h; unfold Unit2 at *; omega

theorem Shadow.w_eq {a b : ℕ → ℤ} {W : Type} {G : SimpleGraph W} (S : Shadow a b G) {i j : ℕ}
    (h1 : a i = a j) (h2 : b i = b j) : S.w i = S.w j :=
  S.inj _ _ (by rw [S.fw, S.fw, h1]) (by rw [S.gw, S.gw, h2])

variable {n : ℕ} {x y z : ℕ → ℤ}

/-- Interchanging the second and third coordinates. -/
theorem Cyc.swap (C : Cyc n x y z) : Cyc n x z y where
  three := C.three
  per i := by have := C.per i; tauto
  inj i j h1 h2 h3 := C.inj i j h1 h3 h2
  step i := by have := C.step i; unfold Unit2 at *; omega

theorem Cyc.per_mul (C : Cyc n x y z) (i k : ℕ) :
    x (i + n * k) = x i ∧ y (i + n * k) = y i ∧ z (i + n * k) = z i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := C.per (i + n * k)
    rw [show i + n * (k + 1) = i + n * k + n by ring]
    omega

theorem Cyc.mod (C : Cyc n x y z) (i : ℕ) :
    x (i % n) = x i ∧ y (i % n) = y i ∧ z (i % n) = z i := by
  have := C.per_mul (i % n) (i / n)
  rw [Nat.mod_add_div] at this
  omega

/-- The least and the greatest value of a coordinate are attained. -/
theorem Cyc.exists_minmax (C : Cyc n x y z) : ∃ i j, ∀ k, y i ≤ y k ∧ y k ≤ y j := by
  have hn : (Finset.range n).Nonempty := ⟨0, by have := C.three; simp; omega⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image _ y hn
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image _ y hn
  refine ⟨i, j, fun k => ?_⟩
  have hk : k % n ∈ Finset.range n := by
    simpa using Nat.mod_lt k (by have := C.three; omega)
  rw [← (C.mod k).2.1]
  exact ⟨hi _ hk, hj _ hk⟩

/-- Every vertex occurs strictly between `s` and `s + n`, or is the vertex at time `s`. -/
theorem Cyc.exists_later (C : Cyc n x y z) (s t : ℕ) :
    ∃ t', s ≤ t' ∧ t' < s + n ∧ x t' = x t ∧ y t' = y t ∧ z t' = z t := by
  have hn : 0 < n := by have := C.three; omega
  refine ⟨s + (t + n * s - s) % n, by omega, by have := Nat.mod_lt (t + n * s - s) hn; omega, ?_⟩
  have h1 := C.per_mul (s + (t + n * s - s) % n) ((t + n * s - s) / n)
  have h2 := C.per_mul t s
  have h3 := Nat.mod_add_div (t + n * s - s) n
  have h4 : s ≤ n * s := Nat.le_mul_of_pos_left s hn
  rw [show s + (t + n * s - s) % n + n * ((t + n * s - s) / n) = t + n * s by omega] at h1
  omega

section strands
variable {W₁ W₂ : Type} {P : SimpleGraph W₁} {T : SimpleGraph W₂}

/-- Two times with the same vertex, `i < j ≤ i + n`, are `n` apart. -/
theorem Cyc.gap (C : Cyc n x y z) {i j : ℕ} (hij : i < j) (hj : j ≤ i + n) (h1 : x i = x j)
    (h2 : y i = y j) (h3 : z i = z j) : j = i + n := by
  have h := C.inj i j h1 h2 h3
  have hn := C.three
  have h' : (j - i) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have h5 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h')
  omega

/-- The restriction in the proof of Lemma 3.1: if the `yz`-shadow has only one `y`-strand, an upward
and a downward `y`-strand of the cycle on complementary arcs have different ends in the
`xy`-shadow. -/
theorem restriction (C : Cyc n x y z) (S : Shadow y z P) {m M : ℤ} (hmM : m < M)
    (hb : ∀ k, m ≤ y k ∧ y k ≤ M)
    (huniq : ∀ A B A' B', StrandPair P S.f m M A B → StrandPair P S.f m M A' B' → A = A' ∧ B = B')
    {i j i' j' : ℕ} (hij : i < j) (hji : j ≤ i') (hij' : i' < j') (hj' : j' ≤ i + n)
    (hi : y i = m) (hj : y j = M) (hi' : y i' = M) (hjm : y j' = m)
    (h1 : ∀ k, i < k → k < j → y k ≠ m ∧ y k ≠ M)
    (h2 : ∀ k, i' < k → k < j' → y k ≠ M ∧ y k ≠ m) : x i ≠ x j' ∧ x j ≠ x i' := by
  have s1 := strandPair_up (ht := S.f) S.lazy hmM.ne hij (by rw [S.fw, hi]) (by rw [S.fw, hj])
    (fun k a b => by rw [S.fw]; exact h1 k a b)
  have s2 := (strandPair_up (ht := S.f) S.lazy hmM.ne' hij' (by rw [S.fw, hi']) (by rw [S.fw, hjm])
    (fun k a b => by rw [S.fw]; exact h2 k a b)).symm
  obtain ⟨e1, e2⟩ := huniq _ _ _ _ s1 s2
  have z1 : z i = z j' := by rw [← S.gw, ← S.gw, e1]
  have z2 : z j = z i' := by rw [← S.gw, ← S.gw, e2]
  have hn := C.three
  constructor
  · intro hx
    have hgap := C.gap (by omega : i < j') hj' hx (by omega) z1
    -- both neighbours of the lowest vertex lie one unit above it
    have a1 := C.step i
    obtain ⟨k, rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
    have a2 := C.step k
    have b1 : y (i + 1) ≠ m := by
      rcases (Nat.succ_le_of_lt hij).eq_or_lt with h | h
      · have : i + 1 = j := h
        rw [this]; omega
      · exact (h1 (i + 1) (by omega) h).1
    have b2 : y k ≠ m := by
      rcases (Nat.le_of_lt_succ hij').eq_or_lt with h | h
      · rw [← h]; omega
      · exact (h2 k h (by omega)).2
    have c1 := hb (i + 1)
    have c2 := hb k
    unfold Unit2 at a1 a2
    have := C.gap (i := i + 1) (j := k) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro hx
    have hjj : j = i' := by
      by_contra hne
      have := C.gap (i := j) (j := i') (by omega) (by omega) hx (by omega) z2
      omega
    subst hjj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have a1 := C.step k
    have a2 := C.step (k + 1)
    have b1 : y k ≠ M := by
      rcases (Nat.le_of_lt_succ hij).eq_or_lt with h | h
      · rw [← h]; omega
      · exact (h1 k h (by omega)).2
    have b2 : y (k + 1 + 1) ≠ M := by
      rcases (Nat.succ_le_of_lt hij').eq_or_lt with h | h
      · have : k + 1 + 1 = j' := h
        rw [this]; omega
      · exact (h2 (k + 1 + 1) (by omega) h).1
    have c1 := hb k
    have c2 := hb (k + 1 + 1)
    unfold Unit2 at a1 a2
    have := C.gap (i := k) (j := k + 1 + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

variable [Fintype W₂] [DecidableEq W₂] [DecidableRel T.Adj]

/-- **Lemma 3.1 for lattice cycles.** If the `xy`-shadow is a tree in which at most one vertex is a
branch point, of degree at most three, the `yz`-shadow does not have a unique `y`-strand. -/
theorem two_strands (C : Cyc n x y z) (S : Shadow y z P) (R : Shadow x y T) (hT : T.IsAcyclic)
    (h3 : ∀ v, T.degree v ≤ 3) (hbr : ∀ u v, 3 ≤ T.degree u → 3 ≤ T.degree v → u = v)
    {m M : ℤ} (hmM : m < M) (hb : ∀ k, m ≤ y k ∧ y k ≤ M) {s t₀ : ℕ} (hs : y s = m) (ht₀ : y t₀ = M) :
    ¬ ∀ A B A' B', StrandPair P S.f m M A B → StrandPair P S.f m M A' B' → A = A' ∧ B = B' := by
  intro huniq
  -- every strand of the `xy`-shadow has a branch point in its interior
  have branch : ∀ A B (p : T.Walk A B), p.IsPath → R.g A = m → R.g B = M →
      (∀ u ∈ p.support, (R.g u = m → u = A) ∧ (R.g u = M → u = B)) →
      ∃ v ∈ p.support, v ≠ A ∧ v ≠ B ∧ 3 ≤ T.degree v := by
    intro A B p hp hA hB hps
    by_contra hcon
    push Not at hcon
    have hAB : A ≠ B := by rintro rfl; omega
    obtain ⟨a, ha⟩ := R.surj A
    obtain ⟨b₀, hb₀⟩ := R.surj B
    obtain ⟨b, h1, h2, e1, e2, -⟩ := C.exists_later a b₀
    have hbB : R.w b = B := (R.w_eq e1 e2).trans hb₀
    have ha' : R.w (a + n) = A := (R.w_eq (C.per a).1 (C.per a).2.1).trans ha
    obtain ⟨i, j, g1, g2, g3, g4, g5, g6⟩ := exists_pass (fun k => R.w k = A) (fun k => R.w k = B)
      (fun k h h' => hAB (h.symm.trans h')) _ a b rfl h1 ha hbB
    obtain ⟨i', j', k1, k2, k3, k4, k5, k6⟩ := exists_pass (fun k => R.w k = B)
      (fun k => R.w k = A) (fun k h h' => hAB (h'.symm.trans h)) _ b (a + n) rfl h2.le hbB ha'
    have hd : ∀ u ∈ p.support, u ≠ A → u ≠ B → T.degree u ≤ 2 := fun u a b c =>
      Nat.le_of_lt_succ (hcon u a b c)
    have st1 := stay hT hAB p hp hd R.lazy g4 g5 g6
    have st2 := stay hT hAB.symm p.reverse hp.reverse
      (fun u h1 h2 h3 => hd u (by simpa using h1) h3 h2) R.lazy k4 k5 k6
    have yi : y i = m := by rw [← R.gw, g4, hA]
    have yj : y j = M := by rw [← R.gw, g5, hB]
    have yi' : y i' = M := by rw [← R.gw, k4, hB]
    have yj' : y j' = m := by rw [← R.gw, k5, hA]
    refine (restriction C S hmM hb huniq g2 (g3.trans k1) k2 (by omega) yi yj yi' yj' ?_ ?_).1 ?_
    · intro k q1 q2
      have hm := hps _ (st1 k q1 q2)
      rw [R.gw] at hm
      exact ⟨fun h => (g6 k q1 q2).1 (hm.1 h), fun h => (g6 k q1 q2).2 (hm.2 h)⟩
    · intro k q1 q2
      have hm := hps _ (by simpa using st2 k q1 q2)
      rw [R.gw] at hm
      exact ⟨fun h => (k6 k q1 q2).1 (hm.2 h), fun h => (k6 k q1 q2).2 (hm.1 h)⟩
    · rw [← R.fw, ← R.fw, g4, k5]
  -- two strands of the cycle
  obtain ⟨t, h1, h2, -, e2, -⟩ := C.exists_later s t₀
  have ht : y t = M := e2.trans ht₀
  obtain ⟨i, j, g1, g2, g3, g4, g5, g6⟩ := exists_pass (fun k => y k = m) (fun k => y k = M)
    (fun k h h' => hmM.ne (h.symm.trans h')) _ s t rfl h1 hs ht
  obtain ⟨i', j', k1, k2, k3, k4, k5, k6⟩ := exists_pass (fun k => y k = M)
    (fun k => y k = m) (fun k h h' => hmM.ne (h'.symm.trans h)) _ t (s + n) rfl h2.le ht
    ((C.per s).2.1.trans hs)
  have hne := restriction C S hmM hb huniq g2 (g3.trans k1) k2 (by omega) g4 g5 k4 k5 g6 k6
  obtain ⟨a1, a2, p, hp, hps⟩ := strandPair_up (ht := R.g) R.lazy hmM.ne g2 (by rw [R.gw]; exact g4)
    (by rw [R.gw]; exact g5) (fun k a b => by rw [R.gw]; exact g6 k a b)
  obtain ⟨b1, b2, q, hq, hqs⟩ := (strandPair_up (ht := R.g) R.lazy hmM.ne' k2 (by rw [R.gw]; exact k4)
    (by rw [R.gw]; exact k5) (fun k a b => by rw [R.gw]; exact k6 k a b)).symm
  obtain ⟨v, v1, v2, v3, v4⟩ := branch _ _ p hp a1 a2 hps
  obtain ⟨v', v1', v2', v3', v4'⟩ := branch _ _ q hq b1 b2 hqs
  obtain rfl := hbr v v' v4 v4'
  have h1' : ∀ u, u ≠ v → T.degree u ≤ 2 := fun u hu => by
    by_contra h
    exact hu (hbr u v (by omega) v4)
  rcases strands_share_end hmM.ne (h3 v) h1' a1 a2 b1 b2 p hp hps q hq hqs v1 v2 v3 v1' v2' v3'
    with h | h
  · exact hne.1 (by rw [← R.fw, ← R.fw, h])
  · exact hne.2 (by rw [← R.fw, ← R.fw, h])

end strands
end LatticeCycles
