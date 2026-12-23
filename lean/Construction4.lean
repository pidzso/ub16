/-
  "Leaves and branch points in the shadows of a cycle", Construction4.lean.
  Replacing the steps of a walk by longer walks; the words used in the proof of Lemma 5.1.
-/
import R.ub16.LowerBound6
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace LatticeCycles
open Shadows

/-! ## Replacing the steps of a walk by longer walks -/

/-- The steps of the walk with start `p` and letters `ds`: position and letter. -/
def sl : P3 → List Dir → List (P3 × Dir)
  | _, [] => []
  | p, d :: ds => (p, d) :: sl (d.move p) ds

/-- Replace the step from `p` in direction `d` by the word `W p d`. -/
def sub (W : P3 → Dir → List Dir) : P3 → List Dir → List Dir
  | _, [] => []
  | p, d :: ds => W p d ++ sub W (d.move p) ds

/-- The point `7p`. -/
def seven (p : P3) : P3 := (7 * p.1, 7 * p.2.1, 7 * p.2.2)

theorem finish_append (p : P3) (u v : List Dir) : finish p (u ++ v) = finish (finish p u) v := by
  simp [finish]

theorem vertices_append (u v : List Dir) : ∀ p : P3,
    vertices p (u ++ v) = vertices p u ++ vertices (finish p u) v := by
  induction u with
  | nil => intro p; rfl
  | cons d u ih => intro p; rw [List.cons_append, vertices, ih]; rfl

theorem sl_append (u v : List Dir) : ∀ p : P3, sl p (u ++ v) = sl p u ++ sl (finish p u) v := by
  induction u with
  | nil => intro p; rfl
  | cons d u ih => intro p; rw [List.cons_append, sl, ih]; rfl

theorem vertices_eq_sl (ds : List Dir) : ∀ p : P3, vertices p ds = (sl p ds).map Prod.fst := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih => intro p; rw [vertices, ih]; rfl

section
variable {W : P3 → Dir → List Dir} (hW : ∀ p d, finish (seven p) (W p d) = seven (d.move p))
include hW

theorem finish_sub (ds : List Dir) : ∀ p : P3, finish (seven p) (sub W p ds) = seven (finish p ds) := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih => intro p; rw [sub, finish_append, hW, ih]; rfl

theorem sl_sub (ds : List Dir) : ∀ p : P3,
    sl (seven p) (sub W p ds) = (sl p ds).flatMap fun e => sl (seven e.1) (W e.1 e.2) := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih => intro p; rw [sub, sl_append, hW, ih, sl, List.flatMap_cons]
end

theorem length_sub {W : P3 → Dir → List Dir} (h : ∀ p d, W p d ≠ []) (ds : List Dir) :
    ∀ p : P3, ds.length ≤ (sub W p ds).length := by
  induction ds with
  | nil => intro p; simp
  | cons d ds ih =>
    intro p
    have := ih (d.move p)
    have := List.length_pos_iff.2 (h p d)
    simp only [sub, List.length_append, List.length_cons]
    omega

/-! ## Moving a walk -/

/-- `c + o`. -/
def shift (c o : P3) : P3 := (c.1 + o.1, c.2.1 + o.2.1, c.2.2 + o.2.2)

theorem move_shift (d : Dir) (c o : P3) : d.move (shift c o) = shift c (d.move o) := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨a', b', e'⟩ := o
  cases d <;> simp only [Dir.move, shift, Prod.mk.injEq, and_true, true_and] <;> omega

theorem sl_shift (c : P3) (ds : List Dir) : ∀ o : P3,
    sl (shift c o) ds = (sl o ds).map fun e => (shift c e.1, e.2) := by
  induction ds with
  | nil => intro o; rfl
  | cons d ds ih => intro o; rw [sl, move_shift, ih]; rfl

theorem finish_shift (c : P3) (ds : List Dir) : ∀ o : P3,
    finish (shift c o) ds = shift c (finish o ds) := by
  induction ds with
  | nil => intro o; rfl
  | cons d ds ih => intro o; show finish (d.move _) ds = _; rw [move_shift, ih]; rfl

theorem shift_zero (c : P3) : shift c (0, 0, 0) = c := by simp [shift]

/-! ## Undirected steps -/

/-- The three axes. -/
inductive Ax | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Ax := ⟨{.X, .Y, .Z}, by intro a; cases a <;> decide⟩
instance : Fintype Dir := ⟨{.X, .Y, .Z, .x, .y, .z}, by intro a; cases a <;> decide⟩

/-- The axis of a letter. -/
def axis : Dir → Ax
  | .X | .x => .X
  | .Y | .y => .Y
  | .Z | .z => .Z

/-- The lower end of the step from `p` in direction `d`. -/
def low : P3 × Dir → P3 × Ax
  | ((a, b, c), .X) => ((a, b, c), .X)
  | ((a, b, c), .Y) => ((a, b, c), .Y)
  | ((a, b, c), .Z) => ((a, b, c), .Z)
  | ((a, b, c), .x) => ((a - 1, b, c), .X)
  | ((a, b, c), .y) => ((a, b - 1, c), .Y)
  | ((a, b, c), .z) => ((a, b, c - 1), .Z)

/-- The undirected steps of a walk. -/
def lows (p : P3) (ds : List Dir) : List (P3 × Ax) := (sl p ds).map low

theorem low_shift (c o : P3) (d : Dir) :
    low (shift c o, d) = (shift c (low (o, d)).1, (low (o, d)).2) := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨a', b', e'⟩ := o
  cases d <;> simp only [low, shift, Prod.mk.injEq, and_true, true_and] <;> omega

/-! ## The words -/

/-- The steps over `A`, `B`, `C` get their own words, all others are only enlarged. -/
inductive Kind | N | A | B | C
  deriving DecidableEq, Repr
instance : Fintype Kind := ⟨{.N, .A, .B, .C}, by intro a; cases a <;> decide⟩

open Dir in
/-- The word replacing an upward step parallel to the first axis; `D` asks for the second detour. -/
def word (D : Bool) : Kind → List Dir
  | .N => [X, X, X, X, X, X, X]
  | .A => [X, X, Z, y, X, Y, z, X] ++ (if D then [Z, Y, X, y, z] else [X]) ++ [X, X]
  | .B => [X, X, Z, X, z, X] ++ (if D then [Z, X, z] else [X]) ++ [X, X]
  | .C => [X, X, y, X, Y, X] ++ (if D then [Y, X, y] else [X]) ++ [X, X]

/-- The opposite letter. -/
def opp : Dir → Dir
  | .X => .x | .Y => .y | .Z => .z | .x => .X | .y => .Y | .z => .Z

/-- The word replacing a step in direction `d` of kind `k`. -/
def rep (D : Bool) (k : Kind) : Dir → List Dir
  | .X => word D k
  | .x => ((word D k).map opp).reverse
  | d => List.replicate 7 d

/-- The lower end of the step in direction `d` from the origin, times seven. -/
def off (d : Dir) : P3 := seven (low ((0, 0, 0), d)).1

theorem rep_finish : ∀ D k d, finish (0, 0, 0) (rep D k d) = seven (d.move (0, 0, 0)) := by decide

theorem rep_nodup : ∀ D k d, (vertices (0, 0, 0) (rep D k d)).Nodup := by decide

theorem rep_ne : ∀ D k d, rep D k d ≠ [] := by decide

/-- The interior points of the enlarged step, relative to its lower end. -/
def inn (D : Bool) (k : Kind) (a : Ax) : List P3 :=
  match a with
  | .X => (vertices (0, 0, 0) (rep D k .X)).tail
  | .Y => (vertices (0, 0, 0) (rep D k .Y)).tail
  | .Z => (vertices (0, 0, 0) (rep D k .Z)).tail

/-- The undirected steps of the enlarged step, relative to its lower end. -/
def edg (D : Bool) (k : Kind) (a : Ax) : List (P3 × Ax) :=
  match a with
  | .X => lows (0, 0, 0) (rep D k .X)
  | .Y => lows (0, 0, 0) (rep D k .Y)
  | .Z => lows (0, 0, 0) (rep D k .Z)

/-- The points of a word are its start and interior points, whichever way it is run through. -/
theorem rep_vertices : ∀ D k d, ∀ o ∈ vertices (0, 0, 0) (rep D k d),
    o = (0, 0, 0) ∨ ∃ i ∈ inn D k (axis d), o = shift (off d) i := by decide

theorem rep_edges : ∀ D k d,
    (∀ e ∈ lows (0, 0, 0) (rep D k d), ∃ i ∈ edg D k (axis d), e = (shift (off d) i.1, i.2)) ∧
    ∀ i ∈ edg D k (axis d), (shift (off d) i.1, i.2) ∈ lows (0, 0, 0) (rep D k d) := by decide

/-- Interior points are far from the ends along the axis or on the axis. -/
def Near (a : Ax) (o : P3) : Prop :=
  match a, o with
  | .X, (x, y, z) => (1 ≤ x ∧ x ≤ 6 ∧ y = 0 ∧ z = 0) ∨
      (2 ≤ x ∧ x ≤ 5 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1)
  | .Y, (x, y, z) => 1 ≤ y ∧ y ≤ 6 ∧ x = 0 ∧ z = 0
  | .Z, (x, y, z) => 1 ≤ z ∧ z ≤ 6 ∧ x = 0 ∧ y = 0

instance (a : Ax) (o : P3) : Decidable (Near a o) := by
  obtain ⟨x, y, z⟩ := o; cases a <;> unfold Near <;> infer_instance

theorem inn_near : ∀ D k a, ∀ o ∈ inn D k a, Near a o := by decide

/-- An interior point determines the enlarged step. -/
theorem near_unique {a a' : Ax} {o o' l l' : P3} (h : Near a o) (h' : Near a' o')
    (e : shift (seven l) o = shift (seven l') o') : l = l' ∧ a = a' := by
  obtain ⟨x, y, z⟩ := o
  obtain ⟨x', y', z'⟩ := o'
  obtain ⟨l1, l2, l3⟩ := l
  obtain ⟨m1, m2, m3⟩ := l'
  cases a <;> cases a' <;> simp only [Near, shift, seven, Prod.mk.injEq, reduceCtorEq, and_false,
    and_true] at * <;> omega

/-- An interior point is not seven times a point. -/
theorem near_ne {a : Ax} {o l p : P3} (h : Near a o) : shift (seven l) o ≠ seven p := by
  obtain ⟨x, y, z⟩ := o
  obtain ⟨l1, l2, l3⟩ := l
  obtain ⟨m1, m2, m3⟩ := p
  cases a <;> simp only [Near, shift, seven, Prod.mk.injEq, ne_eq] at * <;> omega

end LatticeCycles
