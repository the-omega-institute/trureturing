/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Subdivision
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type0.type0_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type0.type0_strict
   digest: Exact cone subdivision for strict positivity of cubics. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Search
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact cone subdivision for strict positivity of cubics. -/

open scoped BigOperators
open Finset

namespace SevenCoupon

abbrev Tensor (n : Nat) := Fin n → Fin n → Fin n → Int

def trilinear {n : Nat} (t : Tensor n) (x y z : Fin n → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, y j * ∑ k, z k * (t i j k : ℝ)

structure Shift (n : Nat) where
  i : Fin n
  j : Fin n
  p : Nat
  q : Nat

namespace Shift

def reverse {n : Nat} (s : Shift n) : Shift n := ⟨s.j, s.i, s.q, s.p⟩

private def pull {n : Nat} (s : Shift n) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  (if k = s.i then (s.p : ℝ) * x s.i else x k) +
    (if k = s.j then (s.q : ℝ) * x s.i else 0)

private def push {n : Nat} (s : Shift n) (f : Fin n → Int) (k : Fin n) : Int :=
  if k = s.i then (s.p : Int) * f s.i + (s.q : Int) * f s.j else f k

def tensor {n : Nat} (s : Shift n) (t : Tensor n) : Tensor n :=
  fun i j k => s.push (fun a =>
    s.push (fun b => s.push (fun c => t a b c) k) j) i

private theorem dot {n : Nat} (s : Shift n) (x f : Fin n → ℝ) :
    (∑ k, x k * (if k = s.i then (s.p : ℝ) * f s.i + (s.q : ℝ) * f s.j else f k)) =
      ∑ k, s.pull x k * f k := by
  have hpoint (k : Fin n) :
      x k * (if k = s.i then (s.p : ℝ) * f s.i + (s.q : ℝ) * f s.j else f k) =
        (if k = s.i then (s.p : ℝ) * x s.i else x k) * f k +
        (if k = s.i then (s.q : ℝ) * x s.i * f s.j else 0) := by
    by_cases hk : k = s.i
    · subst k
      simp only [ite_true]
      ring
    · simp [hk]
  simp only [hpoint, pull, add_mul, sum_add_distrib, sum_ite_eq',
    mem_univ, ite_true]
  congr 1
  have hterm (k : Fin n) :
      (if k = s.j then (s.q : ℝ) * x s.i else 0) * f k =
        if k = s.j then (s.q : ℝ) * x s.i * f s.j else 0 := by
    by_cases h : k = s.j <;> simp [h]
  simp [hterm]

private theorem transform {n : Nat} (s : Shift n) (t : Tensor n) (x y z : Fin n → ℝ) :
    trilinear (s.tensor t) x y z = trilinear t (s.pull x) (s.pull y) (s.pull z) := by
  have outer (f : Fin n → Fin n → Fin n → Int) :
      trilinear (fun i j k => s.push (fun a => f a j k) i) x y z =
        trilinear f (s.pull x) y z := by
    unfold trilinear
    rw [← s.dot x (fun a => ∑ j, y j * ∑ k, z k * (f a j k : ℝ))]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = s.i
    · subst i
      simp only [push, ite_true, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro j _ <;>
        apply sum_congr rfl <;> intro k _ <;> ring
    · simp [push, hi]
  have middle (f : Fin n → Fin n → Fin n → Int) :
      trilinear (fun i j k => s.push (fun a => f i a k) j) (s.pull x) y z =
        trilinear f (s.pull x) (s.pull y) z := by
    unfold trilinear
    apply sum_congr rfl
    intro i _
    rw [← s.dot y (fun a => ∑ k, z k * (f i a k : ℝ))]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases hj : j = s.i
    · simp only [push, hj, ite_true, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring
    · simp [push, hj]
  unfold tensor
  rw [outer, middle]
  unfold trilinear
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← s.dot z (fun a => (t i j a : ℝ))]
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases hk : k = s.i <;> simp [push, hk]

private theorem decompose {n : Nat} (s : Shift n) (hne : s.i ≠ s.j) (hp : 0 < s.p)
    (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) (h : (s.q : ℝ) * x s.i ≤ s.p * x s.j) :
    ∃ y, (∀ k, 0 ≤ y k) ∧ s.pull y = x := by
  have hpos : 0 < (s.p : ℝ) := by exact_mod_cast hp
  let y (k : Fin n) :=
    if k = s.i then x s.i / (s.p : ℝ)
    else if k = s.j then x s.j - (s.q : ℝ) * (x s.i / (s.p : ℝ)) else x k
  have hle : (s.q : ℝ) * (x s.i / (s.p : ℝ)) ≤ x s.j := by
    rw [← mul_div_assoc, div_le_iff₀ hpos, mul_comm (x s.j)]
    exact h
  refine ⟨y, ?_, ?_⟩
  · intro k
    unfold y
    split_ifs
    · exact div_nonneg (hx _) hpos.le
    · exact sub_nonneg.mpr hle
    · exact hx k
  · funext k
    by_cases hi : k = s.i
    · subst k
      simp [pull, y, hne, mul_div_cancel₀ _ hpos.ne']
    · by_cases hj : k = s.j
      · subst k
        simp [pull, y, hne.symm]
      · simp [pull, y, hi, hj]

end Shift

def Tensor.leafCheck {n : Nat} (t : Tensor n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (List.finRange n).all fun k => decide (0 ≤ t i j k)

end SevenCoupon

namespace SevenCoupon

/-- Cubic coefficients with their three ordered indices. Dense vectors share the
transformed entries between branches of the subdivision. -/
abbrev Dense (n : Nat) := Vector (Vector (Vector Int n) n) n

def dense {n : Nat} (t : Tensor n) : Dense n :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun k => t i j k

def Dense.read {n : Nat} (v : Dense n) : Tensor n :=
  fun i j k => ((v.get i).get j).get k

@[simp] theorem dense_read {n : Nat} (t : Tensor n) : (dense t).read = t := by
  funext i j k
  simp [dense, Dense.read, Vector.get]
  rfl

inductive Subdivision (n : Nat) where
  | leaf
  | split (s : Shift n) (first second : Subdivision n)

def Subdivision.check {n : Nat} (t : Dense n) : Subdivision n → Bool
  | .leaf => t.read.leafCheck
  | .split s a b => (s.i != s.j) && decide (0 < s.p) && decide (0 < s.q) &&
    a.check (dense (s.tensor t.read)) && b.check (dense (s.reverse.tensor t.read))

/-- The order-independent edge predicate used by the ordered draw objective. -/
def CoverType.hasEdge (row : CoverType) (i j k : Fin row.order) : Bool :=
  if i < j then
    if j < k then row.edges.contains (i,j,k)
    else if i < k then row.edges.contains (i,k,j)
    else row.edges.contains (k,i,j)
  else
    if i < k then row.edges.contains (j,i,k)
    else if j < k then row.edges.contains (j,k,i)
    else row.edges.contains (k,j,i)

def CoverType.tensor (row : CoverType) : Tensor row.order :=
  fun i j k => if row.hasEdge i j k then -2 else 1

/-- Strict copositivity: the cubic is positive on every nonzero nonnegative vector. -/
def Tensor.StrictlyPositive {n : ℕ} (t : Tensor n) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < trilinear t x x x

private theorem strictLeaf {n : ℕ} {t : Tensor n} (hn : t.leafCheck = true)
    (hd : ∀ i, 0 < t i i i) : t.StrictlyPositive := by
  simp only [Tensor.leafCheck, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hn
  intro x hx hne
  have hpos : ∃ i, 0 < x i := by
    by_contra! h
    exact hne (funext fun i => le_antisymm (h i) (hx i))
  obtain ⟨i, hi⟩ := hpos
  have inner_nonneg (j k : Fin n) : 0 ≤ ∑ l, x l * (t j k l : ℝ) :=
    sum_nonneg fun l _ => mul_nonneg (hx l) (by exact_mod_cast hn j k l)
  have inner_pos : 0 < ∑ l, x l * (t i i l : ℝ) :=
    sum_pos' (fun l _ => mul_nonneg (hx l) (by exact_mod_cast hn i i l))
      ⟨i, mem_univ _, mul_pos hi (by exact_mod_cast hd i)⟩
  have middle_pos : 0 < ∑ k, x k * ∑ l, x l * (t i k l : ℝ) :=
    sum_pos' (fun k _ => mul_nonneg (hx k) (inner_nonneg i k))
      ⟨i, mem_univ _, mul_pos hi inner_pos⟩
  exact sum_pos'
    (fun j _ => mul_nonneg (hx j) (sum_nonneg fun k _ => mul_nonneg (hx k) (inner_nonneg j k)))
    ⟨i, mem_univ _, mul_pos hi middle_pos⟩

theorem Tensor.StrictlyPositive.split {n : ℕ} {t : Tensor n} (s : Shift n)
    (hne : s.i ≠ s.j) (hp : 0 < s.p) (hq : 0 < s.q)
    (ha : (s.tensor t).StrictlyPositive) (hb : (s.reverse.tensor t).StrictlyPositive) :
    t.StrictlyPositive := by
  intro x hx hxne
  have nonzero (r : Shift n) (y : Fin n → ℝ)
      (hyx : Shift.pull r y = x) : y ≠ 0 := by
    rintro rfl
    apply hxne
    rw [← hyx]
    funext k
    change ((if k = r.i then (r.p : ℝ) * (0 : Fin n → ℝ) r.i else (0 : Fin n → ℝ) k) +
      (if k = r.j then (r.q : ℝ) * (0 : Fin n → ℝ) r.i else 0)) = 0
    simp
  rcases le_total ((s.q : ℝ) * x s.i) ((s.p : ℝ) * x s.j) with h | h
  · obtain ⟨y, hy, hyx⟩ := Shift.decompose s hne hp x hx h
    simpa only [Shift.transform, hyx] using ha y hy (nonzero s y hyx)
  · obtain ⟨y, hy, hyx⟩ := Shift.decompose s.reverse hne.symm hq x hx h
    simpa only [Shift.transform, hyx] using hb y hy (nonzero s.reverse y hyx)

/-- The additional leaf condition for strict positivity. The accepted subdivision
check supplies nonnegative coefficients and the validity of every split. -/
def Subdivision.diagonalCheck {n : ℕ} (t : Tensor n) : Subdivision n → Bool
  | .leaf => (List.finRange n).all fun i => decide (0 < t i i i)
  | .split s a b =>
    a.diagonalCheck (s.tensor t) && b.diagonalCheck (s.reverse.tensor t)

theorem Subdivision.strictSound {n : ℕ} (tree : Subdivision n) (t : Dense n)
    (hn : tree.check t = true) (hd : tree.diagonalCheck t.read = true) : t.read.StrictlyPositive := by
  induction tree generalizing t with
  | leaf =>
    apply strictLeaf hn
    simpa only [diagonalCheck, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] using hd
  | split s a b ia ib =>
    simp only [Subdivision.check, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn
    simp only [diagonalCheck, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨⟨hne, hp⟩, hq⟩, ha⟩, hb⟩ := hn
    exact Tensor.StrictlyPositive.split s hne hp hq
      (by simpa using ia _ ha (by simpa only [dense_read] using hd.1))
      (by simpa using ib _ hb (by simpa only [dense_read] using hd.2))

end SevenCoupon
