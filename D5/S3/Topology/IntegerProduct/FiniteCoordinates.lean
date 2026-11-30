/- GID: D5/S3/Topology/IntegerProduct/FiniteCoordinates
   generality: G
   mirror-B: D5/B/S3/Topology/IntegerProduct/FiniteCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Length growth forces finite-coordinate dependence on countable integer products. -/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Logic.Encodable.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A finite-coordinate form of the Dudley length argument for full integer
products. No regularity of the homomorphism or normalization of the length
at zero is assumed. All scalar multiples in the target are natural multiples.
-/

@[expose] public section

namespace Omega.IntegerProduct

universe u v

open Finset

private def diagonal (g : ℕ → ℕ → ℤ) (r : ℕ → ℕ) (n j : ℕ) : ℤ :=
  ∑ i ∈ Ico n (j + 1), (∏ k ∈ Ico n i, (r k : ℤ)) * g i j

private theorem diagonal_recursion (g : ℕ → ℕ → ℤ) (r : ℕ → ℕ)
    (hg : ∀ n j, j < n → g n j = 0) (n : ℕ) :
    diagonal g r n = g n + r n • diagonal g r (n + 1) := by
  funext j
  change diagonal g r n j = g n j + r n • diagonal g r (n + 1) j
  by_cases hj : n ≤ j
  · unfold diagonal
    rw [sum_eq_sum_Ico_succ_bot (by omega : n < j + 1)]
    simp only [Ico_self, prod_empty, one_mul]
    rw [nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [prod_eq_prod_Ico_succ_bot (by have := (mem_Ico.mp hi).1; omega)]
    exact mul_assoc _ _ _
  · have hnj : j < n := by omega
    simp [diagonal, Ico_eq_empty_of_le (by omega : j + 1 ≤ n),
      Ico_eq_empty_of_le (by omega : j + 1 ≤ n + 1), hg n j hnj]

private theorem length_recursion_impossible {B : Type v} [AddGroup B]
    (L : B → ℕ) (Lneg : ∀ b, L (-b) = L b)
    (Ladd : ∀ b c, L (b + c) ≤ L b + L c)
    (Lmul : ∀ b, b ≠ 0 → ∀ n : ℕ, 1 ≤ n → max n (L b) ≤ L (n • b))
    (a y : ℕ → B) (ha : ∀ n, a n ≠ 0)
    (hy : ∀ n, y n = a n + ((∑ k ∈ range (n + 1), L (a k)) + n + 2) • y (n + 1)) :
    False := by
  let A : ℕ → ℕ := fun n => ∑ k ∈ range n, L (a k)
  let r : ℕ → ℕ := fun n => A (n + 1) + n + 2
  have hr (n : ℕ) : 1 ≤ r n := by dsimp [r]; omega
  have hrec (n : ℕ) : y n = a n + r n • y (n + 1) := hy n
  have hA (n : ℕ) : A (n + 1) = A n + L (a n) := sum_range_succ _ _
  have har (n : ℕ) : L (a n) < r n := by dsimp [r]; rw [hA]; omega
  have hyn (n : ℕ) : y n ≠ 0 := by
    intro hz
    have hs : r n • y (n + 1) = -a n := by
      calc
        r n • y (n + 1) = -a n + (a n + r n • y (n + 1)) :=
          (neg_add_cancel_left _ _).symm
        _ = -a n := by rw [← hrec n, hz, add_zero]
    by_cases hz' : y (n + 1) = 0
    · have : a n = 0 := by simpa [hz, hz'] using (hrec n).symm
      exact ha n this
    · have hb := (le_max_left (r n) (L (y (n + 1)))) |>.trans (Lmul _ hz' _ (hr n))
      rw [hs, Lneg] at hb
      exact (Nat.not_le_of_lt (har n)) hb
  have hbound (n : ℕ) : max (r n) (L (y (n + 1))) ≤ L (a n) + L (y n) := by
    have hs : r n • y (n + 1) = -a n + y n := by
      rw [hrec n, neg_add_cancel_left]
    exact (Lmul _ (hyn (n + 1)) _ (hr n)).trans (by rw [hs]; simpa [Lneg] using Ladd (-a n) (y n))
  have hupper (n : ℕ) : L (y n) ≤ L (y 0) + A n := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      have hb := (le_max_right (r n) (L (y (n + 1)))) |>.trans (hbound n)
      rw [hA]
      omega
  have hb := (le_max_left (r (L (y 0))) (L (y (L (y 0) + 1)))) |>.trans (hbound (L (y 0)))
  have hu := hupper (L (y 0))
  dsimp [r] at hb
  rw [hA] at hb
  omega

private theorem exists_killed_tail {B : Type v} [AddGroup B]
    (L : B → ℕ) (Lneg : ∀ b, L (-b) = L b)
    (Ladd : ∀ b c, L (b + c) ≤ L b + L c)
    (Lmul : ∀ b, b ≠ 0 → ∀ n : ℕ, 1 ≤ n → max n (L b) ≤ L (n • b))
    (h : (ℕ → ℤ) →+ B) :
    ∃ n : ℕ, ∀ x : ℕ → ℤ, (∀ j, j < n → x j = 0) → h x = 0 := by
  classical
  by_contra hn
  push Not at hn
  choose g hg hgn using hn
  let a : ℕ → B := fun n => h (g n)
  let r : ℕ → ℕ := fun n => (∑ k ∈ range (n + 1), L (a k)) + n + 2
  let y : ℕ → B := fun n => h (diagonal g r n)
  apply length_recursion_impossible L Lneg Ladd Lmul a y hgn
  intro n
  change h (diagonal g r n) = h (g n) + r n • h (diagonal g r (n + 1))
  rw [diagonal_recursion g r hg n, map_add, map_nsmul]

/-- Every additive homomorphism from a countable full integer product into a
possibly noncommutative additive group with the given integer length bounds
is determined by finitely many coordinates. -/
theorem finite_coordinates {I : Type u} [Countable I] {B : Type v} [AddGroup B]
    (L : B → ℕ) (Lneg : ∀ b, L (-b) = L b)
    (Ladd : ∀ b c, L (b + c) ≤ L b + L c)
    (Lmul : ∀ b, b ≠ 0 → ∀ n : ℕ, 1 ≤ n → max n (L b) ≤ L (n • b))
    (h : (I → ℤ) →+ B) :
    ∃ S : Finset I, ∀ x y : I → ℤ, (∀ i ∈ S, x i = y i) → h x = h y := by
  classical
  let _ : Encodable I := Encodable.ofCountable I
  let e : I → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  let H : (ℕ → ℤ) →+ B :=
    { toFun := fun z => h (fun i => z (e i))
      map_zero' := h.map_zero
      map_add' := fun z w => h.map_add (fun i => z (e i)) (fun i => w (e i)) }
  obtain ⟨n, hn⟩ := exists_killed_tail L Lneg Ladd Lmul H
  refine ⟨(range n).preimage e he.injOn, ?_⟩
  intro x y hxy
  let z : ℕ → ℤ := Function.extend e (x - y) 0
  have hz (i : I) : z (e i) = x i - y i := he.extend_apply (x - y) (0 : ℕ → ℤ) i
  have hzt (j : ℕ) (hj : j < n) : z j = 0 := by
    by_cases hjr : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hjr
      rw [hz, sub_eq_zero]
      exact hxy i (mem_preimage.mpr (mem_range.mpr hj))
    · exact Function.extend_apply' (x - y) (0 : ℕ → ℤ) j hjr
  have hH : H z = 0 := hn z hzt
  have heq : (fun i => z (e i)) = x - y := funext hz
  change h (fun i => z (e i)) = 0 at hH
  rw [heq, map_sub, sub_eq_zero] at hH
  exact hH

end Omega.IntegerProduct
