/- GID: D5/S3/Arith/ShortIntervals/BalaA105751TwoIndex
   generality: I
   mirror-B: D5/B/S3/Arith/ShortIntervals/BalaA105751TwoIndex
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Bounds the common prime power of two nearby terms of OEIS A105751. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-!
# Two-index gcd bound for Bala's sequence

OEIS A105751 uses the imaginary part of the Gaussian product over the indices
from one to the given endpoint. The real part supplies the common content at
the first index. The short interval between the two indices controls the
remaining gcd.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex

/-- The Gaussian product over the indices strictly above `n` and at most `m`. -/
def intervalProduct (n m : ℕ) : GaussianInt :=
  ∏ k ∈ Ioc n m, (⟨1, (k : ℤ)⟩ : GaussianInt)

private def rotatedFactor (k : ℕ) : ℂ := (k : ℂ) - Complex.I

private theorem rotatedFactor_re (k : ℕ) : (rotatedFactor k).re = (k : ℝ) := by
  simp [rotatedFactor]

private theorem rotatedFactor_ne_zero {k : ℕ} (hk : 0 < k) : rotatedFactor k ≠ 0 := by
  intro hz
  have hr : (0 : ℝ) < k := by exact_mod_cast hk
  have he := congrArg Complex.re hz
  simp only [rotatedFactor_re, Complex.zero_re] at he
  exact hr.ne' he

private theorem arg_rotatedFactor {k : ℕ} (hk : 0 < k) :
    (rotatedFactor k).arg = -Real.arctan (1 / (k : ℝ)) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hmem : (rotatedFactor k).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    apply abs_lt.mp
    apply Complex.abs_arg_lt_pi_div_two_iff.mpr
    exact Or.inl (by rwa [rotatedFactor_re])
  have hquot : Real.tan (rotatedFactor k).arg = -(1 / (k : ℝ)) := by
    rw [Complex.tan_arg, rotatedFactor_re]
    simp [rotatedFactor, neg_div]
  rw [← Real.arctan_neg, ← hquot, Real.arctan_tan hmem.1 hmem.2]

private theorem arg_rotatedProduct
    (s : Finset ℕ) (hpos : ∀ k ∈ s, 0 < k)
    (hsmall : (∑ k ∈ s, Real.arctan (1 / (k : ℝ))) ≤ 1) :
    (∏ k ∈ s, rotatedFactor k).arg = -(∑ k ∈ s, Real.arctan (1 / (k : ℝ))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      have hkpos := hpos k (mem_insert_self _ _)
      have hspos (j : ℕ) (hj : j ∈ s) := hpos j (mem_insert_of_mem hj)
      have hterm (j : ℕ) (hj : 0 < j) : 0 < Real.arctan (1 / (j : ℝ)) :=
        Real.arctan_pos.mpr (one_div_pos.mpr (by exact_mod_cast hj))
      rw [sum_insert hk] at hsmall
      have hsnonneg : 0 ≤ ∑ j ∈ s, Real.arctan (1 / (j : ℝ)) :=
        sum_nonneg fun j hj => (hterm j (hspos j hj)).le
      have hs := ih hspos (by linarith [hterm k hkpos])
      rw [prod_insert hk, sum_insert hk, Complex.arg_mul (rotatedFactor_ne_zero hkpos)
        (Finset.prod_ne_zero_iff.mpr fun j hj => rotatedFactor_ne_zero (hspos j hj))]
      · rw [hs, arg_rotatedFactor hkpos, neg_add]
      · rw [hs, arg_rotatedFactor hkpos]
        refine ⟨?_, ?_⟩ <;> linarith [Real.pi_gt_three, hterm k hkpos]

private theorem interval_toComplex (n m : ℕ) :
    ((intervalProduct n m : GaussianInt) : ℂ) =
      ∏ k ∈ Ioc n m, (1 + (k : ℂ) * Complex.I) := by
  unfold intervalProduct
  rw [map_prod]
  exact prod_congr rfl fun k _ => by simp [GaussianInt.toComplex_def']

private theorem coordinates_mul_I_pow_ne_zero (z : ℂ) (hre : z.re ≠ 0) (him : z.im ≠ 0)
    (j : ℕ) : (z * Complex.I ^ j).re ≠ 0 ∧ (z * Complex.I ^ j).im ≠ 0 := by
  induction j with
  | zero => simpa using And.intro hre him
  | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      have hr (w : ℂ) : (w * Complex.I).re = -w.im := by simp [Complex.mul_re]
      have hi (w : ℂ) : (w * Complex.I).im = w.re := by simp [Complex.mul_im]
      simpa only [hr, hi, neg_ne_zero] using And.intro ih.2 ih.1

private theorem interval_im_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ 2 * n) :
    (intervalProduct n m).im ≠ 0 := by
  let s := Ioc n m
  let f (k : ℕ) := Real.arctan (1 / (k : ℝ))
  let z := ∏ k ∈ s, rotatedFactor k
  have hk (k : ℕ) (h : k ∈ s) : n < k := (mem_Ioc.mp h).1
  have hpos (k : ℕ) (h : k ∈ s) : 0 < f k :=
    Real.arctan_pos.mpr (one_div_pos.mpr (by exact_mod_cast (Nat.zero_lt_of_lt (hk k h))))
  have hsumpos : 0 < ∑ k ∈ s, f k := by
    apply sum_pos (fun k h => hpos k h)
    exact ⟨m, mem_Ioc.mpr ⟨hnm, le_rfl⟩⟩
  have hsumsmall : (∑ k ∈ s, f k) ≤ 1 := calc
    _ ≤ ∑ _k ∈ s, (1 / ((n : ℝ) + 1)) := by
      apply sum_le_sum
      intro k h
      have hp : (0 : ℝ) < n + 1 := by positivity
      have hnk : (n : ℝ) + 1 ≤ k := by exact_mod_cast (hk k h)
      exact (Real.arctan_le_self (by positivity)).trans (one_div_le_one_div_of_le hp hnk)
    _ ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, ← div_eq_mul_one_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have hlen : m - n ≤ n + 1 := by omega
      exact_mod_cast (by simpa using hlen)
  have harg : z.arg = -(∑ k ∈ s, f k) :=
    arg_rotatedProduct s (fun k h => Nat.zero_lt_of_lt (hk k h)) hsumsmall
  have hneg : z.im < 0 := Complex.arg_neg_iff.mp (by rw [harg]; linarith)
  have hre : 0 < z.re := by
    have hangle : |z.arg| < Real.pi / 2 := by
      rw [harg, abs_neg, abs_of_pos hsumpos]
      linarith [Real.pi_gt_three]
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp hangle with hr | hz
    · exact hr
    · simp [hz] at hneg
  have hrotate : ((intervalProduct n m : GaussianInt) : ℂ) = z * Complex.I ^ s.card := by
    rw [interval_toComplex]
    change (∏ k ∈ s, _) = _
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro k _
    unfold rotatedFactor
    rw [sub_mul, Complex.I_mul_I]
    ring
  have him := (coordinates_mul_I_pow_ne_zero z hre.ne' hneg.ne s.card).2
  rw [← hrotate, ← GaussianInt.intCast_im] at him
  exact fun h => him (by simp [h])

private theorem interval_im_natAbs_le {n m : ℕ} (hm : m ≤ 2 * n) :
    (intervalProduct n m).im.natAbs ≤ (2 * n + 1) ^ (m - n) := by
  have hcast : (↑(intervalProduct n m).im.natAbs : ℝ) =
      |((intervalProduct n m : GaussianInt) : ℂ).im| := by
    rw [← GaussianInt.intCast_im, Nat.cast_natAbs, Int.cast_abs]
  have bound : |((intervalProduct n m : GaussianInt) : ℂ).im| ≤
      ((2 * n + 1 : ℕ) : ℝ) ^ (m - n) := calc
    _ ≤ ‖((intervalProduct n m : GaussianInt) : ℂ)‖ := Complex.abs_im_le_norm _
    _ ≤ _ := by
      rw [interval_toComplex, norm_prod]
      rw [← Nat.card_Ioc, ← Finset.prod_const]
      apply prod_le_prod₀ (fun k _ => norm_nonneg _)
      intro k hk
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖(k : ℂ) * Complex.I‖ := norm_add_le _ _
        _ ≤ _ := by
          have hle : (k : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
            exact_mod_cast ((mem_Ioc.mp hk).2.trans hm)
          simpa [norm_mul, add_comm] using add_le_add_left hle 1
  rw [← hcast, ← Nat.cast_pow] at bound
  exact_mod_cast bound

private theorem prefix_ne_zero (n : ℕ) : intervalProduct 0 n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _ hk
  have h := congrArg (fun x : GaussianInt => x.re) hk
  norm_num at h

private theorem gcd_interval (x y u v : ℤ) (hg : 0 < Int.gcd x y) :
    Int.gcd y (x * v + y * u) =
      Int.gcd x y * Int.gcd (y / (Int.gcd x y : ℤ)) v := by
  let g := Int.gcd x y
  have hx : x / (g : ℤ) * (g : ℤ) = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
  have hy : y / (g : ℤ) * (g : ℤ) = y := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
  have hcop := Int.gcd_ediv_gcd_ediv_gcd (i := x) (j := y) hg
  calc
    _ = Int.gcd y (x * v) := Int.gcd_add_mul_left_right _ _ _
    _ = Int.gcd (y / (g : ℤ) * (g : ℤ)) ((x / (g : ℤ) * v) * (g : ℤ)) := by
      rw [mul_right_comm, hx, hy]
    _ = _ := by
      have hc : Int.gcd (y / (g : ℤ)) (x / (g : ℤ)) = 1 :=
        (Int.gcd_comm _ _).trans hcop
      rw [Int.gcd_mul_right, Int.natAbs_natCast, Int.gcd_mul_right_right_of_gcd_eq_one hc,
        mul_comm]

/-- The interval imaginary part is nonzero and bounded in absolute value. The exact gcd identity
then bounds the common prime power at indices within a factor of two. -/
theorem twoIndexBound (p n m : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hnm : n < m)
    (hm : m ≤ 2 * n) :
    let x := (intervalProduct 0 n).re
    let y := (intervalProduct 0 n).im
    let w := (intervalProduct 0 m).im
    let v := (intervalProduct n m).im
    let g := Int.gcd x y
    v ≠ 0 ∧ v.natAbs ≤ (2 * n + 1) ^ (m - n) ∧
      Int.gcd y w = g * Int.gcd (y / (g : ℤ)) v ∧
      p ^ padicValNat p (Int.gcd y w) ≤ p ^ padicValNat p g * (2 * n + 1) ^ (m - n) := by
  dsimp only
  let x := (intervalProduct 0 n).re
  let y := (intervalProduct 0 n).im
  let w := (intervalProduct 0 m).im
  let v := (intervalProduct n m).im
  let g := Int.gcd x y
  change v ≠ 0 ∧ v.natAbs ≤ _ ∧ Int.gcd y w = g * Int.gcd (y / (g : ℤ)) v ∧ _
  have hv : v ≠ 0 := interval_im_ne_zero hn hnm hm
  have hb : v.natAbs ≤ (2 * n + 1) ^ (m - n) := interval_im_natAbs_le hm
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp hz
    exact prefix_ne_zero n (Zsqrtd.ext (by simpa using hx) (by simpa using hy))
  have hw : w = x * v + y * (intervalProduct n m).re := by
    have hprod : intervalProduct 0 n * intervalProduct n m = intervalProduct 0 m :=
      Finset.prod_Ioc_consecutive _ (Nat.zero_le _) hnm.le
    exact (congrArg (fun z : GaussianInt => z.im) hprod).symm
  have hidentity : Int.gcd y w = g * Int.gcd (y / (g : ℤ)) v := by
    rw [hw, gcd_interval _ _ _ _ hg]
  refine ⟨hv, hb, hidentity, ?_⟩
  change p ^ padicValNat p (Int.gcd y w) ≤ p ^ padicValNat p g * _
  let : Fact p.Prime := ⟨hp⟩
  have hgd : Int.gcd (y / (g : ℤ)) v ∣ v.natAbs := Int.gcd_dvd_natAbs_right _ _
  have hvpos : 0 < v.natAbs := Int.natAbs_pos.mpr hv
  have hne : Int.gcd (y / (g : ℤ)) v ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hgd hvpos)
  have hpbound : p ^ padicValNat p (Int.gcd (y / (g : ℤ)) v) ≤ v.natAbs :=
    Nat.le_of_dvd hvpos (pow_padicValNat_dvd.trans hgd)
  rw [hidentity, padicValNat.mul hg.ne' hne, pow_add]
  exact Nat.mul_le_mul_left _ (hpbound.trans hb)

end D5.S3.Arith.ShortIntervals.BalaA105751TwoIndex
