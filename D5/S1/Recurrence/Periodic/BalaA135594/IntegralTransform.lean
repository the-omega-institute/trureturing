/- GID: D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/BalaA135594/IntegralTransform
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact actual A135594 IntegralTransform link from the protected integer secant sequence. -/

import D5.S1.Recurrence.Periodic.BalaA135594.OddModes
import D5.S1.Recurrence.Periodic.BalaA135594.SecantDifferential
import Mathlib.Tactic.FieldSimp

namespace D5.S1.Recurrence.Periodic.BalaA135594.IntegralTransform
open Polynomial
open scoped BigOperators
open D5.S1.Recurrence.Periodic.SecantNumberPurePeriodRefutation
open D5.S1.Recurrence.Periodic.BalaA135594.OddModes
open D5.S1.Recurrence.Periodic.BalaA135594.SecantDifferential

abbrev E := Module.End ℤ P

noncomputable def balaInteger (n : ℕ) : ℤ := ((T^n) (1:P)).eval 0

theorem numerator_operator_binomial (n : ℕ) :
    (((D^2-1)^n:E) (1:P)).eval 0=balaNumerator n := by
  have hc : Commute (D^2) (-1:E) := (Commute.one_right _).neg_right
  have H := hc.add_pow n
  rw [←sub_eq_add_neg] at H
  rw [H]
  unfold balaNumerator
  simp only [LinearMap.sum_apply,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←pow_mul,Module.End.mul_apply,Module.End.mul_apply]
  have hsign : (-1:E)^(n-i)=(((-1:ℤ)^(n-i):ℤ):E) := by push_cast; rfl
  rw [hsign,Module.End.intCast_apply,Module.End.natCast_apply,map_smul,map_nsmul]
  rw [D_pow_secPoly]
  have he : (secPoly (2*i)).eval 0=a i := actual_secant_differential i
  rw [smul_eq_C_mul,nsmul_eq_mul,eval_mul,eval_mul,eval_C,eval_natCast,he]
  ring

theorem bala_numerator_integral (n : ℕ) :
    balaNumerator n=(2:ℤ)^n*balaInteger n := by
  rw [←numerator_operator_binomial,D_square_sub_one]
  have hc : Commute (2:E) T := Commute.ofNat_left _ _
  rw [hc.mul_pow,Module.End.mul_apply]
  have htwo : (2:E)^n=((2^n:ℕ):E) := by push_cast; rfl
  rw [htwo,Module.End.natCast_apply,nsmul_eq_mul,eval_mul,eval_natCast]
  unfold balaInteger
  push_cast
  rfl

theorem bala_integer_source_identity (n : ℕ) :
    (balaInteger n:ℚ)=(balaNumerator n:ℚ)/(2:ℚ)^n := by
  rw [bala_numerator_integral]
  push_cast
  field_simp

theorem bala_integer_odd_reduction (q n : ℕ) (hq : Odd q) :
    (balaInteger n:ZMod q)=balaOddResidue q n := by
  unfold balaOddResidue
  rw [bala_numerator_integral]
  push_cast
  have htwo : IsUnit (2:ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hq.coprime_two_left
  rw [←mul_assoc,←mul_pow,ZMod.inv_mul_of_unit _ htwo,one_pow,one_mul]

end D5.S1.Recurrence.Periodic.BalaA135594.IntegralTransform
