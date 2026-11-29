/- GID: D5/S3/Midline/Cayley/StationaryJetKernel
   generality: G
   mirror-B: D5/B/S3/Midline/Cayley/StationaryJetKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact stationary fibers at regular and singular polynomial nodes. -/

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Stationary fibers modulo root-power ideals

For a nonzero polynomial `P` of order `m` at zero, vanishing of the first
`ell` coefficients of `H'P-HP'` is equivalent to agreement of `H` with a
constant multiple of `P` modulo `X ^ ((ell + 1) - m)`. Natural subtraction
keeps the statement valid when the node is a pole of `P'/P`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial

namespace D5.S3.Midline.Cayley.StationaryJetKernel

variable {K : Type*} [Field K] [CharZero K]

private theorem X_mul_derivative_pow (d : ℕ) :
    (X : K[X]) * (X ^ d).derivative = C (d : K) * X ^ d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [derivative_X_pow_succ, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private theorem factored_wronskian (A B : K[X]) (d m : ℕ) :
    X * ((X ^ d * A).derivative * (X ^ m * B) -
      (X ^ d * A) * (X ^ m * B).derivative) =
    X ^ (d + m) * (C ((d : K) - (m : K)) * A * B +
      X * (A.derivative * B - A * B.derivative)) := by
  rw [derivative_mul, derivative_mul, map_sub, pow_add]
  linear_combination
    A * X ^ m * B * X_mul_derivative_pow (K := K) d -
      X ^ d * A * B * X_mul_derivative_pow (K := K) m

private theorem wronskian_order (P H : K[X]) (hP : P ≠ 0) (hH : H ≠ 0)
    (hdm : H.rootMultiplicity 0 ≠ P.rootMultiplicity 0) :
    H.derivative * P - H * P.derivative ≠ 0 ∧
      (H.derivative * P - H * P.derivative).rootMultiplicity 0 =
        H.rootMultiplicity 0 + P.rootMultiplicity 0 - 1 := by
  obtain ⟨A, hA, hAnot⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hH 0
  obtain ⟨B, hB, hBnot⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  simp only [map_zero, sub_zero] at hA hB hAnot hBnot
  have hA0 : A.eval 0 ≠ 0 := by simpa [← coeff_zero_eq_eval_zero, X_dvd_iff] using hAnot
  have hB0 : B.eval 0 ≠ 0 := by simpa [← coeff_zero_eq_eval_zero, X_dvd_iff] using hBnot
  let d := H.rootMultiplicity 0
  let m := P.rootMultiplicity 0
  let R : K[X] := C ((d : K) - (m : K)) * A * B +
    X * (A.derivative * B - A * B.derivative)
  have hcast : (d : K) - (m : K) ≠ 0 := by
    exact sub_ne_zero.mpr (by simpa [d, m] using hdm)
  have hR0 : R.eval 0 ≠ 0 := by
    simpa [R] using mul_ne_zero (mul_ne_zero hcast hA0) hB0
  have hR : R ≠ 0 := by intro h; simp [h] at hR0
  have hright : (X : K[X]) ^ (d + m) * R ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) hR
  have hfactor : X * (H.derivative * P - H * P.derivative) = X ^ (d + m) * R := by
    conv_lhs => rw [hA, hB]
    exact factored_wronskian A B d m
  have hW : H.derivative * P - H * P.derivative ≠ 0 := by
    intro h
    apply hright
    rw [← hfactor, h, mul_zero]
  refine ⟨hW, ?_⟩
  have hmult := congrArg (fun Q : K[X] => Q.rootMultiplicity 0) hfactor
  have hX : (X : K[X]).rootMultiplicity 0 = 1 := by
    simpa using (rootMultiplicity_X_sub_C_pow (R := K) 0 1)
  have hpow : ((X : K[X]) ^ (d + m)).rootMultiplicity 0 = d + m := by
    simpa using (rootMultiplicity_X_sub_C_pow (R := K) 0 (d + m))
  rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero hW), hX,
    rootMultiplicity_mul hright, hpow, rootMultiplicity_eq_zero hR0, add_zero] at hmult
  change _ = d + m - 1
  omega

omit [CharZero K] in
private theorem power_dvd_wronskian (P H : K[X]) (m s ell : ℕ)
    (hP : X ^ m ∣ P) (hH : X ^ s ∣ H) (hbudget : ell + 1 ≤ s + m) :
    X ^ ell ∣ H.derivative * P - H * P.derivative := by
  have hleft : X ^ ell ∣ H.derivative * P := by
    by_cases hs : s = 0
    · have hm : ell ≤ m := by omega
      exact (pow_dvd_pow (X : K[X]) hm).trans (hP.mul_left _)
    · have hb : ell ≤ (s - 1) + m := by omega
      exact (pow_dvd_pow (X : K[X]) hb).trans
        (by simpa [pow_add] using
          mul_dvd_mul (pow_sub_one_dvd_derivative_of_pow_dvd hH) hP)
  have hright : X ^ ell ∣ H * P.derivative := by
    by_cases hm : m = 0
    · have hs : ell ≤ s := by omega
      exact (pow_dvd_pow (X : K[X]) hs).trans (hH.mul_right _)
    · have hb : ell ≤ s + (m - 1) := by omega
      exact (pow_dvd_pow (X : K[X]) hb).trans
        (by simpa [pow_add] using
          mul_dvd_mul hH (pow_sub_one_dvd_derivative_of_pow_dvd hP))
  exact dvd_sub hleft hright

/-- The entire local stationary fiber consists of constant multiples of the
denominator modulo the displayed root-power ideal, including at singular nodes. -/
theorem stationary_ideal_iff (P H : K[X]) (hP : P ≠ 0) (ell : ℕ) :
    X ^ ell ∣ H.derivative * P - H * P.derivative ↔
      ∃ c : K, X ^ ((ell + 1) - P.rootMultiplicity 0) ∣ H - C c * P := by
  let m := P.rootMultiplicity 0
  have hPm : X ^ m ∣ P := by simpa [m] using P.pow_rootMultiplicity_dvd 0
  have hcancel (c : K) :
      (H - C c * P).derivative * P - (H - C c * P) * P.derivative =
        H.derivative * P - H * P.derivative := by
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    ring
  constructor
  · intro hW
    have hcoeff : P.coeff m ≠ 0 := by
      simpa [m, rootMultiplicity_eq_natTrailingDegree'] using
        (coeff_natTrailingDegree_ne_zero.mpr hP)
    let c := H.coeff m / P.coeff m
    let D := H - C c * P
    refine ⟨c, ?_⟩
    by_cases hD : D = 0
    · change X ^ ((ell + 1) - m) ∣ D
      rw [hD]
      exact dvd_zero _
    have hDm : D.coeff m = 0 := by
      simp only [D, coeff_sub, coeff_C_mul, c]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hcoeff).symm
    have hdm : D.rootMultiplicity 0 ≠ P.rootMultiplicity 0 := by
      intro heq
      have hn := coeff_natTrailingDegree_ne_zero.mpr hD
      rw [← rootMultiplicity_eq_natTrailingDegree', heq] at hn
      exact hn hDm
    obtain ⟨hWne, horder⟩ := wronskian_order P D hP hD hdm
    have hw : X ^ ell ∣ D.derivative * P - D * P.derivative := by
      simpa only [D, hcancel] using hW
    have hord : ell ≤ D.rootMultiplicity 0 + m - 1 := by
      have := (le_rootMultiplicity_iff (a := (0 : K)) hWne).mpr
        (by simpa only [map_zero, sub_zero] using hw)
      simpa [horder, m] using this
    suffices hs : (ell + 1) - m ≤ D.rootMultiplicity 0 by
      simpa only [map_zero, sub_zero] using
        (le_rootMultiplicity_iff (a := (0 : K)) hD).mp hs
    have hsum : 1 ≤ D.rootMultiplicity 0 + m := by
      change D.rootMultiplicity 0 ≠ m at hdm
      omega
    omega
  · rintro ⟨c, hc⟩
    rw [← hcancel c]
    exact power_dvd_wronskian P (H - C c * P) m ((ell + 1) - m) ell
      hPm hc (by omega)

#print axioms stationary_ideal_iff

end D5.S3.Midline.Cayley.StationaryJetKernel
