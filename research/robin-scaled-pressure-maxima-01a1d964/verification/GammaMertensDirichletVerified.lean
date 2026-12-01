import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Sharp Abel summation for signed Dirichlet polynomials. -/

open scoped BigOperators
open MeasureTheory Set

noncomputable section

namespace GammaMertensDirichlet

def partialSum (coeff : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 0 (Nat.floor x), coeff k

def truncated (coeff : ℕ → ℂ) (D : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 0 D, (k : ℂ) ^ z * coeff k

/-- A signed summatory bound controls the truncated Dirichlet polynomial
on the negative Mellin line, including its dependence on the ordinate. -/
theorem truncated_norm_le (coeff : ℕ → ℂ) (hzero : coeff 0 = 0)
    {A β : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : z ≠ 0) (hk : 0 < β + z.re)
    (hM : ∀ x : ℝ, 1 ≤ x → ‖partialSum coeff x‖ ≤ A * x ^ β)
    {D : ℕ} (hD : 1 ≤ D) :
    ‖truncated coeff D z‖ ≤ A * (1 + ‖z‖ / (β + z.re)) *
      (D : ℝ) ^ (β + z.re) := by
  let f (x : ℝ) : ℂ := (x : ℂ) ^ z
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hprop (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt f (z * (x : ℂ) ^ (z - 1)) x :=
    hasDerivAt_ofReal_cpow_const (by linarith) hz
  have hcont : ContinuousOn (deriv f) (Icc 1 (D : ℝ)) := by
    apply ContinuousOn.congr
      (f := fun x : ℝ => z * (x : ℂ) ^ (z - 1))
    · exact continuousOn_const.mul (fun x hx =>
        (Complex.continuousAt_ofReal_cpow_const x (z - 1)
          (Or.inr (by have := hx.1; linarith))).continuousWithinAt)
    · intro x hx
      exact (hprop x hx.1).deriv
  have hAbel :
      truncated coeff D z =
        f (D : ℝ) * partialSum coeff D -
          ∫ x in Ioc 1 (D : ℝ), deriv f x * partialSum coeff x := by
    simpa [truncated, partialSum, f] using
      (sum_mul_eq_sub_integral_mul₀' (f := f) coeff hzero D
        (fun x hx => (hprop x hx.1).differentiableAt) hcont.integrableOn_Icc)
  have hboundary : ‖f (D : ℝ) * partialSum coeff D‖ ≤ A * (D : ℝ) ^ (β + z.re) := by
    have hDp : 0 < (D : ℝ) := by linarith
    rw [norm_mul]
    change ‖((D : ℝ) : ℂ) ^ z‖ * ‖partialSum coeff D‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hDp]
    calc
      _ ≤ (D : ℝ) ^ z.re * (A * (D : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_left (hM D hDreal) (Real.rpow_nonneg hDp.le _)
      _ = _ := by rw [Real.rpow_add hDp]; ring
  let major (x : ℝ) := (A * ‖z‖) * x ^ (β + z.re - 1)
  have hmajor : IntegrableOn major (Ioc 1 (D : ℝ)) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul ?_)
    intro x hx
    exact (Real.continuousAt_rpow_const x _ (Or.inl (by have := hx.1; linarith))).continuousWithinAt
  have hnorm :
      ‖∫ x in Ioc 1 (D : ℝ), deriv f x * partialSum coeff x‖ ≤
        ∫ x in Ioc 1 (D : ℝ), major x := by
    apply norm_integral_le_of_norm_le hmajor
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro x hx
    have hxp : 0 < x := by have := hx.1; linarith
    rw [norm_mul, (hprop x hx.1.le).deriv, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hxp, Complex.sub_re, Complex.one_re]
    calc
      _ ≤ ‖z‖ * x ^ (z.re - 1) * (A * x ^ β) :=
        mul_le_mul_of_nonneg_left (hM x hx.1.le)
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hxp.le _))
      _ = major x := by
        simp only [major, show β + z.re - 1 = (z.re - 1) + β by ring,
          Real.rpow_add hxp]
        ring
  have hmajor_bound : (∫ x in Ioc 1 (D : ℝ), major x) ≤
      A * (‖z‖ / (β + z.re)) * (D : ℝ) ^ (β + z.re) := by
    rw [← intervalIntegral.integral_of_le hDreal]
    change (∫ x in (1 : ℝ)..(D : ℝ), (A * ‖z‖) * x ^ (β + z.re - 1)) ≤ _
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.one_rpow]
    have hle : ((D : ℝ) ^ (β + z.re) - 1) / (β + z.re) ≤
        (D : ℝ) ^ (β + z.re) / (β + z.re) :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hk.le
    calc
      _ ≤ (A * ‖z‖) * ((D : ℝ) ^ (β + z.re) / (β + z.re)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hA (norm_nonneg _))
      _ = _ := by ring
  rw [hAbel]
  calc
    _ ≤ ‖f (D : ℝ) * partialSum coeff D‖ +
          ‖∫ x in Ioc 1 (D : ℝ), deriv f x * partialSum coeff x‖ :=
      norm_sub_le _ _
    _ ≤ A * (D : ℝ) ^ (β + z.re) +
          A * (‖z‖ / (β + z.re)) * (D : ℝ) ^ (β + z.re) :=
      add_le_add hboundary (hnorm.trans hmajor_bound)
    _ = _ := by ring

def moebiusCoefficient (n : ℕ) : ℂ := ArithmeticFunction.moebius n

/-- Simultaneous bound for the single Dirichlet polynomial and the square
that occur in the exact small-factor Möbius decomposition. -/
theorem moebius_two_factor_norm_le {A β : ℝ} (hA : 0 ≤ A) {z : ℂ}
    (hz : z ≠ 0) (hk : 0 < β + z.re)
    (hM : ∀ x : ℝ, 1 ≤ x → ‖partialSum moebiusCoefficient x‖ ≤ A * x ^ β)
    {D : ℕ} (hD : 1 ≤ D) (w : ℂ) :
    let B := A * (1 + ‖z‖ / (β + z.re)) * (D : ℝ) ^ (β + z.re)
    let M := truncated moebiusCoefficient D z
    ‖2 * M - w * M ^ 2‖ ≤ 2 * B + ‖w‖ * B ^ 2 := by
  dsimp only
  have hbound := truncated_norm_le moebiusCoefficient (by simp [moebiusCoefficient])
    hA hz hk hM hD
  calc
    _ ≤ ‖2 * truncated moebiusCoefficient D z‖ +
          ‖w * truncated moebiusCoefficient D z ^ 2‖ := norm_sub_le _ _
    _ = 2 * ‖truncated moebiusCoefficient D z‖ +
          ‖w‖ * ‖truncated moebiusCoefficient D z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]
      norm_num
    _ ≤ _ := by gcongr

run_cmd
  for theoremName in [``truncated_norm_le, ``moebius_two_factor_norm_le] do
    for axiomName in (← Lean.collectAxioms theoremName) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {theoremName}: {axiomName}"

end GammaMertensDirichlet
