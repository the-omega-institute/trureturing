/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/FejerKernel
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized positive Fejér density and its finite Fourier expansion. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerLagSum

private theorem band {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℤ → G) :
    (∑ j ∈ Finset.range (M+1), f ((M+1:ℕ)-((j:ℕ):ℤ))) =
      ∑ j ∈ Finset.range (M+1), f ((j:ℤ)+1) := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  have h : j ≤ M := by simpa using hj
  have h' : ((M + 1) - 1) = M := by omega
  rw [h', Nat.cast_sub h]
  push_cast
  omega

/-- Counting equal signed differences in a square gives the triangular
multiplicities of the Fejér coefficients. -/
theorem sum_lags {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℤ → G) :
    (∑ i ∈ Finset.range (M+1), ∑ j ∈ Finset.range (M+1), f ((i:ℤ)-j)) =
      (M+1) • f 0 +
        ∑ k ∈ Finset.range M, (M-k) • (f ((k:ℤ)+1) + f (-((k:ℤ)+1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show M+1+1 = (M+1)+1 by rfl]
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ
      (f:=fun j : ℕ => f ((_:ℤ)-j)) (n:=M+1)]
    simp only [Finset.sum_add_distrib, sub_self]
    rw [ih]
    have positive : (∑ j ∈ Finset.range (M+1), f ((M+1:ℕ)-((j:ℕ):ℤ))) =
      ∑ j ∈ Finset.range (M+1), f ((j:ℤ)+1) := band M f
    have negative : (∑ j ∈ Finset.range (M+1), f ((j:ℤ)-(M+1:ℕ))) =
      ∑ j ∈ Finset.range (M+1), f (-((j:ℤ)+1)) := by
      simpa only [neg_sub] using band M (fun k => f (-k))
    rw [positive, negative]
    simp_rw [Finset.sum_range_succ (n:=M)]
    have coeff (k : ℕ) (hk : k ∈ Finset.range M) : M + 1 - k = (M - k)+1 := by
      simp only [Finset.mem_range] at hk
      omega
    have increase :
        (∑ k ∈ Finset.range M, (M+1-k) • (f ((k:ℤ)+1) + f (-((k:ℤ)+1)))) =
          (∑ k ∈ Finset.range M, (M-k) • (f ((k:ℤ)+1) + f (-((k:ℤ)+1)))) +
          (∑ k ∈ Finset.range M, f ((k:ℤ)+1)) +
          ∑ k ∈ Finset.range M, f (-((k:ℤ)+1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [coeff k hk, add_nsmul, one_nsmul]
      ac_rfl
    rw [increase]
    simp only [Nat.add_sub_cancel_left, one_nsmul]
    simp only [add_nsmul, one_nsmul]
    ac_rfl

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerLagSum

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerKernel

open Complex D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier
open MeasureTheory

/-- The finite Fejér density on the half-angle circle. -/
noncomputable def density (M : ℕ) (u : ℝ) : ℝ :=
  ‖∑ k ∈ Finset.range (M+1), D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (2*k)‖ ^ 2 / (M+1)

theorem density_nonnegative (M : ℕ) (u : ℝ) : 0 ≤ density M u := by
  unfold density
  positivity

private theorem conj_wave (u a : ℝ) :
    (starRingEnd ℂ) (D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u a) = D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (-a) := by
  unfold D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave
  rw [← Complex.exp_conj]
  simp

private theorem wave_product (u a b : ℝ) :
    D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u a * D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u b =
      D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (a+b) := by
  simp only [D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
    ← mul_add]

private theorem integral_wave_period (k : ℤ) :
    (∫ u in (0:ℝ)..Real.pi, D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (2*(k:ℝ))) =
      if k=0 then (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave, intervalIntegral.integral_const]
  · rw [ite_eq_right hk]
    have c0 : (2*(k:ℂ)*Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hk)) Complex.I_ne_zero
    have formula (u : ℝ) : D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (2*(k:ℝ)) =
        Complex.exp ((2*(k:ℂ)*Complex.I)*(u:ℂ)) := by
      unfold D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave
      congr 1
      push_cast
      ring
    simp_rw [formula]
    rw [integral_exp_mul_complex c0]
    have exponent : 2*(k:ℂ)*Complex.I*(Real.pi:ℂ) = (k:ℂ)*(2*Real.pi*Complex.I) := by
      ring
    rw [exponent, Complex.exp_int_mul_two_pi_mul_I]
    simp

private theorem density_sum (M : ℕ) (u : ℝ) :
      (density M u : ℂ) = (∑ i ∈ Finset.range (M+1), ∑ j ∈ Finset.range (M+1),
        D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (2*((i:ℤ)-(j:ℤ):ℤ))) / (M+1) := by
  unfold density
  push_cast
  congr 1
  rw [← Complex.ofReal_pow]
  rw [show ∀ z : ℂ, (↑(‖z‖^2) : ℂ) = z * (starRingEnd ℂ) z by
    intro z
    rw [Complex.sq_norm, Complex.mul_conj]]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [conj_wave, wave_product]
  congr 1
  ring

/-- The Fejér density integrates to the period, so division by π gives unit mass. -/
theorem integral_density (M : ℕ) : (∫ u in (0:ℝ)..Real.pi, density M u) = Real.pi := by
  have continuous_wave (k : ℤ) :
      Continuous (fun u : ℝ => D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (2*(k:ℝ))) := by
    unfold D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave
    fun_prop
  have complex_identity : (∫ u in (0:ℝ)..Real.pi, (density M u : ℂ)) = (Real.pi : ℂ) := by
    simp_rw [density_sum]
    rw [intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finsetSum (fun i _ => by
      have h := continuous_finsetSum (Finset.range (M+1)) (fun j _ =>
        continuous_wave ((i:ℤ)-(j:ℤ)))
      exact h.intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_wave _).intervalIntegrable _ _), integral_wave_period]
    simp only [sub_eq_zero, Nat.cast_inj, Finset.sum_ite_eq]
    have total : (∑ x ∈ Finset.range (M + 1),
      if x ∈ Finset.range (M+1) then (Real.pi : ℂ) else 0) =
        (M+1:ℂ) * (Real.pi:ℂ) := by
      rw [Finset.sum_congr rfl (fun x hx => ite_eq_left hx)]
      simp
    rw [show (∑ x ∈ Finset.range (M + 1), if x ∈ Finset.range (M+1) then (Real.pi : ℂ) else 0) =
      (M+1:ℂ) * (Real.pi:ℂ) from total]
    field_simp
  rw [intervalIntegral.integral_ofReal] at complex_identity
  exact_mod_cast complex_identity

/-- The nonnegative kernel has exactly the triangular signed Fourier multipliers. -/
theorem density_fourier (M : ℕ) (u : ℝ) :
    (density M u : ℂ) = 1 + ∑ k ∈ Finset.range M,
      (D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights.multiplier M (k+1) : ℂ) *
        (D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (2*(k+1)) + D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (-(2*(k+1)))) := by
  rw [density_sum, D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerLagSum.sum_lags M (fun lag => D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave u (2*(lag:ℝ))),
    add_div, Finset.sum_div]
  have count : (M:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero M)
  simp only [Int.cast_zero, mul_zero, D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave, Complex.ofReal_zero,
    Complex.exp_zero, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, div_self count]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h : k < M := Finset.mem_range.1 hk
  have subtract : (↑(M-k) : ℂ) = (M:ℂ)-k := by exact_mod_cast Nat.cast_sub h.le
  unfold D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights.multiplier
  rw [ite_eq_left (show k+1≤M by omega), subtract]
  push_cast
  have q : (↑M : ℂ) + 1 ≠ 0 := count
  field_simp
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerKernel
