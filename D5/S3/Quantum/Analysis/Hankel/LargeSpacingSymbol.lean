/- GID: D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Large-spacing limits for the Hankel trace-norm phase average. -/

import D5.S3.Quantum.Analysis.Hankel.AdjacentError
import D5.S3.Quantum.Analysis.Hankel.RightTailInertia
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Large-spacing limits for the Hankel trace-norm phase average. -/

section

open Real

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

theorem originalOperator_traceNorm_bounds :
    1 / 16 < traceNorm (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) ∧
      traceNorm (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) ≤ 1 / (8 * sqrt 2) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  constructor
  · obtain ⟨w, b, eigval, heig, hneg, hsum, he⟩ :=
      large_spacing_trace_expression_of_negative_spectrum
    obtain ⟨i, hi⟩ := hneg.nonempty
    have hterm : 0 < |eigval i| := abs_pos.mpr (ne_of_lt hi)
    have hspos : 0 < ∑' j : {j // eigval j < 0}, |eigval j.val| :=
      hterm.trans_le (hsum.le_tsum ⟨i, hi⟩ (fun j _ => abs_nonneg _))
    nlinarith [mul_pos (show 0 < 16 * π ^ 2 by positivity) hspos]
  · let f (q : ℕ) := shiftSummandTrace 0 (rate_pos q)
    let g (q : ℕ) : ℝ := (1 / rate q ^ 2) / sqrt 2
    have hg (q : ℕ) : ‖f q‖ ≤ g q := by
      convert shiftSummandTrace_norm_le 0 le_rfl (rate_pos q) using 1
      simp [g, div_eq_mul_inv, mul_comm, mul_left_comm]
    have hgs : Summable g := by
      convert summable_hankel_tail_trace_majorant 0 le_rfl using 1
      ext q
      simp [g, rate, div_eq_mul_inv, mul_comm]
    have hf := Summable.of_norm_bounded hgs hg
    have hn : Summable (fun q => ‖f q‖) :=
      hgs.of_nonneg_of_le (fun _ => norm_nonneg _) hg
    let c : ℂ := (1 / (4 * π ^ 2) : ℝ)
    let T : TraceClass H := c • ∑' q, f q
    have hT : T.1 = shiftedOperator 0 := by
      change QuantumLogEnergy.operatorCLM T = _
      rw [show T = c • ∑' q, f q from rfl, map_smul, QuantumLogEnergy.operatorCLM.map_tsum hf]
      rfl
    have hnorm : traceNorm (shiftedOperator 0) (shiftedOperator_isTraceClass 0 le_rfl) =
        ‖T‖ := by
      rw [TraceClass.norm_eq_traceNorm]
      congr 1
      exact hT.symm
    have hmajor : (∑' q, g q) = (π ^ 2 / 2) / sqrt 2 := by
      unfold g
      rw [tsum_div_const, half_rate_inverse_square_sum]
    have hcn : ‖c‖ = 1 / (4 * π ^ 2) := by
      unfold c
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm, show T = c • ∑' q, f q from rfl, norm_smul, hcn]
    calc
      _ ≤ (1 / (4 * π ^ 2)) * ∑' q, g q :=
        mul_le_mul_of_nonneg_left
          ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hg hgs)) (by positivity)
      _ = _ := by
        rw [hmajor]
        field_simp [Real.pi_ne_zero, (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'] <;> norm_num

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Filter Real Set
open D5.S3.Quantum.Analysis.Hankel
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def continuousKernel (s : ℝ) : ℝ :=
  if s = 0 then 1 / (4 * π ^ 2) else kernel s

@[simp] theorem continuousKernel_zero : continuousKernel 0 = 1 / (4 * π ^ 2) := by
  simp [continuousKernel]

theorem continuousKernel_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    continuousKernel s = kernel s :=
  ite_eq_right hs

theorem continuousKernel_continuousAt_zero : ContinuousAt continuousKernel 0 := by
  rw [continuousAt_iff_punctured_nhds, continuousKernel_zero]
  have hlinear : HasDerivAt (fun s : ℝ => s / 2) (1/2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
  have hderiv : HasDerivAt (fun s : ℝ => sinh (s / 2)) (1/2) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_sinh ((0 : ℝ) / 2)).comp 0 hlinear
  have hslope : Tendsto (fun s : ℝ => sinh (s / 2) / s) (𝓝[≠] 0) (𝓝 (1/2)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero
  have hden := tendsto_const_nhds (x := 8 * π ^ 2) |>.mul hslope
  have hne : (8 * π ^ 2) * (1 / 2) ≠ 0 := by positivity
  have hinv := hden.inv₀ hne
  have hlim : ((8 * π ^ 2) * (1 / 2))⁻¹ = 1 / (4 * π ^ 2) := by
    rw [← one_div]
    ring_nf
  rw [hlim] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs₀ : s ≠ 0 := hs
  rw [continuousKernel_of_ne_zero hs₀, kernel]
  by_cases hsh : sinh (s / 2) = 0
  · simp [hsh]
  have hp : π ≠ 0 := pi_pos.ne'
  field_simp

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Filter Real MeasureTheory
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def phaseMean (ell : ℝ) (he : 1 ≤ ell) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * π), ‖finiteCellSymbol ell he θ‖) / (2 * π)

private def phaseErrorConstant : ℝ :=
  4 * (distantCellDecayConstant + cellDecayConstant)

theorem finiteCellSymbol_uniform_Hankel_error (ell : ℝ) (he : 1 ≤ ell) (θ : ℝ) :
    |‖finiteCellSymbol ell he θ‖ - 2 * ‖zeroShiftTrace‖| ≤
      phaseErrorConstant * (1 + ell / 2) * exp (-ell / 4) := by
  have hscale (r ell : ℝ) (hr : 1/2 ≤ r) (he : 1 ≤ ell) (h : ell = 2*r) :
      |‖finiteCellSymbol ell he θ‖ - 2 * ‖zeroShiftTrace‖| ≤
        phaseErrorConstant * (1 + r) * exp (-r / 2) := by
    subst ell
    exact phaseSymbol_uniform_Hankel_error r hr θ
  simpa only [show -(ell / 2) / 2 = -ell / 4 by ring] using
    hscale (ell / 2) ell (by linarith) he (by ring)

theorem phaseMean_Hankel_error (ell : ℝ) (he : 1 ≤ ell) :
    |phaseMean ell he - 2 * ‖zeroShiftTrace‖| ≤
      phaseErrorConstant * (1 + ell / 2) * exp (-ell / 4) := by
  let f : ℝ → ℝ := fun θ => ‖finiteCellSymbol ell he θ‖
  let target : ℝ := 2 * ‖zeroShiftTrace‖
  let err : ℝ := phaseErrorConstant * (1 + ell / 2) * exp (-ell / 4)
  have hden : 0 < 2 * π := by positivity
  have hpoint (θ : ℝ) : ‖f θ - target‖ ≤ err := by
    simpa only [Real.norm_eq_abs] using finiteCellSymbol_uniform_Hankel_error ell he θ
  have hcont : Continuous f := (finiteCellSymbol_continuous ell he).norm
  have hb : ‖∫ θ in (0 : ℝ)..(2 * π), f θ - target‖ ≤ err * (2 * π) := by
    simpa [abs_of_pos hden] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 2 * π) (f := fun θ => f θ - target) fun θ _ => hpoint θ)
  have hid : (∫ θ in (0 : ℝ)..(2 * π), f θ - target) =
      (∫ θ in (0 : ℝ)..(2 * π), f θ) - (2 * π) * target := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [smul_eq_mul]
  change |(∫ θ in (0 : ℝ)..(2 * π), f θ) / (2 * π) - target| ≤ err
  have hsub : (∫ θ in (0 : ℝ)..(2 * π), f θ) / (2 * π) - target =
      ((∫ θ in (0 : ℝ)..(2 * π), f θ) - (2 * π) * target) / (2 * π) := by
    field_simp
  rw [hsub, ← hid, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  simpa only [Real.norm_eq_abs] using hb

def normalizedCellDisturbance (ell : ℝ) : ℝ :=
  if he : 1 ≤ ell then phaseMean ell he / (ell * continuousKernel 0) else 0

theorem spacing_mul_normalizedCellDisturbance (ell : ℝ) (he : 1 ≤ ell) :
    ell * normalizedCellDisturbance ell = phaseMean ell he / continuousKernel 0 := by
  rw [normalizedCellDisturbance, dite_eq_left he]
  have hn : ell ≠ 0 := by linarith
  rw [continuousKernel_zero]
  have h₀ : (1 / (4 * π ^ 2) : ℝ) ≠ 0 := by positivity
  field_simp

private theorem phaseError_tendsto_zero :
    Tendsto (fun ell : ℝ => phaseErrorConstant * (1 + ell / 2) * exp (-ell / 4))
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun ell : ℝ => ell / 4) atTop atTop := by
    refine (tendsto_atTop.2 fun b => (eventually_ge_atTop (4 * b)).mono ?_)
    intro ell h
    change b ≤ ell / 4
    linarith
  have h₀ := tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  have h₁ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv
  have h := tendsto_const_nhds (x := phaseErrorConstant) |>.mul
    (h₀.add ((tendsto_const_nhds (x := (2 : ℝ))).mul h₁))
  simp only [Function.comp_apply, pow_one, mul_zero, add_zero] at h
  refine h.congr fun ell => ?_
  rw [show -ell / 4 = -(ell / 4) by ring]
  ring

theorem normalizedCellDisturbance_large_spacing :
    Tendsto (fun ell : ℝ => ell * normalizedCellDisturbance ell)
      atTop (𝓝 (8 * π ^ 2 * ‖zeroShiftTrace‖)) := by
  have h₀ : 0 < continuousKernel 0 := by rw [continuousKernel_zero]; positivity
  have ht : 2 * ‖zeroShiftTrace‖ / continuousKernel 0 = 8 * π ^ 2 * ‖zeroShiftTrace‖ := by
    rw [continuousKernel_zero, div_div_eq_mul_div, div_one]
    ring
  rw [← ht, tendsto_iff_dist_tendsto_zero]
  have he := phaseError_tendsto_zero.div_const (continuousKernel 0)
  simp only [zero_div] at he
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ell hell
  rw [spacing_mul_normalizedCellDisturbance ell hell, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos h₀]
  exact div_le_div_of_nonneg_right (phaseMean_Hankel_error ell hell) h₀.le

end
end D5.S3.Quantum.Analysis.Hankel

end
