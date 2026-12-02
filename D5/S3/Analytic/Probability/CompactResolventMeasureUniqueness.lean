/- GID: D5/S3/Analytic/Probability/CompactResolventMeasureUniqueness
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/CompactResolventMeasureUniqueness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite measures on the unit interval are determined by local resolvent integrals. -/

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.DenselyOrdered

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace CompactResolventMeasureUniqueness

noncomputable section

private def remainder (n : ℕ) (t : ℝ) (x : unitInterval) : ℝ :=
  (x : ℝ) ^ n / (1 + t * (x : ℝ))

private theorem denominator_pos {t : ℝ} (ht : 0 ≤ t) (x : unitInterval) :
    0 < 1 + t * (x : ℝ) :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht x.property.1)

-- After the first n terms, the finite geometric expansion has tail (-t)^n times this remainder.
private theorem geometric_step (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : unitInterval) :
    (x : ℝ) ^ n - remainder n t x = t * remainder (n + 1) t x := by
  have hden := (denominator_pos ht x).ne'
  unfold remainder
  rw [pow_succ]
  field_simp [hden] <;> ring

private theorem remainder_norm_le_one (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : unitInterval) :
    ‖remainder n t x‖ ≤ 1 := by
  have hden : 1 ≤ 1 + t * (x : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg ht x.property.1)
  have hpow : 0 ≤ (x : ℝ) ^ n := pow_nonneg x.property.1 n
  unfold remainder
  rw [Real.norm_of_nonneg (div_nonneg hpow (denominator_pos ht x).le)]
  exact (div_le_self hpow hden).trans (pow_le_one₀ x.property.1 x.property.2)

private theorem integrable_of_continuous (μ : Measure unitInterval) [IsFiniteMeasure μ]
    {f : unitInterval → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integrable_monomial (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (n : ℕ) : Integrable (fun x : unitInterval => (x : ℝ) ^ n) μ :=
  integrable_of_continuous μ (continuous_subtype_val.pow n)

private theorem integrable_remainder (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : Integrable (remainder n t) μ := by
  apply integrable_of_continuous μ
  unfold remainder
  have hcoord : Continuous (fun x : unitInterval => (x : ℝ)) := continuous_subtype_val
  exact (hcoord.pow n).div (continuous_const.add (continuous_const.mul hcoord))
    (fun x => (denominator_pos ht x).ne')

private theorem integral_geometric_step (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : unitInterval, (x : ℝ) ^ n ∂μ) - (∫ x, remainder n t x ∂μ) =
      t * (∫ x, remainder (n + 1) t x ∂μ) := by
  calc
    _ = ∫ x : unitInterval, ((x : ℝ) ^ n - remainder n t x) ∂μ :=
      (integral_sub (integrable_monomial μ n) (integrable_remainder μ n ht)).symm
    _ = ∫ x, t * remainder (n + 1) t x ∂μ :=
      integral_congr_ae (ae_of_all μ (geometric_step n ht))
    _ = _ := integral_const_mul t _

private theorem tendsto_remainder_integral (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (n : ℕ) :
    Tendsto (fun t : ℝ => ∫ x, remainder n t x ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : unitInterval, (x : ℝ) ^ n ∂μ)) := by
  apply tendsto_sub_nhds_zero_iff.1
  refine squeeze_zero_norm' (a := fun t : ℝ => t * μ.real univ) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hbound : ‖∫ x : unitInterval, (remainder n t x - (x : ℝ) ^ n) ∂μ‖ ≤
        t * μ.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all μ fun x => ?_)
      rw [norm_sub_rev, geometric_step n ht.le x, norm_mul, Real.norm_of_nonneg ht.le]
      exact mul_le_of_le_one_right ht.le (remainder_norm_le_one (n + 1) ht.le x)
    simpa only [integral_sub (integrable_remainder μ n ht.le) (integrable_monomial μ n)]
      using hbound
  · simpa only [zero_mul] using
      ((continuous_mul_const (μ.real univ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private theorem moments_eq (μ ν : Measure unitInterval) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Ioo (0 : ℝ) ε,
      (∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂μ) =
        ∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂ν) :
    ∀ n : ℕ, (∫ x : unitInterval, (x : ℝ) ^ n ∂μ) =
      ∫ x : unitInterval, (x : ℝ) ^ n ∂ν := by
  have moment_of_remainder_eq (n : ℕ)
      (hr : ∀ t ∈ Ioo (0 : ℝ) ε,
        (∫ x, remainder n t x ∂μ) = ∫ x, remainder n t x ∂ν) :
      (∫ x : unitInterval, (x : ℝ) ^ n ∂μ) =
        ∫ x : unitInterval, (x : ℝ) ^ n ∂ν := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_remainder_integral μ n)
      (tendsto_remainder_integral ν n) ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht using hr t ht
  have remainders_eq (n : ℕ) : ∀ t ∈ Ioo (0 : ℝ) ε,
      (∫ x, remainder n t x ∂μ) = ∫ x, remainder n t x ∂ν := by
    induction n with
    | zero =>
      intro t ht
      simpa only [remainder, pow_zero, one_div] using h t ht
    | succ n ih =>
      intro t ht
      have hm := moment_of_remainder_eq n ih
      apply mul_left_cancel₀ ht.1.ne'
      rw [← integral_geometric_step μ n ht.1.le, ← integral_geometric_step ν n ht.1.le,
        hm, ih t ht]
  exact fun n => moment_of_remainder_eq n (remainders_eq n)

private theorem integral_polynomial_eq (μ ν : Measure unitInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x : unitInterval, (x : ℝ) ^ n ∂μ) =
      ∫ x : unitInterval, (x : ℝ) ^ n ∂ν)
    (p : ℝ[X]) :
    (∫ x : unitInterval, p.eval (x : ℝ) ∂μ) = ∫ x : unitInterval, p.eval (x : ℝ) ∂ν := by
  have integrable_eval (σ : Measure unitInterval) [IsFiniteMeasure σ] (q : ℝ[X]) :
      Integrable (fun x : unitInterval => q.eval (x : ℝ)) σ :=
    integrable_of_continuous σ (q.toContinuousMapOn unitInterval).continuous
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, integral_add (integrable_eval μ p) (integrable_eval μ q),
      integral_add (integrable_eval ν p) (integrable_eval ν q), hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, integral_const_mul, h n]

private theorem continuous_integral_on_unitInterval (μ : Measure unitInterval)
    [IsFiniteMeasure μ] : Continuous (fun f : C(unitInterval, ℝ) => ∫ x, f x ∂μ) := by
  have hLipschitz : LipschitzWith (measureUnivNNReal μ)
      (fun f : C(unitInterval, ℝ) => ∫ x, f x ∂μ) := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    have hmass : (measureUnivNNReal μ : ℝ) = μ.real univ :=
      ENNReal.coe_toNNReal_eq_toReal (μ univ)
    simp only [dist_eq_norm, hmass]
    rw [← integral_sub (integrable_of_continuous μ f.continuous)
      (integrable_of_continuous μ g.continuous), mul_comm (μ.real univ)]
    refine norm_integral_le_of_norm_le_const (ae_of_all μ fun x => ?_)
    simpa only [ContinuousMap.sub_apply] using (f - g).norm_coe_le_norm x
  exact hLipschitz.continuous

/-- The real resolvent integrals on any interval `(0, ε)` with `ε > 0` determine a
finite Borel measure on `[0, 1]`, including its total mass. -/
theorem eq_of_unitInterval_resolvent_integrals (μ ν : Measure unitInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Ioo (0 : ℝ) ε,
      (∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂μ) =
        ∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂ν) :
    μ = ν := by
  have hm := moments_eq μ ν hε h
  have hd : Dense (polynomialFunctions unitInterval : Set C(unitInterval, ℝ)) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
      polynomialFunctions.topologicalClosure] <;> rfl
  have hpoly : Set.EqOn (fun f : C(unitInterval, ℝ) => ∫ x, f x ∂μ)
      (fun f : C(unitInterval, ℝ) => ∫ x, f x ∂ν)
      (polynomialFunctions unitInterval : Set C(unitInterval, ℝ)) := by
    intro f hf
    rw [polynomialFunctions_coe] at hf
    obtain ⟨p, rfl⟩ := hf
    exact integral_polynomial_eq μ ν hm p
  have hall := Continuous.ext_on hd (continuous_integral_on_unitInterval μ)
    (continuous_integral_on_unitInterval ν) hpoly
  letI : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  letI : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  refine Measure.ext_of_integral_eq_on_compactlySupported (μ := μ) (ν := ν) ?_
  intro f
  simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
    congrFun hall f.toContinuousMap

end

end CompactResolventMeasureUniqueness
