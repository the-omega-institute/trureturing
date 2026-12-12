/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellOscillation
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellOscillation
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Signed equal-cell Cauchy phase field, its trace and self-adjointness. -/

import D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
import D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import D5.S3.Quantum.Analysis.TraceClass.Dilation
import D5.S3.Quantum.Analysis.TraceClass.Pairing

open ContinuousLinearMap MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

open D5.S3.Quantum.Analysis.Hankel

noncomputable section

theorem canonicalDensity_integrable {b : ℝ} (hb : 0 < b) : Integrable (density b) := by
  let g (x : ℝ) := exp (-x)
  have hi : IntegrableOn (fun x => g (x * b⁻¹)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_right_iff g 0 (inv_pos.mpr hb)).2
      (by simpa [g] using integrableOn_exp_neg_Ioi 0)
  have h := (integrable_indicator_iff measurableSet_Ioi).2 (hi.div_const b)
  have heq : density b = (Ioi 0).indicator (fun x => g (x * b⁻¹) / b) := by
    funext x
    by_cases hx : 0 < x
    · rw [density, ite_eq_left hx, indicator_of_mem (mem_Ioi.mpr hx)]
      simp only [g, ← div_eq_mul_inv, neg_div]
    · rw [density, ite_eq_right hx, indicator_of_notMem (fun hz => hx (mem_Ioi.mp hz))]
  rw [heq]
  exact h

private theorem integral_canonicalDensity_eq_one {b : ℝ} (hb : 0 < b) :
    (∫ t, density b t) = 1 := by
  have h := integral_density_exp_I hb 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, inv_one] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)

/-- The one-sided exponential alias weights are summable at every real phase,
including all representatives of the seam. -/
theorem aliasDensity_summable {P b : ℝ} (hP : 0 < P) (hb : 0 < b) (θ : ℝ) :
    Summable (fun j : ℤ => density b (θ + P * j)) := by
  let q := exp (-P / b)
  have hq0 : 0 < q := exp_pos _
  have hq1 : |q| < 1 := by
    dsimp [q]
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hP) hb
  have hpos : Summable (fun n : ℕ => density b (θ + P * n)) := by
    apply Summable.of_nonneg_of_le
      (f := fun n => (exp (-θ / b) / b) * q ^ n)
    · intro n
      unfold density
      split
      · positivity
      · exact le_rfl
    · intro n
      by_cases hx : 0 < θ + P * n
      · rw [density, ite_eq_left hx]
        dsimp [q]
        rw [← exp_nat_mul]
        have he : -(θ + P * n) / b = -θ / b + (n : ℝ) * (-P / b) := by ring
        rw [he, exp_add]
        ring_nf
        exact le_rfl
      · simp only [density, ite_eq_right hx]
        positivity
    · exact (summable_geometric_of_abs_lt_one hq1).mul_left _
  obtain ⟨N, hN⟩ := exists_nat_gt (θ / P)
  have hneg : Summable (fun n : ℕ => density b (θ + P * (Int.negSucc n : ℤ))) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
    have hn' : N ≤ n := Nat.le_of_not_gt (mt Finset.mem_range.mpr hn)
    rw [density, ite_eq_right]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    have hh := (div_lt_iff₀ hP).mp hN
    have hh' := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ n by exact_mod_cast hn') hP.le
    have hinc := mul_nonneg hP.le (show (0 : ℝ) ≤ 1 by norm_num)
    linarith
  convert (hpos.hasSum.int_rec hneg.hasSum).summable using 2 with j
  cases j <;> simp

/-- Positive-width Cauchy oscillation in the established finite cell. -/
def equalCellOscillation (b θ : ℝ) : TraceClass (Cell 1) :=
  let P := 2 * π
  P • (∑' j : ℤ, density b (θ + P * j) • unitCellProjection (θ + P * j)) -
    ∫ t, density b t • unitCellProjection t

private theorem pairing_rankOneTrace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (x y : H) :
    TraceClass.tracePairing A (rankOneTrace x y) = ⟪y, A x⟫_ℂ := by
  rw [TraceClass.tracePairing_apply]
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  rw [trace_eq_of_hilbertBasis _ b]
  change (∑' i, ⟪b i, (A * rankOne ℂ x y) (b i)⟫_ℂ) = _
  simp_rw [mul_apply_eq_comp, rankOne_apply, map_smul, inner_smul_right]
  exact b.tsum_inner_mul_inner y (A x)

theorem unitCellProjection_pairing (A : Cell 1 →L[ℂ] Cell 1) (t : ℝ) :
    TraceClass.tracePairing A (unitCellProjection t) =
      ⟪unitCellWave t, A (unitCellWave t)⟫_ℂ :=
  pairing_rankOneTrace A _ _

theorem unitCellProjection_trace (t : ℝ) :
    TraceClass.tracePairing 1 (unitCellProjection t) = 1 := by
  rw [unitCellProjection, pairing_rankOneTrace]
  change ⟪unitCellWave t, unitCellWave t⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K]
  simp [unitCellWave_norm]

/-- A bounded operator with a constant expectation in all the unit plane
waves pairs with the oscillation by that constant times the scalar trace imbalance. -/
theorem pairing_equalCellOscillation_eq {b : ℝ} (hb : 0 < b) (θ : ℝ)
    (A : Cell 1 →L[ℂ] Cell 1) (m : ℂ)
    (hm : ∀ t, TraceClass.tracePairing A (unitCellProjection t) = m) :
    TraceClass.tracePairing A (equalCellOscillation b θ) =
      ((aliasMass (2 * π) b θ : ℂ) - 1) * m := by
  let P : ℝ := 2 * π
  have hP : 0 < P := by dsimp [P]; positivity
  let Q := unitCellProjection
  let T := TraceClass.tracePairing A
  have he (x : ℝ) : 0 ≤ density b x := by
    unfold density
    split
    · positivity
    · exact le_rfl
  have hsum : Summable (fun j : ℤ => density b (θ + P * j) • Q (θ + P * j)) := by
    apply Summable.of_norm_bounded (aliasDensity_summable hP hb θ)
    intro j
    rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (he _)]
  have hint : Integrable (fun t => density b t • Q t) :=
    (canonicalDensity_integrable hb).smul_bdd 1 unitCellProjection_lipschitz.continuous.aestronglyMeasurable
      (ae_of_all _ fun t => (unitCellProjection_norm t).le)
  change T (P • (∑' j : ℤ, density b (θ + P * j) • Q (θ + P * j)) -
      ∫ t, density b t • Q t) = _
  rw [map_sub, ← T.integral_comp_comm hint, map_smul_of_tower, T.map_tsum hsum]
  simp_rw [map_smul_of_tower, show ∀ t, T (Q t) = m from hm, Complex.real_smul]
  rw [tsum_mul_right, integral_mul_const, integral_complex_ofReal, integral_canonicalDensity_eq_one hb,
    ← Complex.ofReal_tsum]
  simp only [Complex.ofReal_one, one_mul, ← mul_assoc, ← Complex.ofReal_mul, sub_mul]
  rfl

theorem trace_equalCellOscillation_eq {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    TraceClass.tracePairing 1 (equalCellOscillation b θ) = (aliasMass (2 * π) b θ : ℂ) - 1 := by
  simpa only [mul_one] using pairing_equalCellOscillation_eq hb θ 1 1 unitCellProjection_trace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def traceAdjoint : TraceClass K →L[ℝ] TraceClass K :=
  let L : TraceClass K →ₗ[ℝ] TraceClass K :=
    { toFun := fun T => TraceClass.ofOperator (star T.1) (isTraceClass_star T.2)
      map_add' := fun T S => Subtype.ext (star_add T.1 S.1)
      map_smul' := fun c T => Subtype.ext (by
        change star (c • T.1) = c • star T.1
        simp) }
  L.mkContinuous 1 (fun T => by
    rw [one_mul, TraceClass.norm_eq_traceNorm, TraceClass.norm_eq_traceNorm]
    exact (D5.S3.Quantum.Analysis.TraceClass.Dilation.traceNorm_star_eq T.2).le)

private theorem traceAdjoint_fixed {T : TraceClass K} (hT : IsSelfAdjoint T.1) :
    traceAdjoint T = T := Subtype.ext hT.star_eq

private theorem unitCellProjection_selfAdjoint (t : ℝ) : IsSelfAdjoint (unitCellProjection t).1 := by
  apply isSelfAdjoint_iff.mpr
  change star (rankOne ℂ (unitCellWave t) (unitCellWave t)) =
    rankOne ℂ (unitCellWave t) (unitCellWave t)
  rw [star_eq_adjoint, adjoint_rankOne]

/-- The phase field consists of self-adjoint trace-class operators at every phase. -/
theorem equalCellOscillation_selfAdjoint {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    IsSelfAdjoint (equalCellOscillation b θ).1 := by
  let P := 2 * π
  have hP : 0 < P := by dsimp [P]; positivity
  let Q := unitCellProjection
  have hs : Summable (fun j : ℤ => density b (θ + P * j) • Q (θ + P * j)) := by
    apply Summable.of_norm_bounded (aliasDensity_summable hP hb θ)
    intro j
    have hx : 0 ≤ density b (θ + P * j) := by
      unfold density
      split
      · positivity
      · exact le_rfl
    rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hx]
  have hi : Integrable (fun t => density b t • Q t) :=
    (canonicalDensity_integrable hb).smul_bdd 1 unitCellProjection_lipschitz.continuous.aestronglyMeasurable
      (ae_of_all _ fun t => (unitCellProjection_norm t).le)
  have hfix (t : ℝ) : traceAdjoint (Q t) = Q t :=
    traceAdjoint_fixed (unitCellProjection_selfAdjoint t)
  have hself : traceAdjoint (equalCellOscillation b θ) = equalCellOscillation b θ := by
    unfold equalCellOscillation
    rw [map_sub, map_smul, traceAdjoint.map_tsum hs, ← traceAdjoint.integral_comp_comm hi]
    simp_rw [map_smul, hfix]
    rfl
  exact isSelfAdjoint_iff.mpr (congrArg Subtype.val hself)

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
