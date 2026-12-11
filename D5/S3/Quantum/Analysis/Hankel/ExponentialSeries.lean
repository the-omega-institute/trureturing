/- GID: D5/S3/Quantum/Analysis/Hankel/ExponentialSeries
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exponential profiles and the compact Hankel series on the right half-line. -/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! The rank-one operator series on complex Lebesgue square-integrable functions. -/

section

namespace D5.S3.Quantum.Analysis.Hankel

open MeasureTheory Real Set

private theorem hankel_exp_norm_sq_integral {α : ℝ} (hα : 0 < α) :
    (∫ x : ℝ in Ioi 0, exp (-(α*x)) ^ 2) = 1 / (2*α) := by
  have pointwise : ∀ x : ℝ, exp (-(α*x)) ^ 2 = exp ((-(2*α))*x) := by
    intro x
    rw [pow_two, ← exp_add]
    congr 1
    ring
  simp_rw [pointwise]
  rw [integral_exp_mul_Ioi (a := -(2*α)) (by linarith : -(2*α) < 0) 0]
  simp [div_eq_mul_inv]

private theorem hankel_linear_exp_norm_sq_integral {α : ℝ} (hα : 0 < α) :
    (∫ x : ℝ in Ioi 0, (x * exp (-(α*x))) ^ 2) = 1 / (4*α^3) := by
  have first :
      (∫ x : ℝ in Ioi 0, (x * exp (-(α*x))) ^ 2) =
        ∫ x : ℝ in Ioi 0, x ^ ((3 : ℝ)-1) * exp (-(2*α*x)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change (x * exp (-(α*x))) ^ 2 = x ^ ((3 : ℝ)-1) * exp (-(2*α*x))
    rw [mul_pow, show (3 : ℝ) - 1 = 2 by norm_num, rpow_two]
    congr 1
    rw [pow_two, ← exp_add]
    congr 1
    ring
  have gammaThree : Gamma (3 : ℝ) = 2 := by
    norm_num [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [first, integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 2*α) (by norm_num) (by positivity)]
  rw [gammaThree, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
  field_simp
  ring

end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

noncomputable section

namespace D5.S3.Quantum.Analysis.Hankel

abbrev μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
abbrev H := Lp ℂ 2 μ

def expProfile (α x : ℝ) : ℂ := (exp (-(α*x)) : ℝ)
def linearExpProfile (α x : ℝ) : ℂ := (x * exp (-(α*x)) : ℝ)

private theorem expProfile_measure (α : ℝ) :
    AEStronglyMeasurable (expProfile α) μ := by
  apply Continuous.aestronglyMeasurable
  unfold expProfile
  fun_prop

private theorem linearExpProfile_measure (α : ℝ) :
    AEStronglyMeasurable (linearExpProfile α) μ := by
  apply Continuous.aestronglyMeasurable
  unfold linearExpProfile
  fun_prop

theorem expProfile_mem {α : ℝ} (hα : 0 < α) : MemLp (expProfile α) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (expProfile_measure α)).mpr
  apply Integrable.of_integral_ne_zero
  have integral_eq := hankel_exp_norm_sq_integral hα
  change (∫ x : ℝ in Ioi 0, ‖expProfile α x‖ ^ 2) ≠ 0
  simp only [expProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_eq]
  positivity

theorem linearExpProfile_mem {α : ℝ} (hα : 0 < α) :
    MemLp (linearExpProfile α) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (linearExpProfile_measure α)).mpr
  apply Integrable.of_integral_ne_zero
  have integral_eq := hankel_linear_exp_norm_sq_integral hα
  change (∫ x : ℝ in Ioi 0, ‖linearExpProfile α x‖ ^ 2) ≠ 0
  simp only [linearExpProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_eq]
  positivity

def expVector {α : ℝ} (hα : 0 < α) : H :=
  (expProfile_mem hα).toLp (expProfile α)

def linearExpVector {α : ℝ} (hα : 0 < α) : H :=
  (linearExpProfile_mem hα).toLp (linearExpProfile α)

private theorem norm_sq_integral {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have congruence :
      (∫ x, ⟪hf.toLp f x, hf.toLp f x⟫_ℂ ∂μ) =
        ∫ x, (‖f x‖ ^ 2 : ℝ) ∂μ := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [congruence]
  rfl

theorem expVector_norm_sq {α : ℝ} (hα : 0 < α) :
    ‖expVector hα‖ ^ 2 = 1 / (2*α) := by
  rw [expVector, norm_sq_integral (expProfile_mem hα)]
  simp only [expProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hankel_exp_norm_sq_integral hα

theorem linearExpVector_norm_sq {α : ℝ} (hα : 0 < α) :
    ‖linearExpVector hα‖ ^ 2 = 1 / (4*α^3) := by
  rw [linearExpVector, norm_sq_integral (linearExpProfile_mem hα)]
  simp only [linearExpProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hankel_linear_exp_norm_sq_integral hα

end D5.S3.Quantum.Analysis.Hankel

end
end

section

namespace D5.S3.Quantum.Analysis.Hankel

open Real

private theorem hankel_tail_trace_majorant (R : ℝ) (hR : 0 ≤ R) (α : ℝ) (hα : 0 < α) :
    exp (-(2 * R * α)) * (R / α + 1 / (sqrt 2 * α ^ 2)) ≤
      (1 / 2 + 1 / sqrt 2) / α ^ 2 := by
  let t := 2 * R * α
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have decay : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have linear : t * exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (exp_pos t)).mpr (by linarith [Real.add_one_le_exp t])
  have sqrtPositive : 0 < sqrt (2 : ℝ) := by positivity
  have first : exp (-t) * (R / α) ≤ 1 / (2 * α ^ 2) := by
    apply (le_div_iff₀ (show 0 < 2 * α ^ 2 by positivity)).2
    calc
      exp (-t) * (R / α) * (2 * α ^ 2) = t * exp (-t) := by
        dsimp [t]
        field_simp
      _ ≤ 1 := linear
  have second : exp (-t) * (1 / (sqrt 2 * α ^ 2)) ≤ 1 / (sqrt 2 * α ^ 2) := by
    simpa using mul_le_mul_of_nonneg_right decay (show 0 ≤ 1 / (sqrt 2 * α ^ 2) by positivity)
  change exp (-t) * _ ≤ _
  rw [mul_add]
  calc
    _ ≤ 1 / (2 * α ^ 2) + 1 / (sqrt 2 * α ^ 2) := add_le_add first second
    _ = _ := by field_simp

theorem summable_hankel_tail_trace_majorant (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun q : ℕ =>
      exp (-(2 * R * ((q : ℝ) + 1 / 2))) *
        (R / ((q : ℝ) + 1 / 2) + 1 / (sqrt 2 * ((q : ℝ) + 1 / 2) ^ 2))) := by
  let C : ℝ := 1 / 2 + 1 / sqrt 2
  have posC : 0 ≤ C := by dsimp [C]; positivity
  have reciprocal : Summable (fun q : ℕ => 1 / ((q : ℝ) + 1) ^ 2) := by
    have base := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 base
  refine Summable.of_nonneg_of_le (fun q => by positivity) ?_ (reciprocal.mul_left (4 * C))
  intro q
  let α : ℝ := (q : ℝ) + 1 / 2
  have hα : 0 < α := by dsimp [α]; positivity
  have αbound : (q : ℝ) + 1 ≤ 2 * α := by
    dsimp [α]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have sqBound : ((q : ℝ) + 1) ^ 2 ≤ 4 * α ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * α - ((q : ℝ) + 1) by linarith)
      (show 0 ≤ 2 * α + ((q : ℝ) + 1) by positivity)]
  calc
    _ ≤ C / α ^ 2 := hankel_tail_trace_majorant R hR α hα
    _ ≤ _ := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ (sq_pos_of_pos hα) (by positivity)).2
      calc
        C * ((q : ℝ) + 1) ^ 2 ≤ C * (4 * α ^ 2) := mul_le_mul_of_nonneg_left sqBound posC
        _ = 4 * C * α ^ 2 := by ring

end D5.S3.Quantum.Analysis.Hankel

end

section

open Real InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel

noncomputable section

def shiftSummand (R : ℝ) {α : ℝ} (hα : 0 < α) : H →L[ℂ] H :=
  (↑(exp (-(2 * R * α))) : ℂ) •
    ((↑(2 * R) : ℂ) • rankOne ℂ (expVector hα) (expVector hα) +
      rankOne ℂ (linearExpVector hα) (expVector hα) +
      rankOne ℂ (expVector hα) (linearExpVector hα))

theorem twice_expVector_norm_mul_linearExpVector_norm {α : ℝ} (hα : 0 < α) :
    2 * ‖expVector hα‖ * ‖linearExpVector hα‖ = 1 / (sqrt 2 * α ^ 2) := by
  have sqrtPos : 0 < sqrt (2 : ℝ) := by positivity
  have sq2 : (sqrt (2 : ℝ)) ^ 2 = 2 := sq_sqrt (by norm_num)
  have lhs_nonneg : 0 ≤ 2 * ‖expVector hα‖ * ‖linearExpVector hα‖ := by positivity
  have rhs_nonneg : 0 ≤ 1 / (sqrt 2 * α ^ 2) := by positivity
  have sq :
      (2 * ‖expVector hα‖ * ‖linearExpVector hα‖)^2 = (1 / (sqrt 2 * α^2))^2 := by
    simp only [mul_pow, div_pow, one_pow, expVector_norm_sq, linearExpVector_norm_sq,
      sq2]
    field_simp
    ring
  exact (sq_eq_sq₀ lhs_nonneg rhs_nonneg).mp sq

theorem shiftSummand_norm_le (R : ℝ) (hR : 0 ≤ R) {α : ℝ} (hα : 0 < α) :
    ‖shiftSummand R hα‖ ≤
      exp (-(2 * R * α)) * (R / α + 1 / (sqrt 2 * α ^ 2)) := by
  rw [shiftSummand, norm_smul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ ≤ (‖(↑(2 * R) : ℂ) • rankOne ℂ (expVector hα) (expVector hα)‖ +
          ‖rankOne ℂ (linearExpVector hα) (expVector hα)‖) +
          ‖rankOne ℂ (expVector hα) (linearExpVector hα)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = _ := by
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ 2 * R by positivity),
        norm_rankOne, ← pow_two]
      rw [expVector_norm_sq, ← twice_expVector_norm_mul_linearExpVector_norm hα]
      ring_nf

def rate (q : ℕ) : ℝ := (q : ℝ) + 1/2

theorem rate_pos (q : ℕ) : 0 < rate q := by
  unfold rate
  positivity

theorem summable_shiftSummand (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun q : ℕ => shiftSummand R (rate_pos q)) := by
  refine Summable.of_norm_bounded (summable_hankel_tail_trace_majorant R hR) ?_
  intro q
  exact shiftSummand_norm_le R hR (rate_pos q)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Filter InnerProductSpace
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel

noncomputable section

def shiftedOperator (R : ℝ) : H →L[ℂ] H :=
  (↑(1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) •
    ∑' q : ℕ, shiftSummand R (rate_pos q)

private theorem shiftSummand_selfAdjoint (R : ℝ) {α : ℝ} (hα : 0 < α) :
    (shiftSummand R hα).adjoint = shiftSummand R hα := by
  unfold shiftSummand
  simp only [map_smulₛₗ, Complex.conj_ofReal, map_add, adjoint_rankOne]
  rw [add_right_comm]

theorem shiftedOperator_selfAdjoint (R : ℝ) (hR : 0 ≤ R) :
    (shiftedOperator R).adjoint = shiftedOperator R := by
  rw [shiftedOperator, map_smulₛₗ]
  simp only [Complex.conj_ofReal]
  congr 1
  let adj := (ContinuousLinearMap.adjoint :
    (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).toLinearIsometry.toContinuousLinearMap
  change adj (∑' q : ℕ, shiftSummand R (rate_pos q)) = _
  rw [adj.map_tsum (summable_shiftSummand R hR)]
  exact tsum_congr fun q => shiftSummand_selfAdjoint R (rate_pos q)

private theorem compact_rankOne (x y : H) : IsCompactOperator (rankOne ℂ x y) := by
  change IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ x).comp (innerSL ℂ y))
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)

private theorem shiftSummand_compact (R : ℝ) {α : ℝ} (hα : 0 < α) :
    shiftSummand R hα ∈ compactOperator (RingHom.id ℂ) H H := by
  unfold shiftSummand
  apply Submodule.smul_mem
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_
  · exact compact_rankOne _ _
  · exact compact_rankOne _ _
  · exact compact_rankOne _ _

theorem shiftedOperator_compact (R : ℝ) (hR : 0 ≤ R) :
    IsCompactOperator (shiftedOperator R) := by
  rw [shiftedOperator]
  suffices (∑' q : ℕ, shiftSummand R (rate_pos q)) ∈ compactOperator (RingHom.id ℂ) H H
    from Submodule.smul_mem (compactOperator (RingHom.id ℂ) H H) _ this
  change IsCompactOperator ((∑' q : ℕ, shiftSummand R (rate_pos q)) : H →L[ℂ] H)
  apply isCompactOperator_of_tendsto (summable_shiftSummand R hR).hasSum
  refine Filter.Eventually.of_forall ?_
  intro indices
  change (∑ q ∈ indices, shiftSummand R (rate_pos q)) ∈
    compactOperator (RingHom.id ℂ) H H
  exact Submodule.sum_mem _ fun q _ => shiftSummand_compact R (rate_pos q)

end
end D5.S3.Quantum.Analysis.Hankel

end
