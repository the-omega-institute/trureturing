/- GID: D5/S3/Quantum/Analysis/Hankel/TraceClassSeries
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Summability of the trace norms of right-tail rank-one blocks. -/

import D5.S3.Quantum.Analysis.Hankel.ExponentialSeries
import D5.S3.Quantum.Analysis.TraceClass.Banach
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! Trace-norm convergence of the shifted rank-one operator series. -/

section

open InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem abs_rankOne (x y : E) :
    CFC.abs (rankOne ℂ x y) = (‖x‖ / ‖y‖ : ℝ) • rankOne ℂ y y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hpos : 0 ≤ (‖x‖ / ‖y‖ : ℝ) • rankOne ℂ y y :=
    smul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self y))
  rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hpos]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_assoc]
  simp only [smul_eq_mul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
    ContinuousLinearMap.mul_def, rankOne_comp_rankOne]
  ext1 z
  simp only [smul_apply, rankOne_apply, inner_self_eq_norm_sq_to_K, smul_smul]
  have hcoef : (‖x‖ / ‖y‖ * (‖x‖ / ‖y‖)) * ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    field_simp
  have hcast :
      (↑(‖x‖ / ‖y‖ * (‖x‖ / ‖y‖)) : ℂ) * (↑‖y‖ : ℂ) ^ 2 = (↑‖x‖ : ℂ) ^ 2 := by
    exact_mod_cast hcoef
  rw [← smul_assoc, Complex.real_smul, ← mul_assoc]
  exact congrArg (fun c : ℂ => (c * ⟪y, z⟫_ℂ) • y) hcast

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem abs_rankOne_diagonal (x y z : E) :
    (⟪z, CFC.abs (rankOne ℂ x y) z⟫_ℂ).re =
      (‖x‖ / ‖y‖) * ‖⟪z, y⟫_ℂ‖ ^ 2 := by
  rw [abs_rankOne, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right,
    Complex.smul_re, smul_eq_mul, rankOne_apply, inner_smul_right, ← inner_conj_symm y z, RCLike.conj_mul]
  norm_cast

private theorem abs_rankOne_sums (x y : E) {w : Set E} (b : HilbertBasis w ℂ E) :
    HasSum (fun i => (⟪b i, CFC.abs (rankOne ℂ x y) (b i)⟫_ℂ).re) (‖x‖ * ‖y‖) := by
  simp only [abs_rankOne_diagonal]
  have hs := (hasSum_norm_sq_inner_basis b y).mul_left (‖x‖ / ‖y‖)
  have hfactor : (‖x‖ / ‖y‖) * ‖y‖ ^ 2 = ‖x‖ * ‖y‖ := by
    by_cases hz : ‖y‖ = 0
    · simp [hz]
    · field_simp
  rwa [hfactor] at hs

private theorem rankOne_isTraceClass (x y : E) : IsTraceClass (rankOne ℂ x y) := by
  rw [isTraceClass_iff]
  exact fun _ b => (abs_rankOne_sums x y b).summable

def rankOneTrace (x y : E) : TraceClass E :=
  TraceClass.ofOperator (rankOne ℂ x y) (rankOne_isTraceClass x y)

theorem rankOneTrace_norm (x y : E) : ‖rankOneTrace x y‖ = ‖x‖ * ‖y‖ := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ E
  rw [TraceClass.norm_eq_traceNorm, traceNorm_eq_of_hilbertBasis _ b]
  exact (abs_rankOne_sums x y b).tsum_eq

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def traceClassForget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : TraceClass E →L[ℂ] (E →L[ℂ] E) :=
  ({ toFun := fun T => T.1
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : TraceClass E →ₗ[ℂ] (E →L[ℂ] E)).mkContinuous 1
       fun T => by
         change ‖T.1‖ ≤ 1 * ‖T‖
         simpa only [one_mul, TraceClass.norm_eq_traceNorm] using
           opNorm_le_traceNorm (TraceClass.isTraceClass_coe T)

@[simp] private theorem traceClassForget_apply (T : TraceClass H) :
    traceClassForget T = T.1 := rfl

def shiftSummandTrace (R : ℝ) {α : ℝ} (hα : 0 < α) : TraceClass H :=
  (↑(exp (-(2 * R * α))) : ℂ) •
    ((↑(2 * R) : ℂ) • rankOneTrace (expVector hα) (expVector hα) +
      rankOneTrace (linearExpVector hα) (expVector hα) +
      rankOneTrace (expVector hα) (linearExpVector hα))

theorem shiftSummandTrace_norm_le (R : ℝ) (hR : 0 ≤ R) {α : ℝ} (hα : 0 < α) :
    ‖shiftSummandTrace R hα‖ ≤
      exp (-(2 * R * α)) * (R / α + 1 / (sqrt 2 * α ^ 2)) := by
  rw [shiftSummandTrace, norm_smul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ ≤ (‖(↑(2 * R) : ℂ) • rankOneTrace (expVector hα) (expVector hα)‖ +
          ‖rankOneTrace (linearExpVector hα) (expVector hα)‖) +
          ‖rankOneTrace (expVector hα) (linearExpVector hα)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = _ := by
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ 2 * R by positivity),
        rankOneTrace_norm, ← pow_two]
      rw [expVector_norm_sq, ← twice_expVector_norm_mul_linearExpVector_norm hα]
      ring_nf

theorem shiftedOperator_isTraceClass (R : ℝ) (hR : 0 ≤ R) :
    IsTraceClass (shiftedOperator R) := by
  have hsum : Summable (fun q : ℕ => shiftSummandTrace R (rate_pos q)) :=
    Summable.of_norm_bounded (summable_hankel_tail_trace_majorant R hR)
      (fun q => shiftSummandTrace_norm_le R hR (rate_pos q))
  let T : TraceClass H :=
    (↑(1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) • ∑' q : ℕ, shiftSummandTrace R (rate_pos q)
  have hforget : traceClassForget T = shiftedOperator R := by
    change traceClassForget (_ • _) = _
    rw [map_smul, traceClassForget.map_tsum hsum]
    rfl
  rw [← hforget, traceClassForget_apply]
  exact TraceClass.isTraceClass_coe T

end
end D5.S3.Quantum.Analysis.Hankel

end
