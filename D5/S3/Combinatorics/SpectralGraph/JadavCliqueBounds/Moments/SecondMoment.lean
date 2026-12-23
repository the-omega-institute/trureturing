/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/SecondMoment
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/SecondMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Sym.Card]
   utility: none
   digest: Exact first and second trace expectations. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.EdgeTraces
import Mathlib.Data.Sym.Card

/-! Exact first and second trace expectations. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval BigOperators

set_option autoImplicit false

namespace Jadav42427
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem integral_normTrace_one_edges (p : I) (M : Edge V → Matrix V V ℝ) :
    (∫ G, normTrace 1 (∑ e, edgeVar p e G • M e) ∂graphLaw V p) = 0 := by
  have h (e : Edge V) : (∫ G, edgeVar p e G ∂graphLaw V p) = 0 := by
    simpa using (integral_edgeVar_pow p e 1).trans (bernMoment_one p)
  simp only [normTrace, pow_one, trace_smul, trace_sum, smul_eq_mul,
    ← mul_assoc, integral_const_mul]
  rw [integral_finsetSum]
  · simp [integral_mul_const, h]
  · intro e _
    exact (graph_memLp (V := V) p _ 1).integrable le_rfl

theorem integral_centerAdj_one (p : I) :
    (∫ G : SimpleGraph V, normTrace 1 (centerAdj p G) ∂graphLaw V p) = 0 := by
  simp_rw [centerAdj_eq, integral_normTrace_one_edges]

theorem integral_centerLap_one (p : I) :
    (∫ G : SimpleGraph V, normTrace 1 (centerLap p G) ∂graphLaw V p) = 0 := by
  simp_rw [centerLap_eq, integral_normTrace_one_edges]

theorem integral_edgeVar_mul (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (e f : Edge V) :
    (∫ G, edgeVar p e G * edgeVar p f G ∂graphLaw V p) = if e = f then 1 else 0 := by
  split_ifs with h
  · subst f
    simp_rw [← pow_two, integral_edgeVar_pow, bernMoment_two p hp hq]
  · change (∫ G, (edgeVar p e * edgeVar p f) G ∂graphLaw V p) = 0
    rw [((edgeVar_indep p).indepFun h).integral_mul_eq_mul_integral
      (edgeVar_measurable p e).aestronglyMeasurable
      (edgeVar_measurable p f).aestronglyMeasurable]
    have hz (g : Edge V) : (∫ G, edgeVar p g G ∂graphLaw V p) = 0 := by
      simpa using (integral_edgeVar_pow p g 1).trans (bernMoment_one p)
    simp [hz]

theorem integral_trace_sq_edges (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (M : Edge V → Matrix V V ℝ) :
    (∫ G, trace ((∑ e, edgeVar p e G • M e)^2) ∂graphLaw V p) =
      ∑ e, trace ((M e)^2) := by
  simp_rw [pow_two, Matrix.sum_mul, Matrix.mul_sum, trace_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_finsetSum]
    · simp only [integral_mul_const, integral_edgeVar_mul p hp hq, ite_mul, one_mul, zero_mul]
      simp
    · exact fun _ _ ↦ (graph_memLp p _ 1).integrable le_rfl
  · exact fun _ _ ↦ (graph_memLp p _ 1).integrable le_rfl

theorem integral_normTrace_sq_edges (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (M : Edge V → Matrix V V ℝ) :
    (∫ G, normTrace 2 (∑ e, edgeVar p e G • M e) ∂graphLaw V p) =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ e, trace ((M e)^2) := by
  simp only [normTrace, smul_pow, trace_smul, smul_eq_mul, ← mul_assoc,
    integral_const_mul, integral_trace_sq_edges p hp hq]
  rw [inv_pow (Real.sqrt (Fintype.card V : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [pow_two]

theorem integral_centerAdj_sq (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    (∫ G : SimpleGraph V, normTrace 2 (centerAdj p G) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)^2)⁻¹ * ((Fintype.card V).choose 2 : ℝ) * 2 := by
  simp_rw [centerAdj_eq, integral_normTrace_sq_edges p hp hq,
    fun e ↦ (singleEdge_traces e).2.1, Finset.sum_const, Finset.card_univ,
    Sym2.card_diagSet_compl, nsmul_eq_mul, mul_assoc]

theorem integral_centerLap_sq (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    (∫ G : SimpleGraph V, normTrace 2 (centerLap p G) ∂graphLaw V p) =
      ((Fintype.card V : ℝ)^2)⁻¹ * ((Fintype.card V).choose 2 : ℝ) * 4 := by
  simp_rw [centerLap_eq, integral_normTrace_sq_edges p hp hq,
    fun e ↦ (singleEdge_traces e).2.2.2.2.2.1, Finset.sum_const, Finset.card_univ,
    Sym2.card_diagSet_compl, nsmul_eq_mul, mul_assoc]

end
end Jadav42427
