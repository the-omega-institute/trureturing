/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Trace-norm contraction under modulation and phase averaging. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
import D5.S3.Quantum.Analysis.TraceClass.IsometricTransport
import Mathlib.MeasureTheory.Group.Prod

/-!
Omega original.

Simultaneous modulation and translation of the signed unit-cell field
preserve its phase mean. Averaging these samples over any probability
on the real line contracts the trace-norm mean.
-/

open ContinuousLinearMap Function InnerProductSpace MeasureTheory Set
open D5.S3.Quantum.Analysis.Hankel D5.S3.Quantum.Analysis.TraceClass

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- An isometric inclusion transports the entire trace-class space by sandwiching. -/
private def traceClassSandwich (J : E →ₗᵢ[ℂ] F) : TraceClass E →ₗᵢ[ℂ] TraceClass F where
  toFun A := TraceClass.ofOperator (isometricSandwich J A.1)
    (isometricSandwich_traceNorm J A.1 A.2).choose
  map_add' A B := Subtype.ext (by
    ext1 x
    change J ((A.1 + B.1) (J.toContinuousLinearMap.adjoint x)) =
      J (A.1 (J.toContinuousLinearMap.adjoint x)) + J (B.1 (J.toContinuousLinearMap.adjoint x))
    rw [add_apply, map_add])
  map_smul' c A := Subtype.ext (by
    ext1 x
    change J ((c • A.1) (J.toContinuousLinearMap.adjoint x)) =
      c • J (A.1 (J.toContinuousLinearMap.adjoint x))
    rw [smul_apply, map_smul])
  norm_map' A := (isometricSandwich_traceNorm J A.1 A.2).choose_spec

private theorem traceClassSandwich_rankOne (J : E →ₗᵢ[ℂ] F) (u v : E) :
    traceClassSandwich J (rankOneTrace u v) = rankOneTrace (J u) (J v) := by
  apply Subtype.ext
  ext1 x
  change J ((rankOne ℂ u v) (J.toContinuousLinearMap.adjoint x)) =
    rankOne ℂ (J u) (J v) x
  simp only [rankOne_apply, map_smul]
  rw [adjoint_inner_right]
  rfl

/-- Modulation acts by conjugation on the trace-class state of the physical unit cell. -/
def modulation (t : ℝ) : TraceClass (Cell 1) →L[ℝ] TraceClass (Cell 1) :=
  (traceClassSandwich (rotationUnitary 1 t).toLinearIsometry).toContinuousLinearMap.restrictScalars ℝ

private theorem rotationUnitary_unitCellWave (t s : ℝ) :
    rotationUnitary 1 t (unitCellWave s) = unitCellWave (s + t) := by
  apply Lp.ext
  filter_upwards [rotationUnitary_ae 1 t (unitCellWave s), unitCellWave_ae s,
    unitCellWave_ae (s + t)] with x ht hs hz
  rw [ht, hs, hz, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem modulation_rankOne (t s : ℝ) :
    modulation t (unitCellProjection s) = unitCellProjection (s + t) := by
  change traceClassSandwich (rotationUnitary 1 t).toLinearIsometry
    (rankOneTrace (unitCellWave s) (unitCellWave s)) =
      rankOneTrace (unitCellWave (s + t)) (unitCellWave (s + t))
  rw [traceClassSandwich_rankOne]
  change rankOneTrace (rotationUnitary 1 t (unitCellWave s)) (rotationUnitary 1 t (unitCellWave s)) = _
  rw [rotationUnitary_unitCellWave]

theorem modulation_norm (t : ℝ) (A : TraceClass (Cell 1)) : ‖modulation t A‖ = ‖A‖ :=
  (traceClassSandwich (rotationUnitary 1 t).toLinearIsometry).norm_map A

private theorem modulation_sub_norm_le (s t : ℝ) (A : TraceClass (Cell 1)) :
    ‖modulation s A - modulation t A‖ ≤ 2 * |s - t| * ‖A‖ := by
  let J (r : ℝ) : Cell 1 →L[ℂ] Cell 1 := (rotationUnitary 1 r).toLinearIsometry.toContinuousLinearMap
  have hJ (r : ℝ) : ‖J r‖ ≤ 1 :=
    (rotationUnitary 1 r).toLinearIsometry.norm_toContinuousLinearMap_le
  have hD : ‖J s - J t‖ ≤ |s - t| := by
    have h := unit_modulation_lipschitz.dist_le_mul s t
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs, J] using h
  have hDstar : ‖(J s).adjoint - (J t).adjoint‖ ≤ |s - t| := by
    simpa only [← star_eq_adjoint, ← star_sub, norm_star] using hD
  let L : TraceClass (Cell 1) :=
    TraceClass.ofOperator ((J s - J t) * A.1 * (J s).adjoint) (isTraceClass_mul_mul A.2)
  let R : TraceClass (Cell 1) :=
    TraceClass.ofOperator (J t * A.1 * ((J s).adjoint - (J t).adjoint)) (isTraceClass_mul_mul A.2)
  have he : modulation s A - modulation t A = L + R := by
    apply Subtype.ext
    change J s * A.1 * (J s).adjoint - J t * A.1 * (J t).adjoint =
      (J s - J t) * A.1 * (J s).adjoint + J t * A.1 * ((J s).adjoint - (J t).adjoint)
    rw [sub_mul, sub_mul, mul_sub]
    abel
  have hL : ‖L‖ ≤ |s - t| * ‖A‖ := by
    have h := traceNorm_mul_mul_le (A := J s - J t) (B := (J s).adjoint) A.2 L.2
    have hstar : ‖(J s).adjoint‖ ≤ 1 := by simpa only [← star_eq_adjoint, norm_star] using hJ s
    rw [← TraceClass.norm_eq_traceNorm] at h
    refine h.trans ?_
    calc
      _ ≤ |s - t| * ‖A‖ * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hD (norm_nonneg A)) hstar
          (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg A))
      _ = _ := mul_one _
  have hR : ‖R‖ ≤ |s - t| * ‖A‖ := by
    have h := traceNorm_mul_mul_le (A := J t) (B := (J s).adjoint - (J t).adjoint) A.2 R.2
    rw [← TraceClass.norm_eq_traceNorm] at h
    refine h.trans ?_
    calc
      _ ≤ 1 * ‖A‖ * |s - t| := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hJ t) (norm_nonneg A)) hDstar
          (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg A))
      _ = _ := by ring
  rw [he]
  exact (norm_add_le L R).trans ((add_le_add hL hR).trans_eq (by ring))

theorem modulation_continuous : Continuous fun p : ℝ × TraceClass (Cell 1) =>
    modulation p.1 p.2 := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    exact (traceClassSandwich (rotationUnitary 1 t).toLinearIsometry).isometry.lipschitzWith
  · intro A
    have h : LipschitzWith ⟨2 * ‖A‖, by positivity⟩ (fun t => modulation t A) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      change dist (modulation s A) (modulation t A) ≤ (2 * ‖A‖) * dist s t
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      exact (modulation_sub_norm_le s t A).trans_eq (by ring)
    exact h.continuous

local notation "ν" => (@AddCircle.haarAddCircle phasePeriod positivePhasePeriod)

private def phaseSubtract (z : ℝ × PhaseCircle) : PhaseCircle := z.2 - (z.1 : PhaseCircle)

private theorem phaseSubtract_measurePreserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving phaseSubtract (μ.prod ν) ν := by
  have hm : Measurable phaseSubtract := by unfold phaseSubtract; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have h (t : ℝ) : ν (Prod.mk t ⁻¹' (phaseSubtract ⁻¹' s)) = ν s := by
    change ν ((fun φ : PhaseCircle => φ - (t : PhaseCircle)) ⁻¹' s) = ν s
    have hp : MeasurePreserving (fun φ : PhaseCircle => φ - (t : PhaseCircle)) ν ν := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right ν (-(t : PhaseCircle))
    rw [← Measure.map_apply hp.measurable hs, hp.map_eq]
  simp only [h, lintegral_const, measure_univ, mul_one]

/-- The conjugated phase sample obtained after translating the phase on the circle. -/
def modulatedPhaseSample (b : ℝ) (z : ℝ × PhaseCircle) : TraceClass (Cell 1) :=
  modulation z.1 (equalCellCircleField b (phaseSubtract z))

private theorem translatedField_aestronglyMeasurable {b : ℝ} (hb : 0 < b)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    AEStronglyMeasurable (equalCellCircleField b ∘ phaseSubtract) (μ.prod ν) := by
  let hfield : AEStronglyMeasurable (equalCellCircleField b) ν :=
    (equalCellCircleField_integrable hb).aestronglyMeasurable
  exact hfield.comp_measurePreserving (phaseSubtract_measurePreserving μ)

private theorem modulatedPhaseSample_aestronglyMeasurable {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : AEStronglyMeasurable (modulatedPhaseSample b) (μ.prod ν) := by
  let μν : Measure (ℝ × PhaseCircle) := μ.prod ν
  let F : ℝ × TraceClass (Cell 1) → TraceClass (Cell 1) := fun z => modulation z.1 z.2
  let signal : ℝ × PhaseCircle → TraceClass (Cell 1) := equalCellCircleField b ∘ phaseSubtract
  let input : ℝ × PhaseCircle → ℝ × TraceClass (Cell 1) := fun z => (z.1, signal z)
  have hx : AEStronglyMeasurable (Prod.fst : ℝ × PhaseCircle → ℝ) μν :=
    continuous_fst.aestronglyMeasurable
  have hy : AEStronglyMeasurable signal μν := translatedField_aestronglyMeasurable hb μ
  have hpair : AEStronglyMeasurable input μν := hx.prodMk hy
  have hm : Continuous F := modulation_continuous
  change AEStronglyMeasurable (F ∘ input) μν
  exact hm.comp_aestronglyMeasurable hpair

theorem modulatedPhaseSample_integrable {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Integrable (modulatedPhaseSample b) (μ.prod ν) := by
  refine (integrable_norm_iff (modulatedPhaseSample_aestronglyMeasurable hb μ)).mp ?_
  have hnorm (z : ℝ × PhaseCircle) :
      ‖modulatedPhaseSample b z‖ = ‖equalCellCircleField b (phaseSubtract z)‖ :=
    modulation_norm z.1 (equalCellCircleField b (phaseSubtract z))
  simp only [hnorm]
  exact (phaseSubtract_measurePreserving μ).integrable_comp_of_integrable
    (equalCellCircleField_integrable hb).norm

/-- Averaging over any probability distribution of translations and their matching
unitary modulations does not increase the phase-averaged trace norm. -/
theorem phaseAverage_norm_le_profile {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    (∫ θ, ‖∫ t, modulatedPhaseSample b (t, θ) ∂μ‖ ∂ν) ≤ profile b := by
  have h := modulatedPhaseSample_integrable hb μ
  calc
    _ ≤ ∫ θ, ∫ t, ‖modulatedPhaseSample b (t, θ)‖ ∂μ ∂ν :=
      integral_mono_ae h.integral_prod_right.norm h.norm.integral_prod_right
        (ae_of_all _ fun θ => norm_integral_le_integral_norm _)
    _ = profile b := by
      rw [← integral_integral_swap h.norm]
      have hinner (t : ℝ) : (∫ θ, ‖modulatedPhaseSample b (t, θ)‖ ∂ν) = profile b := by
        simp only [modulatedPhaseSample, modulation_norm, profile]
        let shift : PhaseCircle ≃ᵐ PhaseCircle := MeasurableEquiv.addRight (-(t : PhaseCircle))
        have hshift : MeasurePreserving shift ν ν := measurePreserving_add_right ν _
        change (∫ θ, ‖equalCellCircleField b (shift θ)‖ ∂ν) = _
        exact hshift.integral_comp' (fun θ => ‖equalCellCircleField b θ‖)
      simp only [hinner, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
