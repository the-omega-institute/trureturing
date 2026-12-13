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
The unit-cell modulation and phase averaging argument are due to loning.
The quantitative modulation estimates use operator-norm control of the two
factors. The phase calculation extends to finite frequency measures and
keeps the total mass explicit.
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

/-- Frequency modulation is 2-Lipschitz in the norm on trace-class maps. -/
theorem modulation_lipschitz : LipschitzWith 2 modulation := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, Real.dist_eq]
  apply (modulation s - modulation t).opNorm_le_bound (by positivity)
  intro A
  change ‖modulation s A - modulation t A‖ ≤ _
  exact modulation_sub_norm_le s t A

/-- In the joint estimate, the frequency error can use either input norm. -/
theorem modulation_joint_sub_norm_le (s t : ℝ) (A B : TraceClass (Cell 1)) :
    ‖modulation s A - modulation t B‖ ≤ ‖A - B‖ + 2 * |s - t| * min ‖A‖ ‖B‖ := by
  have hchange (r : ℝ) : ‖modulation r A - modulation r B‖ = ‖A - B‖ := by
    rw [← map_sub, modulation_norm]
  rcases le_total ‖A‖ ‖B‖ with h | h
  · have htri := dist_triangle (modulation s A) (modulation t A) (modulation t B)
    simp only [dist_eq_norm, hchange] at htri
    rw [min_eq_left h]
    linarith [modulation_sub_norm_le s t A]
  · have htri := dist_triangle (modulation s A) (modulation s B) (modulation t B)
    simp only [dist_eq_norm, hchange] at htri
    rw [min_eq_right h]
    linarith [modulation_sub_norm_le s t B]

private theorem modulation_continuous : Continuous fun p : ℝ × TraceClass (Cell 1) =>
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

private theorem phaseShear_measurePreserving (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MeasurePreserving (fun z : ℝ × PhaseCircle => (z.1, phaseSubtract z))
      (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ) (θ : PhaseCircle) =>
      θ - (t : PhaseCircle)) := by fun_prop
  refine (MeasurePreserving.id μ).skew_product hm (ae_of_all _ fun t => ?_)
  have ht : MeasurePreserving (fun θ : PhaseCircle => θ - (t : PhaseCircle)) ν ν := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right ν (-(t : PhaseCircle))
  exact ht.map_eq

/-- The conjugated phase sample obtained after translating the phase on the circle. -/
def modulatedPhaseSample (b : ℝ) (z : ℝ × PhaseCircle) : TraceClass (Cell 1) :=
  modulation z.1 (equalCellCircleField b (phaseSubtract z))

private theorem translatedField_integrable {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsFiniteMeasure μ] : Integrable (equalCellCircleField b ∘ phaseSubtract) (μ.prod ν) :=
  (phaseShear_measurePreserving μ).integrable_comp_of_integrable
    ((equalCellCircleField_integrable hb).comp_snd μ)

private theorem modulatedPhaseSample_aestronglyMeasurable {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsFiniteMeasure μ] : AEStronglyMeasurable (modulatedPhaseSample b) (μ.prod ν) := by
  let μν : Measure (ℝ × PhaseCircle) := μ.prod ν
  let F : ℝ × TraceClass (Cell 1) → TraceClass (Cell 1) := fun z => modulation z.1 z.2
  let signal : ℝ × PhaseCircle → TraceClass (Cell 1) := equalCellCircleField b ∘ phaseSubtract
  let input : ℝ × PhaseCircle → ℝ × TraceClass (Cell 1) := fun z => (z.1, signal z)
  have hx : AEStronglyMeasurable (Prod.fst : ℝ × PhaseCircle → ℝ) μν :=
    continuous_fst.aestronglyMeasurable
  have hy : AEStronglyMeasurable signal μν := (translatedField_integrable hb μ).aestronglyMeasurable
  have hpair : AEStronglyMeasurable input μν := hx.prodMk hy
  have hm : Continuous F := modulation_continuous
  change AEStronglyMeasurable (F ∘ input) μν
  exact hm.comp_aestronglyMeasurable hpair

theorem modulatedPhaseSample_integrable {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsFiniteMeasure μ] : Integrable (modulatedPhaseSample b) (μ.prod ν) := by
  refine (integrable_norm_iff (modulatedPhaseSample_aestronglyMeasurable hb μ)).mp ?_
  have hnorm (z : ℝ × PhaseCircle) :
      ‖modulatedPhaseSample b z‖ = ‖equalCellCircleField b (phaseSubtract z)‖ :=
    modulation_norm z.1 (equalCellCircleField b (phaseSubtract z))
  simp only [hnorm]
  exact (translatedField_integrable hb μ).norm

/-- The integrated norm of the samples is the original phase mean times the
frequency measure's mass. -/
theorem phaseAverage_integral_norm {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (∫ θ, ∫ t, ‖modulatedPhaseSample b (t, θ)‖ ∂μ ∂ν) = μ.real univ * profile b := by
  rw [← integral_integral_swap (modulatedPhaseSample_integrable hb μ).norm]
  have hinner (t : ℝ) : (∫ θ, ‖modulatedPhaseSample b (t, θ)‖ ∂ν) = profile b := by
    simp only [modulatedPhaseSample, modulation_norm, profile]
    let shift : PhaseCircle ≃ᵐ PhaseCircle := MeasurableEquiv.addRight (-(t : PhaseCircle))
    have hshift : MeasurePreserving shift ν ν := measurePreserving_add_right ν _
    change (∫ θ, ‖equalCellCircleField b (shift θ)‖ ∂ν) = _
    exact hshift.integral_comp' (fun θ => ‖equalCellCircleField b θ‖)
  simp only [hinner, integral_const, smul_eq_mul]

/-- A finite frequency measure averages the translated modulated field with
phase-averaged trace norm at most its total mass times the original mean. -/
theorem phaseAverage_norm_le_profile {b : ℝ} (hb : 0 < b) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (∫ θ, ‖∫ t, modulatedPhaseSample b (t, θ) ∂μ‖ ∂ν) ≤ μ.real univ * profile b := by
  have h := modulatedPhaseSample_integrable hb μ
  calc
    _ ≤ ∫ θ, ∫ t, ‖modulatedPhaseSample b (t, θ)‖ ∂μ ∂ν :=
      integral_mono_ae h.integral_prod_right.norm h.norm.integral_prod_right
        (ae_of_all _ fun θ => norm_integral_le_integral_norm _)
    _ = μ.real univ * profile b := phaseAverage_integral_norm hb μ

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
