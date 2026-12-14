/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict phase loss and strict width monotonicity of the equal-cell Cauchy profile. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellBalancedPhase
import D5.S3.Quantum.Analysis.Hankel.CauchyCellRepeatedNorming

/-!
Omega original.

If exponential averaging preserved the norm at an output phase, the polar
factor of the average would norm almost all incoming operators. At the
recurring balanced phase these equalities would hold by continuity. No
contraction can attain the norm at all of those incoming times.
-/

open Filter Function MeasureTheory Real Set TraceClass
open D5.S3.Quantum.Analysis.Hankel D5.S3.Quantum.Analysis.TraceClass
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell
noncomputable section

local notation "ν" => (@AddCircle.haarAddCircle phasePeriod positivePhasePeriod)

private theorem modulation_eq_conjugation (t : ℝ) (A : TraceClass (Cell 1)) :
    modulation t A = traceConjugate (rotationUnitary 1 t) A := by
  apply Subtype.ext
  let U := rotationUnitary 1 t
  change isometricSandwich U.toLinearIsometry A.1 = U.conjStarAlgEquiv A.1
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  unfold isometricSandwich
  change (U : Cell 1 →L[ℂ] Cell 1).comp
      (A.1.comp (U : Cell 1 →L[ℂ] Cell 1).adjoint) = _
  rw [U.adjoint_eq_symm]

/-- Exponential averaging strictly lowers the trace norm at every output phase. -/
theorem strict_exponential_incoming_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    ‖∫ t, modulation t (equalCellOscillation a (θ - t)) ∂exponentialMeasure b‖ <
      ∫ t, ‖modulation t (equalCellOscillation a (θ - t))‖ ∂exponentialMeasure b := by
  let μ := exponentialMeasure b
  let _ : IsProbabilityMeasure μ := exponentialMeasure_probability hb
  let F (t : ℝ) := modulation t (equalCellOscillation a (θ - t))
  have hiF : Integrable F μ := by
    have h := modulatedPhaseSample_exponential_integrable ha hb (θ : PhaseCircle)
    apply h.congr
    filter_upwards with t
    change modulation t (equalCellCircleField a ((θ : PhaseCircle) - (t : PhaseCircle))) =
      modulation t (equalCellOscillation a (θ - t))
    rw [← QuotientAddGroup.mk_sub, equalCellCircleField_coe]
  change ‖∫ t, F t ∂μ‖ < ∫ t, ‖F t‖ ∂μ
  apply lt_of_le_of_ne (norm_integral_le_integral_norm F)
  intro h
  obtain ⟨hW, hSat⟩ := polarPairing_ae_of_norm_integral_eq hiF h
  let W := star (Polar.polarFactor (∫ t, F t ∂μ).1)
  obtain ⟨φ, hφ, hzero, w, e, eigenvalue, heig, j, hj⟩ := exists_interior_balanced_eigenvalue ha
  obtain ⟨t₀, ht₀, htime⟩ := exists_repeated_balanced_phase_times ha θ hφ
  apply no_repeated_modulation_norming
    (equalCellOscillation_selfAdjoint ha φ) e eigenvalue heig hzero hj W hW t₀
  intro n
  let t := t₀ + n * phasePeriod
  have ht : 0 < t := add_pos_of_pos_of_nonneg ht₀.1 (by positivity)
  have hFn : ContinuousAt F t := by
    let inputs (s : ℝ) : ℝ × TraceClass (Cell 1) := (s, equalCellOscillation a (θ - s))
    have hinputs : ContinuousAt inputs t :=
      continuousAt_id.prodMk (htime n).2
    have hmod : Continuous fun p : ℝ × TraceClass (Cell 1) => modulation p.1 p.2 :=
      (modulation_lipschitz.continuous.comp continuous_fst).clm_apply continuous_snd
    exact hmod.continuousAt.comp (f := inputs) hinputs
  have hPair : ContinuousAt (fun s => (tracePairing W (F s)).re) t :=
    Complex.continuous_re.continuousAt.comp ((tracePairing W).continuous.continuousAt.comp hFn)
  have heq := eq_at_of_exponential_ae_eq hb ht hSat hPair hFn.norm
  change (tracePairing W (modulation t (equalCellOscillation a (θ - t)))).re =
    ‖modulation t (equalCellOscillation a (θ - t))‖ at heq
  rw [(htime n).1, modulation_norm, modulation_eq_conjugation] at heq
  simpa only [t, phasePeriod, mul_comm (n : ℝ) (2 * π)] using heq


theorem incoming_exponential_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : PhaseCircle) :
    ‖∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b‖ <
      ∫ t, ‖equalCellCircleField a (θ - (t : PhaseCircle))‖ ∂exponentialMeasure b := by
  let φ := (AddCircle.measurableEquivIoc phasePeriod 0 θ).val
  have hφ : (φ : PhaseCircle) = θ := AddCircle.coe_equivIoc
  rw [← hφ]
  have h (t : ℝ) : equalCellCircleField a ((φ : PhaseCircle) - (t : PhaseCircle)) =
      equalCellOscillation a (φ - t) := by
    rw [← QuotientAddGroup.mk_sub, equalCellCircleField_coe]
  change ‖∫ t, modulation t (equalCellCircleField a ((φ : PhaseCircle) - (t : PhaseCircle)))
      ∂exponentialMeasure b‖ < _
  simp_rw [h]
  simpa only [modulation_norm] using strict_exponential_incoming_real ha hb φ

theorem mean_incoming_lt_profile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ θ, ‖∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b‖ ∂ν) < profile a := by
  let μ := exponentialMeasure b
  let _ : IsProbabilityMeasure μ := exponentialMeasure_probability hb
  let f (θ : PhaseCircle) := ‖∫ t, modulatedPhaseSample a (t, θ) ∂μ‖
  let g (θ : PhaseCircle) := ∫ t, ‖modulatedPhaseSample a (t, θ)‖ ∂μ
  have hF := modulatedPhaseSample_integrable ha μ
  have hf : Integrable f ν := hF.integral_prod_right.norm
  have hg : Integrable g ν := hF.norm.integral_prod_right
  have hpos (θ : PhaseCircle) : 0 < g θ - f θ := by
    apply sub_pos.mpr
    change ‖∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b‖ <
      ∫ t, ‖modulation t (equalCellCircleField a (θ - (t : PhaseCircle)))‖ ∂exponentialMeasure b
    simpa only [modulation_norm] using incoming_exponential_strict ha hb θ
  have hsupp : Function.support (fun θ => g θ - f θ) = univ := by
    ext θ
    simp [Function.support, (hpos θ).ne']
  have hd : 0 < ∫ θ, (g θ - f θ) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg (fun θ => (hpos θ).le) (hg.sub hf),
      hsupp, measure_univ]
    norm_num
  rw [integral_sub hg hf] at hd
  have hmean : (∫ θ, g θ ∂ν) = profile a := by
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
      phaseAverage_integral_norm ha μ
  rw [hmean] at hd
  exact sub_pos.mp hd


theorem profile_strictAntiOn : StrictAntiOn profile (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have hpa : 0 < a := ha
  have hpb : 0 < b := hb
  have hα : 0 ≤ a / b := div_nonneg hpa.le hpb.le
  have hβ : 0 < 1 - a / b :=
    sub_pos.mpr ((div_lt_iff₀ hpb).2 (by simpa using hab))
  let μ := exponentialMeasure b
  let _ : IsProbabilityMeasure μ := exponentialMeasure_probability hpb
  let f (θ : PhaseCircle) : ℝ := ‖equalCellCircleField a θ‖
  let g (θ : PhaseCircle) : ℝ := ‖∫ t, modulatedPhaseSample a (t, θ) ∂μ‖
  have hg : Integrable g ν := (modulatedPhaseSample_integrable hpa μ).integral_prod_right.norm
  have hf : Integrable f ν := (equalCellCircleField_integrable hpa).norm
  have hnorm (θ : PhaseCircle) :
      ‖equalCellCircleField b θ‖ ≤ (a / b) * f θ + (1 - a / b) * g θ := by
    rw [equalCellCircleField_scale_mixture hpa hpb θ]
    have h := norm_add_le
      ((a / b) • equalCellCircleField a θ)
      ((1 - a / b) • (∫ t, modulatedPhaseSample a (t, θ) ∂μ))
    simpa only [norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ.le] using h
  calc
    profile b ≤ ∫ θ, (a / b) * f θ + (1 - a / b) * g θ ∂ν :=
      integral_mono (equalCellCircleField_integrable hpb).norm
        ((hf.const_mul _).add (hg.const_mul _)) hnorm
    _ = (a / b) * profile a + (1 - a / b) * ∫ θ, g θ ∂ν := by
      rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
      rfl
    _ < (a / b) * profile a + (1 - a / b) * profile a := by
      apply add_lt_add_of_le_of_lt le_rfl
      apply mul_lt_mul_of_pos_left _ hβ
      exact mean_incoming_lt_profile hpa hpb
    _ = profile a := by ring


end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
