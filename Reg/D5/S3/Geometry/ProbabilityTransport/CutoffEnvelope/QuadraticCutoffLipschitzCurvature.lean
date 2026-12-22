import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffLipschitzCurvature
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the incoming right coefficient in the curvature limit. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffLipschitzCurvature

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open Filter LeanInformationAudit MeasureTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false

noncomputable section

private abbrev incomingSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization incomingSignature :=
  realize incomingSignature (fun _ _ c => c ^ (-(2 : ℝ)⁻¹)) (fun e => nomatch e)

private def rejected : Realization incomingSignature :=
  realize incomingSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := incomingSignature
  Law O := ∀ {f : ℝ → ℝ} (_ : ContinuousOn f (Icc (-1 : ℝ) 1))
    (_ : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {C : FiniteMeasure ℝ}
    (_ : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {δ cL cR : ℝ} {ML MR : ℝ≥0} (_ : 0 < δ) (_ : 0 < cL) (_ : 0 < cR)
    (_ : LipschitzOnWith ML (fun t : ℝ => f (-1 + t)) (Icc 0 (min δ 1)))
    (_ : LipschitzOnWith MR f (Icc 0 (min δ 1)))
    (_ : Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (_ : Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 cR)),
    let B := (C : Measure ℝ).real (Ioc 0 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    ContDiffAt ℝ 2 H 1 ∧ HasDerivAt (deriv H) (B / 2) 1 ∧
    (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ H (1 - s) ∧
      DifferentiableAt ℝ (deriv H) (1 - s)) ∧
    Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (cL ^ (-(2 : ℝ)⁻¹) + O.readout () () cR) ^ (-(2 : ℝ))))

private theorem half_rpow (x : ℝ) (hx : 0 ≤ x) :
    x ^ (-(2 : ℝ)⁻¹) = (√x)⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow, one_div]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let f : ℝ → ℝ := fun x => min |x + 1| |x|
  have hf : Continuous f := ((continuous_id.add continuous_const).abs.min continuous_id.abs)
  have hn (x : ℝ) : 0 ≤ f x := le_min (abs_nonneg _) (abs_nonneg _)
  have hR (t : ℝ) (ht : t ∈ Icc 0 (1 / 2)) : f t = t := by
    dsimp [f]
    rw [abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.1])]
    exact min_eq_right (by linarith)
  have hL (t : ℝ) (ht : t ∈ Icc 0 (1 / 2)) : f (-1 + t) = t := by
    dsimp [f]
    rw [show -1 + t + 1 = t by ring, abs_of_nonneg ht.1,
      abs_of_nonpos (by linarith [ht.2])]
    exact min_eq_left (by linarith [ht.2])
  have hLip {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 (1 / 2), g t = t) :
      LipschitzOnWith 1 g (Icc 0 (1 / 2)) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by simp [hg x hx, hg y hy]
  have hRate {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 (1 / 2), g t = t) :
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hInt : (∫ x in (0 : ℝ)..t, g x) = ∫ x in (0 : ℝ)..t, x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1.le]
      exact fun x hx => hg x ⟨hx.1, hx.2.trans ht.2.le⟩
    rw [hInt, integral_id]
    field_simp [ht.1.ne']
    ring
  have hLeft :
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine (hRate hL).congr' (Eventually.of_forall fun t => ?_)
    have h := intervalIntegral.integral_comp_add_right f (-1 : ℝ) (a := 0) (b := t)
    simpa only [zero_add, add_comm] using congrArg (fun x : ℝ => x / t ^ 2) h
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hMin : min (1 / 2 : ℝ) 1 = 1 / 2 := min_eq_left (by norm_num)
  have hLipL : LipschitzOnWith 1 (fun t : ℝ => f (-1 + t)) (Icc 0 (min (1 / 2) 1)) := by
    rw [hMin]
    exact hLip hL
  have hLipR : LipschitzOnWith 1 f (Icc 0 (min (1 / 2) 1)) := by
    rw [hMin]
    exact hLip hR
  have hActual := quadratic_cutoff_curvature_of_lipschitz hf.continuousOn
    (fun x _ => hn x) (C := densityCap hf) rfl hpos hpos hpos
    hLipL hLipR hLeft (hRate hR)
  have hChanged := law hf.continuousOn (fun x _ => hn x) (C := densityCap hf) rfl hpos hpos hpos hLipL hLipR hLeft (hRate hR)
  have heq := tendsto_nhds_unique hActual.2.2.2 hChanged.2.2.2
  change 2 * ((1 / 2 : ℝ) ^ (-(2 : ℝ)⁻¹) + (1 / 2 : ℝ) ^ (-(2 : ℝ)⁻¹))
    ^ (-(2 : ℝ)) = 2 * ((1 / 2 : ℝ) ^ (-(2 : ℝ)⁻¹) + 0) ^ (-(2 : ℝ)) at heq
  rw [half_rpow _ (by norm_num), add_zero] at heq
  have hs : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at heq
  field_simp at heq
  nlinarith [sq_pos_of_pos hs]

private theorem dependence : ObservationalDependence incomingSignature actual := by
  intro _
  refine ⟨(), 1, 4, ?_⟩
  change (1 : ℝ) ^ (-(2 : ℝ)⁻¹) ≠ (4 : ℝ) ^ (-(2 : ℝ)⁻¹)
  rw [half_rpow _ (by norm_num), half_rpow _ (by norm_num), Real.sqrt_one,
    show √(4 : ℝ) = 2 by norm_num]
  norm_num

def family : Registration arena (type_of% @quadratic_cutoff_curvature_of_lipschitz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_curvature_of_lipschitz, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_curvature_of_lipschitz) (Realization incomingSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_curvature_of_lipschitz.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffLipschitzCurvature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize incomingSignature (fun _ _ c => c ^ (-(2 : ℝ)⁻¹)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffLipschitzCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffLipschitzCurvature
