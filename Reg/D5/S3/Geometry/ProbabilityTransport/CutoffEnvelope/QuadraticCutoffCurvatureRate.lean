import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the cutoff separation in the leading curvature excess. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open _root_.CostTransport.JointCappedZeroMoments
open Filter LeanInformationAudit MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

noncomputable section

private abbrev cutoffSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization cutoffSignature :=
  realize cutoffSignature (fun _ _ r => r + 1) (fun e => nomatch e)

private def rejected : Realization cutoffSignature :=
  realize cutoffSignature (fun _ _ r => r + 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := cutoffSignature
  Law O := ∀ {f : ℝ → ℝ} (_ : ContinuousOn f (Icc (-1 : ℝ) 1))
    (_ : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {C : FiniteMeasure ℝ}
    (_ : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B pL pR cL cR : ℝ} (_ : r ∈ Ioo (-1 : ℝ) 1)
    (_ : (C : Measure ℝ).real (Ioc r 1) = B)
    (_ : 0 < cL) (_ : 0 < cR)
    (_ : Tendsto (fun t : ℝ => f (-1 + t) / t ^ (pL - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cL))
    (_ : Tendsto (fun t : ℝ => f (r + t) / t ^ (pR - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 cR)),
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    let p := max pL pR
    let s := (if pL = p then (cL / pL) ^ (-pL⁻¹) else 0) +
      (if pR = p then (cR / pR) ^ (-pR⁻¹) else 0)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv H) (b - t)) ∧
      Tendsto (fun t : ℝ => (deriv (deriv H) (b - t) - B / 2) / t ^ (p - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (O.readout () () r * p * s ^ (-p)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let f : ℝ → ℝ := fun _ => 1
  have hf : Continuous f := continuous_const
  let C := densityCap hf
  let B := (C : Measure ℝ).real (Ioc (0 : ℝ) 1)
  have hn (x : ℝ) (_ : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ f x := zero_le_one
  have hr : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hrate (a : ℝ) :
      Tendsto (fun t : ℝ => f (a + t) / t ^ ((1 : ℝ) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simp [f]
  have heq := tendsto_nhds_unique
    (law hf.continuousOn hn (C := C) rfl (B := B) hr rfl
      zero_lt_one zero_lt_one (hrate (-1)) (hrate 0)).2
    (quadratic_cutoff_boundary_curvature_power hf.continuousOn hn (C := C) rfl (B := B) hr rfl
      zero_lt_one zero_lt_one (hrate (-1)) (hrate 0)).2
  norm_num [rejected, realize, Real.rpow_neg, Real.rpow_one] at heq

private theorem dependence : ObservationalDependence cutoffSignature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) + 1 ≠ 1 + 1
  norm_num

def family : Registration arena (type_of% @quadratic_cutoff_boundary_curvature_power) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_boundary_curvature_power, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_boundary_curvature_power) (Realization cutoffSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_boundary_curvature_power.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cutoffSignature (fun _ _ r => r + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureRate
