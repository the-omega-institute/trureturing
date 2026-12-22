import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffOscillatoryCurvature
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the two phase-dependent curvature limits. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffOscillatoryCurvature

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open _root_.CostTransport.JointCappedZeroMoments
open Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev phaseSignature : Signature :=
  signature Unit (fun _ => Bool) (fun _ => ℝ)

private def actual : Realization phaseSignature :=
  realize phaseSignature (fun _ _ upper => if upper then 3 / 8 else 1 / 8) (fun e => nomatch e)

private def rejected : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => 1 / 8) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := phaseSignature
  Law O :=
    let d := fun x : ℝ => min |x + 1| |x|
    let f := fun x : ℝ => d x * (1 + Real.sin (d x)⁻¹ / 2)
    ∃ hf : Continuous f, (∀ x, 0 ≤ f x) ∧
      let C := densityCap hf
      let B := ∫ x in (0 : ℝ)..1, f x
      let M := ∫ x in (0 : ℝ)..1, x * f x
      let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
      let Q := fun b : ℝ => H 1 + M * (b - 1) + B / 4 * (b ^ 2 - 1)
      let curvature := fun t : ℝ => (deriv (deriv H) (1 - t) - B / 2) / t
      (C : Measure ℝ).real (Ioc (0 : ℝ) 1) = B ∧
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
      (∀ b ∈ Ico (1 : ℝ) 2, H b = Q b) ∧
      Tendsto (fun t : ℝ => (H (1 - t) - Q (1 - t)) / t ^ 3)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 24)) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (deriv H) (1 - t)) ∧
      (∀ upper : Bool,
        let phase := Real.pi / 2 + (if upper then 0 else Real.pi)
        Tendsto (fun n : ℕ => curvature (2 * (phase + (n : ℝ) * (2 * Real.pi))⁻¹))
          atTop (𝓝 (O.readout () () upper))) ∧
      ¬ ∃ L : ℝ, Tendsto curvature (𝓝[>] (0 : ℝ)) (𝓝 L)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  rcases law with ⟨hr, _, _, _, _, _, _, _, hRejected, _⟩
  rcases quadratic_cutoff_primitive_rates_allow_oscillatory_curvature with
    ⟨ha, _, _, _, _, _, _, _, hActual, _⟩
  have h : hr = ha := Subsingleton.elim _ _
  cases h
  have heq := tendsto_nhds_unique (hRejected true) (hActual true)
  norm_num [rejected, realize] at heq

private theorem dependence : ObservationalDependence phaseSignature actual := by
  intro _
  refine ⟨(), false, true, ?_⟩
  change (1 : ℝ) / 8 ≠ 3 / 8
  norm_num

def family : Registration arena
    (type_of% @quadratic_cutoff_primitive_rates_allow_oscillatory_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_primitive_rates_allow_oscillatory_curvature, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_primitive_rates_allow_oscillatory_curvature)
    (Realization phaseSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_primitive_rates_allow_oscillatory_curvature.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffOscillatoryCurvature.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature
    (fun _ _ upper => if upper then 3 / 8 else 1 / 8) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffOscillatoryCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg",
        "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffOscillatoryCurvature
