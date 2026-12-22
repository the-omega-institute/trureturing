import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the right curvature at the loss of the lower tail. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open LeanInformationAudit MeasureTheory Filter Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev budgetSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization budgetSignature :=
  realize budgetSignature (fun _ _ B => B / 2) (fun e => nomatch e)

private def rejected : Realization budgetSignature :=
  realize budgetSignature (fun _ _ B => B / 2 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := budgetSignature
  Law O := ∀ {f : ℝ → ℝ} (_ : ContinuousOn f (Icc (-1 : ℝ) 1))
    (_ : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < f x) {C : FiniteMeasure ℝ}
    (_ : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B : ℝ} (_ : r ∈ Ioo (-1 : ℝ) 1) (_ : (C : Measure ℝ).real (Ioc r 1) = B),
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
      HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
      HasDerivWithinAt (deriv H)
        (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
      HasDerivWithinAt (deriv H) (O.readout () () B) (Ioi b) b ∧
      B / 2 < B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let f : ℝ → ℝ := fun _ => 1
  let hc : Continuous f := continuous_const
  let C := densityCap hc
  let B := (C : Measure ℝ).real (Ioc (0 : ℝ) 1)
  have hp (x : ℝ) (_ : x ∈ Icc (-1 : ℝ) 1) : 0 < f x := by norm_num [f]
  have hr : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hfalse := law (f := f) hc.continuousOn hp (C := C) rfl (B := B) hr rfl
  have htrue := quadratic_cutoff_boundary (f := f) hc.continuousOn hp (C := C) rfl (B := B) hr rfl
  have huniq := uniqueDiffWithinAt_Ioi (1 - (0 : ℝ))
  have heq := (hfalse.2.2.2.1.derivWithin huniq).symm.trans
    (htrue.2.2.2.1.derivWithin huniq)
  change B / 2 + 1 = B / 2 at heq
  linarith

private theorem dependence : ObservationalDependence budgetSignature actual := by
  intro _
  refine ⟨(), 0, 2, ?_⟩
  change (0 : ℝ) / 2 ≠ 2 / 2
  norm_num

def family : Registration arena (type_of% @quadratic_cutoff_boundary) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_boundary, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_boundary) (Realization budgetSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_boundary.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ B => B / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Nonnegative

private abbrev arena : Arena where
  signature := budgetSignature
  Law O := ∀ {f : ℝ → ℝ} (_ : ContinuousOn f (Icc (-1 : ℝ) 1))
    (_ : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x)
    {C : FiniteMeasure ℝ}
    (_ : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B : ℝ} (_ : r ∈ Ioo (-1 : ℝ) 1) (_ : 0 < f r)
    (_ : (C : Measure ℝ).real (Ioc r 1) = B),
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
      HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
      HasDerivWithinAt (deriv H)
        (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
      HasDerivWithinAt (deriv H) (B / 2) (Ioi b) b ∧
      (ContDiffAt ℝ 2 H b ↔ f (-1) = 0) ∧
      (f (-1) = 0 → HasDerivAt (deriv H) (O.readout () () B) b)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let f : ℝ → ℝ := fun x => 1 + x
  have hf : Continuous f := continuous_const.add continuous_id
  let C := densityCap hf
  let B := (C : Measure ℝ).real (Ioc (0 : ℝ) 1)
  have hn (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ f x := by
    dsimp [f]
    linarith [hx.1]
  have hr : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hpos : 0 < f 0 := by norm_num [f]
  have hz : f (-1) = 0 := by norm_num [f]
  have hfalse := law (f := f) hf.continuousOn hn (C := C) rfl (B := B) hr hpos rfl
  have htrue := quadratic_cutoff_boundary_nonnegative (f := f) hf.continuousOn hn
    (C := C) rfl (B := B) hr hpos rfl
  have heq := (hfalse.2.2.2.2.2 hz).unique (htrue.2.2.2.2.2 hz)
  change B / 2 + 1 = B / 2 at heq
  linarith

def family : Registration arena (type_of% @quadratic_cutoff_boundary_nonnegative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_boundary_nonnegative, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_boundary_nonnegative) (Realization budgetSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.quadratic_cutoff_boundary_nonnegative.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary.Nonnegative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ B => B / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nonnegative

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary
