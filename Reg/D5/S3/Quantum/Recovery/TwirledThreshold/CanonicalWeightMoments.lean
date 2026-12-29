import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
import Reg.Support.SingleDependentReadout

/-! Source-bound four-slot registrations for the canonical Petz twirling density moments. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actualEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejectedEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x + 1 = y) (fun e => nomatch e)

private theorem dependenceEq : ObservationalDependence scalarSignature actualEq := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num [actualEq, realize] at h0

namespace CosineTransform

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ ω : ℝ, R.readout () () (∫ t : ℝ, beta0 t * Real.cos (ω * t))
    (if ω = 0 then 1 else ω / Real.sinh ω)

private theorem rejectedLaw : ¬ arena.Law rejectedEq := by
  intro h
  have h0 := integral_beta0_mul_cos 0
  have hb := h 0
  change (∫ t : ℝ, beta0 t * Real.cos (0 * t)) + 1 =
    (if (0 : ℝ) = 0 then 1 else 0 / Real.sinh 0) at hb
  linarith

def family : Registration arena (type_of% @integral_beta0_mul_cos) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@integral_beta0_mul_cos, rejectedEq, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedEq rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_beta0_mul_cos) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments.integral_beta0_mul_cos.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments.CosineTransform.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosineTransform

namespace UnitMass

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := R.readout () () (∫ t : ℝ, beta0 t) 1

private theorem rejectedLaw : ¬ arena.Law rejectedEq := by
  intro h
  have h0 := integral_beta0
  change (∫ t : ℝ, beta0 t) + 1 = 1 at h
  linarith

def family : Registration arena (type_of% @integral_beta0) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@integral_beta0, rejectedEq, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedEq rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_beta0) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments.integral_beta0.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments.UnitMass.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnitMass

namespace SecondMoment

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := R.readout () () (∫ t : ℝ, t ^ 2 * beta0 t) (1 / 3)

private theorem rejectedLaw : ¬ arena.Law rejectedEq := by
  intro h
  have h0 := integral_sq_mul_beta0
  change (∫ t : ℝ, t ^ 2 * beta0 t) + 1 = 1 / 3 at h
  linarith

def family : Registration arena (type_of% @integral_sq_mul_beta0) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@integral_sq_mul_beta0, rejectedEq, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedEq rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_sq_mul_beta0) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments.integral_sq_mul_beta0.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments.SecondMoment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SecondMoment

end Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
