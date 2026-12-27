import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
import Reg.Support.UniverseSingleReadout

/-! Observations of the squared norm after a step and of the fidelities of its first half. The
rejected families have the value zero and are refuted by the step with generator zero from one to
one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
open Omega (IntRatio Quaternion)
open Omega.Calculus.MidpointDrift (RationalQuaternion AlphaStepEquation CayleyStepEquation
  signedFidelity fullStep)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private def isZeroRatio (r : IntRatio) : Bool :=
  IntRatio.rec false (fun n _ => isZero n) r

private abbrev origin : RationalQuaternion :=
  ⟨⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩, Omega.Nat.zero⟩

private abbrev one : RationalQuaternion := ⟨Quaternion.one, Omega.Nat.zero⟩

private abbrev minusOne : RationalQuaternion :=
  ⟨⟨Omega.Int.negSucc Omega.Nat.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩,
    Omega.Nat.zero⟩

private theorem one_nonzero : Quaternion.one.Nonzero := fun h =>
  Bool.false_ne_true (congrArg isZero (nativeEq h.left))

namespace NormRatio

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => RationalQuaternion) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ _ x => x.normSq)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (IntRatio.ofInt Omega.Int.zero)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : Omega.Int) (d : Omega.Nat) (a x₀ x : RationalQuaternion)
    (_ : Omega.Eq a.num.w Omega.Int.zero) (_ : AlphaStepEquation p d a x₀ x),
    let α := IntRatio.fraction p d
    let β := IntRatio.one.sub α
    IntRatio.Equivalent (R.readout () () x)
      (((IntRatio.one.add ((β.mul β).mul a.normSq)).mul
        (IntRatio.one.add ((α.mul α).mul a.normSq)).inv).mul x₀.normSq)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (h Omega.Int.zero Omega.Nat.zero origin one one Omega.rfl Omega.rfl))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), one, origin, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroRatio h)

def family : Registration arena (type_of% @weighted_step_norm_ratio) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_step_norm_ratio, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_step_norm_ratio) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps.NormRatio.weighted_step_norm_ratio
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps.NormRatio.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x.normSq)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormRatio

namespace Projective

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (RationalQuaternion)
    (fun _ => RationalQuaternion) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => Omega.Ternion.kappa p.num x.num)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (IntRatio.ofInt Omega.Int.zero)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (σ x₀ x : RationalQuaternion)
    (_ : Omega.Eq σ.num.w Omega.Int.zero) (_ : x₀.num.Nonzero) (_ : CayleyStepEquation σ x₀ x),
    let k := (IntRatio.one.sub σ.normSq).mul (IntRatio.one.add σ.normSq).inv
    Omega.And (IntRatio.Equivalent (R.readout () x₀ x) (k.mul k))
      (IntRatio.Equivalent
        (Omega.Ternion.kappa x.num (Omega.Ternion.triad x.num x₀.num x.num)) (k.mul k))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (h origin one one Omega.rfl one_nonzero Omega.rfl).left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨one, one, ⟨⟨Omega.Int.zero, Omega.Int.one, Omega.Int.zero, Omega.Int.zero⟩,
    Omega.Nat.zero⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroRatio h)

def family : Registration arena (type_of% @midpoint_projective_half_steps) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@midpoint_projective_half_steps, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@midpoint_projective_half_steps) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps.Projective.midpoint_projective_half_steps
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps.Projective.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => Omega.Ternion.kappa p.num x.num)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Projective

namespace Signed

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (RationalQuaternion)
    (fun _ => RationalQuaternion) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => signedFidelity p x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (IntRatio.ofInt Omega.Int.zero)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (σ x₀ x : RationalQuaternion)
    (_ : Omega.Eq σ.num.w Omega.Int.zero) (_ : x₀.IsUnit) (_ : CayleyStepEquation σ x₀ x),
    let k := (IntRatio.one.add σ.normSq).inv
    Omega.And (IntRatio.Equivalent (R.readout () x₀ x) k)
      (IntRatio.Equivalent (signedFidelity x (fullStep x₀ x)) k)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (h origin one one Omega.rfl Omega.rfl Omega.rfl).left)).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨one, one, minusOne, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroRatio h)

def family : Registration arena (type_of% @midpoint_signed_half_steps) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@midpoint_signed_half_steps, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@midpoint_signed_half_steps) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps.Signed.midpoint_signed_half_steps
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps.Signed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => signedFidelity p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Signed

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
