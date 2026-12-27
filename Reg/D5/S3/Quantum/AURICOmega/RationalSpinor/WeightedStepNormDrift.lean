import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift
import Reg.Support.SingleDependentReadout

/-! The observation is the change of the squared norm in one step. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift
open Omega (IntRatio Quaternion)
open Omega.Calculus.MidpointDrift (RationalQuaternion AlphaStepEquation)

private abbrev zero : Omega.Int := Omega.Int.zero

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev origin : RationalQuaternion := ⟨⟨zero, zero, zero, zero⟩, Omega.Nat.zero⟩

private def vanishes (r : IntRatio) : Bool :=
  IntRatio.rec false (fun n _ => isZero n) r

namespace Drift

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (RationalQuaternion) (fun _ => RationalQuaternion) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature
    (fun _ p x => x.normSq.sub p.normSq)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => .undefined) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : Omega.Int) (d : Omega.Nat) (a x₀ x : RationalQuaternion)
    (_ : Omega.Eq a.num.w Omega.Int.zero) (_ : AlphaStepEquation p d a x₀ x),
    IntRatio.Equivalent (R.readout () x₀ x)
      ((IntRatio.one.sub (IntRatio.two.mul (IntRatio.fraction p d))).mul (x.sub x₀).normSq)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h zero Omega.Nat.zero origin origin origin Omega.rfl Omega.rfl).elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨origin, origin, ⟨Quaternion.one, Omega.Nat.zero⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg vanishes h).symm

def family : Registration arena (type_of% @weighted_step_norm_drift) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_step_norm_drift, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_step_norm_drift) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift.Drift.weighted_step_norm_drift
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift.Drift.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => x.normSq.sub p.normSq)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Drift

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift
