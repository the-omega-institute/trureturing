import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion
import Reg.Support.UniverseSingleReadout

/-! The observation is the signed fidelity of the two arguments before the multiplication. The
equation of motions is stated with core integer products and has no registration here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion
open Omega (IntRatio PythSpinor)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private def isZeroRatio (r : IntRatio) : Bool :=
  IntRatio.rec false (fun n _ => isZero n) r

namespace Invariance

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (PythSpinor)
    (fun _ => PythSpinor) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => PythSpinor.kappa_spin p x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (IntRatio.ofInt Omega.Int.zero)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p q x y : PythSpinor,
    IntRatio.Equivalent
      (PythSpinor.kappa_spin ((p.mul x).mul q) ((p.mul y).mul q)) (R.readout () x y)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (h PythSpinor.one PythSpinor.one PythSpinor.one PythSpinor.one)))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨PythSpinor.one, PythSpinor.one, PythSpinor.antipode, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroRatio h)

def family : Registration arena (type_of% @kappa_spin_two_sided_invariant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kappa_spin_two_sided_invariant, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kappa_spin_two_sided_invariant) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion.Invariance.kappa_spin_two_sided_invariant
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion.Invariance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => PythSpinor.kappa_spin p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Invariance

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.TwoSidedMotion
