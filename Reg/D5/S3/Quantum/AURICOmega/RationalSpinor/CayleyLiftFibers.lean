import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers
import Reg.Support.UniverseSingleReadout

/-! The observation is the first coordinate of an input of the lift. The statement about
surjectivity contains a core integer sum and has no registration here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers
open Omega (PythSpinor Quaternion)
open Omega.Ternion (RayEquiv)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private def isNegative (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun _ => false) (fun _ => true) n

private abbrev zero : Quaternion :=
  ⟨Omega.Int.zero, Omega.Int.zero, Omega.Int.zero, Omega.Int.zero⟩

private theorem one_nonzero : Quaternion.one.Nonzero := fun h =>
  Bool.false_ne_true (congrArg isZero (nativeEq h.left))

namespace Fibers

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Quaternion) (fun _ => Omega.Int)

def actual : Realization signature :=
  realize signature (fun _ _ x => x.w)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => Omega.Int.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : Quaternion) (hp : p.Nonzero),
    Omega.And
      (Omega.Eq (R.readout () () p) Omega.Int.zero →
        PythSpinor.Equivalent (PythSpinor.Phi p.w p.x p.y p.z hp) PythSpinor.antipode)
      (∀ (q : Quaternion) (hq : q.Nonzero),
        Omega.Iff
          (PythSpinor.Equivalent (PythSpinor.Phi p.w p.x p.y p.z hp)
            (PythSpinor.Phi q.w q.x q.y q.z hq))
          (Omega.Or (RayEquiv p q)
            (Omega.And (Omega.Eq p.w Omega.Int.zero) (Omega.Eq q.w Omega.Int.zero))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg (fun c : Quaternion => isNegative c.w)
    (nativeEq ((h Quaternion.one one_nonzero).left Omega.rfl)))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Quaternion.one, zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZero h)

def family : Registration arena (type_of% @cayley_lift_fibers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cayley_lift_fibers, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_lift_fibers) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers.Fibers.cayley_lift_fibers
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers.Fibers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x.w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fibers

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.CayleyLiftFibers
