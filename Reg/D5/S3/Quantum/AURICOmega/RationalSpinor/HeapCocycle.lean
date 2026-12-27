import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle
import Reg.Support.SingleDependentReadout

/-! The observation is the product of the two left factors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle
open Omega (PythSpinor)

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isNegative (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun _ => false) (fun _ => true) n

namespace Cocycle

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : PythSpinor, PythSpinor) (fun _ => PythSpinor) (fun _ => PythSpinor)

def actual : Realization signature :=
  realize signature
    (fun _ p x => (x.mul p.2.conj).mul (p.2.mul p.1.conj))
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => PythSpinor.antipode) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p q t : PythSpinor,
    PythSpinor.Equivalent (R.readout () ⟨p, q⟩ t) (t.mul p.conj)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg (fun c : Omega.Quaternion => isNegative c.w)
    (nativeEq (h PythSpinor.one PythSpinor.one PythSpinor.one))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨PythSpinor.one, PythSpinor.one⟩, PythSpinor.one, PythSpinor.antipode, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun c : PythSpinor => isNegative c.num.w) h)

def family : Registration arena (type_of% @left_factor_cocycle) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@left_factor_cocycle, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@left_factor_cocycle) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle.Cocycle.left_factor_cocycle
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle.Cocycle.family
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
    (fun _ p x => (x.mul p.2.conj).mul (p.2.mul p.1.conj))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cocycle

end Reg.D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle
