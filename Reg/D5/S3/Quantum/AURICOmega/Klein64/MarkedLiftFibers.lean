import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers
open _root_.D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits (ProjectiveOrbits)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature Bool ProjectiveOrbits (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ full p => fiberSize full p) (fun e => nomatch e)

private def constantOne : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ full : Bool,
    (∀ p : ProjectiveOrbits full,
      r.readout () full p = 0 ∨ fiberSize full p = 2 ∨ fiberSize full p = 4) ∧
    (countClassesWith full 0, countClassesWith full 2, countClassesWith full 4) =
      (if full then (2,2,7) else (2,2,10)) ∧
    liftableCount full = (if full then 9 else 12)

private theorem two_sizes (full : Bool) :
    Nonempty {p : ProjectiveOrbits full // fiberSize full p = 0} ∧
    Nonempty {p : ProjectiveOrbits full // fiberSize full p = 2} := by
  have a := congrArg Prod.fst (marked_lift_fibers full).2.1
  have b := congrArg (Prod.fst ∘ Prod.snd) (marked_lift_fibers full).2.1
  have h0 : 0 < countClassesWith full 0 := by
    cases full <;> simp at a <;> omega
  have h2 : 0 < countClassesWith full 2 := by
    cases full <;> simp at b <;> omega
  exact ⟨(Nat.card_pos_iff.mp h0).1, (Nat.card_pos_iff.mp h2).1⟩

private theorem rejects_constant : ¬ arena.Law constantOne := by
  intro law
  obtain ⟨p⟩ := (two_sizes false).1
  have h := (law false).1 p.val
  change (1 : Nat) = 0 ∨ fiberSize false p.val = 2 ∨ fiberSize false p.val = 4 at h
  simp [p.property] at h

def family : Registration arena (type_of% (@marked_lift_fibers)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨marked_lift_fibers, constantOne, rejects_constant⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantOne rejects_constant
  dependence := by
    rintro ⟨⟩
    obtain ⟨⟨p⟩,⟨q⟩⟩ := two_sizes false
    refine ⟨false,p.val,q.val,?_⟩
    change fiberSize false p.val ≠ fiberSize false q.val
    rw [p.property,q.property]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marked_lift_fibers) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers.marked_lift_fibers.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ full p => fiberSize full p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","fn","arg","body","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64.MarkedLiftFibers
