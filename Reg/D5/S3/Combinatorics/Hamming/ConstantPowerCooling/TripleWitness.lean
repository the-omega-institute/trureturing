import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TripleWitness
import Reg.Support.SingleDependentReadout

/-! A source-bound observation of the first six-set. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane

noncomputable section

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TripleWitness

namespace SharedTriple

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset (Finset ℕ))
    (fun _ => Finset (Finset ℕ))

def actual : Realization signature :=
  realize signature (fun _ _ T => T) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∃ A B : Finset (Finset ℕ), (R.readout () () A).card = 6 ∧ B.card = 6 ∧
      A ⊆ exampleDesign ∧ B ⊆ exampleDesign ∧ OddUses A ∧ OddUses B ∧ (A ∩ B).card = 3

theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨A,B,h,_⟩
  change (∅ : Finset (Finset ℕ)).card = 6 at h
  contradiction

theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨A,_,h,_⟩ := triple_witness
  refine ⟨(), A, ∅, ?_⟩
  change A ≠ ∅
  intro e
  rw [e,Finset.card_empty] at h
  contradiction

def source_registration : Registration arena
    (∃ A B : Finset (Finset ℕ), A.card = 6 ∧ B.card = 6 ∧
      A ⊆ exampleDesign ∧ B ⊆ exampleDesign ∧ OddUses A ∧ OddUses B ∧ (A ∩ B).card = 3)
    where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨triple_witness, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@triple_witness) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TripleWitness.SharedTriple.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TripleWitness.SharedTriple.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TripleWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end SharedTriple

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TripleWitness
