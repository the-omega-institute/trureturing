import D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation
open _root_.D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Gate) (fun _ => ℕ)
private abbrev arena : Arena where
  signature := signature
  Law r := ∀ first second target : Gate,
    (r.readout () () first * address second = address target ∧
      ∀ q, action second (action first q) = action target q) ↔
    cycleTriple (left first) (left second) (left target) ∧
      cycleTriple (right first) (right second) (right target)
private def actual : Realization signature :=
  realize signature (fun _ _ g => address g) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)
private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have ht : cycleTriple (left 27) (left 54) (left 18) ∧ cycleTriple (right 27) (right 54) (right 18) :=
    ⟨Or.inl rfl, Or.inl rfl⟩
  have eq := ((h 27 54 18).mpr ht).1
  exact (by decide +kernel : ¬ (1 * address 54 = address 18)) eq
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 27, 54, ?_⟩
  change address 27 ≠ address 54
  decide +kernel

def source : Registration arena (type_of% (@register_splice_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@register_splice_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@register_splice_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice.register_splice_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ g => address g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice
