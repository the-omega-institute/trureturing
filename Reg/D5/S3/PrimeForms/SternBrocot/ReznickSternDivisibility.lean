import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility

/-! Source-bound audit of the cardinality readout in Reznick's conjecture. -/

namespace Reg.D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility

open _root_.D5.S3.PrimeForms.SternBrocot.AdamsonSternFareyInverse (stern stern_zero)
open _root_.D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : ℕ, R.readout () () ((Finset.range (2 ^ r)).filter (fun n => 22 ∣ stern n)) =
    ((Finset.range (2 ^ r)).filter (fun n => 27 ∣ stern n)).card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0
  change 0 = ((Finset.range 1).filter (fun n => 27 ∣ stern n)).card at h0
  simpa [Finset.range_one, Finset.filter_singleton, stern_zero] using h0

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), ∅, {0}, by simp [actual, realize]⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility.result.__information_unit
  realizationName := `Reg.D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility
