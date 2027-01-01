import D5.S3.Arith.Multinomial.UnitCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The observed nonzero-position count retains the entire natural-list criterion. -/

namespace Reg.D5.S3.Arith.Multinomial.UnitCriterion

open _root_.D5.S3.Arith.Multinomial.UnitCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => List ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ l => (l.filter (· ≠ 0)).length) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ l : List ℕ, l.multinomial = 1 ↔ R.readout () () l ≤ 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hunit := (h [1, 1]).mpr (by decide)
  have hlength := (multinomial_eq_one_iff [1, 1]).mp hunit
  norm_num at hlength

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  exact ⟨(), [], [1], by decide⟩

def family : Registration arena (type_of% @multinomial_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@multinomial_eq_one_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@multinomial_eq_one_iff) (Realization sig) Unit Unit where
  unitName := ((`D5.S3.Arith.Multinomial.UnitCriterion).str
    "multinomial_eq_one_iff").str "__information_unit"
  realizationName := `Reg.D5.S3.Arith.Multinomial.UnitCriterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ l => (l.filter (· ≠ 0)).length)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Multinomial.UnitCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.Multinomial.UnitCriterion
