import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate

open _root_.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (sensitivity)

set_option autoImplicit false
noncomputable section

namespace RowsChecked

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Col) (fun _ => Int)

def actual : Realization signature :=
  realize signature (fun _ _ b => initial b) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ b : Col, checkRowAtInitial b (R.readout () () b) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h6 : checkRowAtInitial 6 0 = true := h 6
  have hzero : checkRowAtInitial 6 0 = false := by decide
  rw [hzero] at h6
  cases h6

def source : Registration arena (type_of% @rows_checked) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rows_checked, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨(), 6, 15, ?_⟩
    change initial 6 ≠ initial 15
    have h6 : initial 6 = 4 := by decide
    have h15 : initial 15 = 8 := by decide
    rw [h6, h15]
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rows_checked) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate.RowsChecked.unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => initial b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowsChecked

namespace LowerWord

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Col (fun _ => List Col) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ first tail => cost (first :: tail)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {first : Col} {tail : List Col}, Complete first tail →
    49 ≤ tail.length + 1 →
    2 * (tail.length + 1) - ((tail.length + 1) - 9) / 10 ≤ R.readout () first tail

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨first, tail, hcomplete, hlen, _⟩ := upper_word 49 (by decide)
  have hz : 2 * (tail.length + 1) - ((tail.length + 1) - 9) / 10 ≤ (0 : ℕ) :=
    h hcomplete (by omega)
  rw [hlen] at hz
  norm_num at hz

def source : Registration arena (type_of% @lower_word) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lower_word, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨0, [], [80], by decide⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lower_word) (Realization signature) Col Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate.LowerWord.unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ first tail => cost (first :: tail)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowerWord

namespace UpperWord

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => 2 * n - (n - 9) / 10) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 49 ≤ n →
    ∃ first tail, Complete first tail ∧ tail.length + 1 = n ∧
      cost (first :: tail) = R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨first, tail, hcomplete, hlen, hcost⟩ := h 49 (by decide)
  change cost (first :: tail) = 0 at hcost
  have hlower := lower_word hcomplete (by omega)
  rw [hlen, hcost] at hlower
  norm_num at hlower

def source : Registration arena (type_of% @upper_word) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨upper_word, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨(), 49, 50, by decide⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@upper_word) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate.UpperWord.unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => 2 * n - (n - 9) / 10) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UpperWord

end
end Reg.D5.S3.Combinatorics.Graph.Domination.LeeLiuFourRowCertificate
