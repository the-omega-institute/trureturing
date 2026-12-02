import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Dependent readouts of the literal at - most - one counts. -/
namespace Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport

open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (literalCount)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (stripGraph)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Transport

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ h w => sumTwoAtMostOne h w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun i p x => actual.readout i p x + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n k : ℕ,
    (∀ d, sumTwoCount n k d = literalCount (q := 3) (horizontal k) (diagonals k) d (n + 1)) ∧
    R.readout () n k =
      Nat.card ((stripGraph true n k).Coloring (Fin 3)) + sumTwoCount n k 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h 0 0).2
  have ha := (transport 0 0).2
  simp only [rejected, actual, realize] at hb
  omega

def family : Registration arena (type_of% @transport) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transport, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro ⟨⟩
    refine ⟨0, 0, 1, ?_⟩
    change sumTwoAtMostOne 0 0 ≠ sumTwoAtMostOne 0 1
    decide +kernel

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transport) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport.Transport.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ h w => sumTwoAtMostOne h w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
    definition := none
    coordinates := #[0]
    readouts := #[{ path := #["body", "body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transport

namespace WidthOne

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ h => sumTwoAtMostOne h 0) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun i p x => actual.readout i p x + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, sumTwoCount n 0 1 = 0 ∧ R.readout () () n = 3 ^ (n + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h 0).2
  have ha := (width_one 0).2
  simp only [rejected, actual, realize] at hb
  omega

def family : Registration arena (type_of% @width_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@width_one, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    change sumTwoAtMostOne 0 0 ≠ sumTwoAtMostOne 1 0
    rw [(width_one 0).2, (width_one 1).2]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@width_one) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport.WidthOne.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => sumTwoAtMostOne h 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
    definition := none
    coordinates := #[]
    readouts := #[{ path := #["body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["fn", "arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WidthOne

namespace OneRow

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ w => sumTwoAtMostOne 0 w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun i p x => actual.readout i p x + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ,
    sumTwoCount 0 (k + 1) 1 = 3 * (k + 1) * 2 ^ k ∧
    R.readout () () (k + 1) = 3 * (k + 3) * 2 ^ k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h 0).2
  have ha := (one_row 0).2
  simp only [rejected, actual, realize] at hb
  omega

def family : Registration arena (type_of% @one_row) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_row, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro ⟨⟩
    refine ⟨(), 1, 2, ?_⟩
    change sumTwoAtMostOne 0 (0 + 1) ≠ sumTwoAtMostOne 0 (1 + 1)
    rw [(one_row 0).2, (one_row 1).2]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@one_row) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport.OneRow.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => sumTwoAtMostOne 0 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
    definition := none
    coordinates := #[]
    readouts := #[{ path := #["body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneRow

namespace Recurrence

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ w => sumTwoAtMostOne 0 w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun i p x => actual.readout i p x + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ,
    sumTwoCount 0 (k + 2) 1 = 4 * sumTwoCount 0 (k + 1) 1 - 4 * sumTwoCount 0 k 1 ∧
    R.readout () () (k + 2) = 4 * sumTwoAtMostOne 0 (k + 1) - 4 * sumTwoAtMostOne 0 k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h 0).2
  have ha := (one_row_recurrence 0).2
  simp only [rejected, actual, realize] at hb
  omega

def family : Registration arena (type_of% @one_row_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_row_recurrence, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro ⟨⟩
    refine ⟨(), 2, 3, ?_⟩
    change sumTwoAtMostOne 0 (1 + 1) ≠ sumTwoAtMostOne 0 (2 + 1)
    rw [(one_row 1).2, (one_row 2).2]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@one_row_recurrence) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport.Recurrence.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => sumTwoAtMostOne 0 w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
    definition := none
    coordinates := #[]
    readouts := #[{ path := #["body", "arg", "fn", "arg"]
                    stateBinder := 0
                    functionOperand := false
                    stateOperand := some #["arg"]
                    booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recurrence

end
end Reg.D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
