import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity

open _root_.EqualIndegreeParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped goldenRatio

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => (equalParitySubsets N).card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {b : ℝ} (_hb : 0 < b) (_hba : b < φ) (C : ℝ),
    ∃ N : ℕ, 3 ≤ N ∧ Odd N ∧ C * b ^ N < (R.readout () () N : ℝ)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨N, _, _, hN⟩ :=
    h (b := 1) zero_lt_one Real.one_lt_goldenRatio 0
  change (0 : ℝ) * 1 ^ N < ((0 : ℕ) : ℝ) at hN
  simp at hN

def registration :
    Registration arena (type_of% (@exists_odd_card_equalParitySubsets_gt_mul_pow)) := by
  refine {
    actual := actual
    bridge := Iff.rfl
    variation := ⟨@exists_odd_card_equalParitySubsets_gt_mul_pow, rejected, rejected_fails⟩
    sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
    dependence := ?_ }
  intro i
  cases i
  refine ⟨(), (3 : ℕ), (5 : ℕ), ?_⟩
  change (equalParitySubsets 3).card ≠ (equalParitySubsets 5).card
  decide

def registration_1 :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_odd_card_equalParitySubsets_gt_mul_pow)
    (type_of% (realize signature
      (fun _ _ N => (equalParitySubsets N).card) (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str
    `EqualIndegreeParity.exists_odd_card_equalParitySubsets_gt_mul_pow
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ N => (equalParitySubsets N).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `relaxedAutoImplicit, value := .bool false }] }

end
end Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity
