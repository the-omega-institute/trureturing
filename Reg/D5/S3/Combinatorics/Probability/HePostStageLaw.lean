import D5.S3.Combinatorics.Probability.HePostStageLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for the weighted exit and visit series. -/

namespace Reg.D5.S3.Combinatorics.Probability.HePostStageLaw

open _root_.D5.S3.Combinatorics.Probability.HePostGreedyQueue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

namespace StageExitWeights

private abbrev signature : Signature := SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
  (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature := realize signature
  (fun _ p l => lengthMass p.1 l * exitMass l (p.2 + 1)) (fun e => nomatch e)

private def rejected : Realization signature := realize signature
  (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ h k : ℕ, HasSum (fun l : ℕ => R.readout () ⟨h, k⟩ l) (lengthMass (h + 1) k)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law 0 0
  change HasSum (fun _ : ℕ => (0 : ℝ)) (lengthMass 1 0) at h
  have hz := (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0).unique h
  norm_num [lengthMass] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, 0, 1, ?_⟩
  change lengthMass 0 0 * exitMass 0 1 ≠ lengthMass 0 1 * exitMass 1 1
  norm_num [lengthMass, exitMass]

def evidence : Registration arena (type_of% @hasSum_lengthMass_mul_exitMass) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasSum_lengthMass_mul_exitMass, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasSum_lengthMass_mul_exitMass) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.hasSum_lengthMass_mul_exitMass.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostStageLaw.StageExitWeights.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.HePostStageLaw
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "fn", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StageExitWeights

namespace StageVisitWeights

private abbrev signature : Signature := SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : ℕ, ℕ)
  (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature := realize signature
  (fun _ p d => (1 / 2 : ℝ) * lengthMass p.1 (p.2.1 - 1 + d) * visitMass d p.2.2)
  (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (h a b : ℕ) (_ : 0 < a),
    HasSum (fun d : ℕ => R.readout () ⟨h, a, b⟩ d) (stageContribution h a b)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law 0 1 0 Nat.one_pos
  change HasSum (fun _ : ℕ => (0 : ℝ)) (stageContribution 0 1 0) at h
  have hz := (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0).unique h
  norm_num [stageContribution] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 1, 0⟩, 0, 1, ?_⟩
  change (1 / 2 : ℝ) * lengthMass 0 0 * visitMass 0 0 ≠
    (1 / 2 : ℝ) * lengthMass 0 1 * visitMass 1 0
  norm_num [lengthMass, visitMass]

def evidence : Registration arena (type_of% @hasSum_lengthMass_mul_visitMass) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasSum_lengthMass_mul_visitMass, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasSum_lengthMass_mul_visitMass) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.hasSum_lengthMass_mul_visitMass.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostStageLaw.StageVisitWeights.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Probability.HePostStageLaw
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StageVisitWeights

end
end Reg.D5.S3.Combinatorics.Probability.HePostStageLaw
