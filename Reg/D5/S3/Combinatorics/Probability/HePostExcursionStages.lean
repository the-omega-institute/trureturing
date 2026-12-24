import D5.S3.Combinatorics.Probability.HePostExcursionStages
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for the excursion sum and the exact two-run limit. -/

namespace Reg.D5.S3.Combinatorics.Probability.HePostExcursionStages

open _root_.D5.S3.Combinatorics.Probability.HePostGreedyQueue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace ExactLimit

private abbrev Parameters := Σ _ : Bool, Σ _ : ℕ, ℕ

private abbrev signature : Signature := SingleDependentReadout.signature Parameters
  (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature := realize signature
  (fun _ p t => q (2 * t + p.2.1 + p.2.2) (twoRuns p.1 p.2.1 p.2.2) / q (2 * t) [])
  (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (bit : Bool) (a b : ℕ) (_ : 0 < a),
    Tendsto (fun t : ℕ => R.readout () ⟨bit, a, b⟩ t) atTop
      (𝓝 (∑' h : ℕ, (h : ℝ) ^ (a - 1) * ((h : ℝ) + 1) ^ b /
        (((h : ℝ) + 1) ^ a * ((h : ℝ) + 2) ^ (b + 1))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law false 1 0 Nat.one_pos
  change Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (∑' h, stageContribution h 1 0)) at h
  have hnonneg : 0 ≤ ∑' h, stageContribution h 1 0 :=
    tsum_nonneg fun h => by unfold stageContribution; positivity
  have heq : (-1 : ℝ) = ∑' h, stageContribution h 1 0 :=
    tendsto_nhds_unique tendsto_const_nhds h
  linarith

private theorem empty_at_two :
    IsEmpty (Ending 2 (twoRuns false 2 0)) := by
  constructor
  rintro ⟨⟨xs, hlen⟩, hrun⟩
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · cases x <;> cases y <;> simp [twoRuns, run, step] at hrun
  · simp at hlen

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨false, 2, 0⟩, 0, 1, ?_⟩
  change q 2 (twoRuns false 2 0) / q 0 [] ≠ q 4 (twoRuns false 2 0) / q 2 []
  let := empty_at_two
  have hz : q 2 (twoRuns false 2 0) = 0 := by
    rw [q, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
  let : Nonempty (Ending 4 (twoRuns false 2 0)) :=
    ⟨⟨⟨[true, false, false, true], rfl⟩, rfl⟩⟩
  have hp : 0 < q 4 (twoRuns false 2 0) := by
    unfold q
    exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (by positivity)
  have hd : 0 < q 2 [] := by
    change 0 < q (2 * 1) []
    rw [q, card_ending_empty]
    norm_num [Nat.choose]
  rw [hz, zero_div]
  exact (div_pos hp hd).ne

def evidence : Registration arena (type_of% @tendsto_twoRuns) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_twoRuns, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_twoRuns) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.tendsto_twoRuns.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostExcursionStages.ExactLimit.evidence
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
    owner := `D5.S3.Combinatorics.Probability.HePostExcursionStages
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

end ExactLimit

namespace ExcursionSum

private abbrev signature : Signature := SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
  (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature := realize signature
  (fun _ p h => stageContribution h p.1 p.2) (fun e => nomatch e)

private def rejected : Realization signature := realize signature
  (fun _ _ h => if h = 0 then -1 else 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (bit : Bool) (a b : ℕ) (_ : 0 < a),
    (∑' j, r j (twoRuns bit a b)) = ∑' h : ℕ, R.readout () ⟨a, b⟩ h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law false 1 0 Nat.one_pos
  change (∑' j, r j (twoRuns false 1 0)) = ∑' h : ℕ, if h = 0 then (-1 : ℝ) else 0 at h
  rw [tsum_ite_eq] at h
  have hnonneg : 0 ≤ ∑' j, r j (twoRuns false 1 0) :=
    tsum_nonneg fun j => by unfold r; positivity
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change stageContribution 0 1 0 ≠ stageContribution 1 1 0
  norm_num [stageContribution]

def evidence : Registration arena (type_of% @tsum_excursion_twoRuns) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tsum_excursion_twoRuns, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tsum_excursion_twoRuns) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.tsum_excursion_twoRuns.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostExcursionStages.ExcursionSum.evidence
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
    owner := `D5.S3.Combinatorics.Probability.HePostExcursionStages
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExcursionSum

end
end Reg.D5.S3.Combinatorics.Probability.HePostExcursionStages
