import D5.S3.Combinatorics.Probability.HePostRenewalLimit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for summability and the renewal limit. -/

namespace Reg.D5.S3.Combinatorics.Probability.HePostRenewalLimit

open _root_.D5.S3.Combinatorics.Probability.HePostGreedyQueue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

private abbrev signature : Signature :=
  SingleDependentReadout.signature (List Bool) (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ queue j => r j queue) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨twoRuns false 2 0, 0, 1, ?_⟩
  let : IsEmpty (Ending 2 (twoRuns false 2 0)) := by
    constructor
    rintro ⟨⟨xs, hlen⟩, hrun⟩
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · cases x <;> cases y <;> simp [twoRuns, run, step] at hrun
    · simp at hlen
  let : IsEmpty (ExcursionEnding 2 (twoRuns false 2 0)) :=
    ⟨fun x => isEmptyElim (⟨x.val, x.property.1⟩ : Ending 2 (twoRuns false 2 0))⟩
  have hzero : r 0 (twoRuns false 2 0) = 0 := by
    change (Nat.card (ExcursionEnding 2 (twoRuns false 2 0)) : ℝ) / 2 ^ (2 : ℕ) = 0
    simp
  let : Nonempty (ExcursionEnding 4 (twoRuns false 2 0)) := by
    refine ⟨⟨⟨[true, false, false, true], rfl⟩, rfl, ?_⟩⟩
    intro pre hpre hne
    obtain ⟨suf, hsuf⟩ := hpre
    rcases pre with _ | ⟨w, _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩⟩
    · exact (hne rfl).elim
    · simp at hsuf
      simp [run, step, hsuf.1]
    · simp at hsuf
      obtain ⟨rfl, rfl, _⟩ := hsuf
      decide
    · simp at hsuf
      obtain ⟨rfl, rfl, rfl, _⟩ := hsuf
      decide
    · simp at hsuf
      obtain ⟨rfl, rfl, rfl, rfl, hz, _⟩ := hsuf
      subst zs
      decide
  have hpos : 0 < r 1 (twoRuns false 2 0) := by
    change 0 < (Nat.card (ExcursionEnding 4 (twoRuns false 2 0)) : ℝ) / 2 ^ (4 : ℕ)
    exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (by positivity)
  change r 0 (twoRuns false 2 0) ≠ r 1 (twoRuns false 2 0)
  rw [hzero]
  exact hpos.ne

namespace ExcursionSummability

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (queue : List Bool) (_ : queue ≠ []),
    Summable (fun j : ℕ => R.readout () queue j)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law [false] (by decide)
  change Summable (fun _ : ℕ => (1 : ℝ)) at h
  let : Finite ℕ := Finite.of_summable_const zero_lt_one h
  exact not_finite ℕ

def evidence : Registration arena (type_of% @summable_r) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨summable_r, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@summable_r) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.summable_r.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostRenewalLimit.ExcursionSummability.evidence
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
    owner := `D5.S3.Combinatorics.Probability.HePostRenewalLimit
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExcursionSummability

namespace RenewalLimit

private def rejected : Realization signature :=
  realize signature (fun _ _ j => if j = 0 then -1 else 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (queue : List Bool) (_ : queue ≠ []),
    Tendsto (fun t => q (2 * t + queue.length) queue / u t) atTop
      (𝓝 (∑' j : ℕ, R.readout () queue j))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hn : [false] ≠ [] := by decide
  have h := law [false] hn
  change Tendsto (fun t => q (2 * t + 1) [false] / u t) atTop
    (𝓝 (∑' j : ℕ, if j = 0 then (-1 : ℝ) else 0)) at h
  rw [tsum_ite_eq] at h
  have heq := tendsto_nhds_unique (tendsto_normalized_queue [false] hn) h
  have hnonneg : 0 ≤ ∑' j, r j [false] := tsum_nonneg fun j => by unfold r; positivity
  linarith

def evidence : Registration arena (type_of% @tendsto_normalized_queue) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_normalized_queue, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_normalized_queue) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Probability.HePostGreedyQueue.tendsto_normalized_queue.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Probability.HePostRenewalLimit.RenewalLimit.evidence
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
    owner := `D5.S3.Combinatorics.Probability.HePostRenewalLimit
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RenewalLimit

end
end Reg.D5.S3.Combinatorics.Probability.HePostRenewalLimit
