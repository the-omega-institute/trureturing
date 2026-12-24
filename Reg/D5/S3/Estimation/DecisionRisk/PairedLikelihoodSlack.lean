import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators

namespace Reg.D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack

open _root_.D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe x j

private abbrev Parameters := Σ J : Type j, Σ _ : Fintype J, J → ℝ

private abbrev sig :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters
    (fun p => p.1 → ℝ) (fun _ => ℝ)

private def actual : Realization sig.{j} :=
  realize sig (fun _ p mass => @pairPrice p.1 p.2.1 mass p.2.2)
    (fun e => nomatch e)

private def overcharged : Realization sig.{j} :=
  realize sig (fun _ p mass => @pairPrice p.1 p.2.1 mass p.2.2 + 1)
    (fun e => nomatch e)

private def law (R : Realization sig.{j}) : Prop :=
  ∀ {X : Type x} {J : Type j} [Fintype X] [DecidableEq X] [Fintype J]
    (r d e : X → ℝ) (left right : J → X) (mass price : J → ℝ),
    (∀ a, 0 ≤ e a ∧ e a ≤ 1) →
    (∀ k, 0 ≤ mass k) →
    (∀ a, (∑ k, if left k = a then mass k else 0) +
      (∑ k, if right k = a then mass k else 0) ≤ r a) →
    (∀ k, 0 < mass k →
      e (left k) + e (right k) = 1 ∧
      price k ≤ max (-(d (left k))) 0 ∧
      price k ≤ max (-(d (right k))) 0) →
    (∑ a, r a * d a * e a) ≤
      (∑ a, r a * max (d a) 0) - R.readout () ⟨J, inferInstance, price⟩ mass

private abbrev arena : Arena := ⟨sig.{j}, law.{x,j}⟩

private theorem overcharged_fails : ¬ arena.{x,j}.Law overcharged.{j} := by
  intro h
  have bad := h (X := ULift.{x} Unit) (J := ULift.{j} Unit)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => ⟨()⟩) (fun _ => ⟨()⟩)
    (fun _ => 0) (fun _ => 0) (fun _ => by norm_num) (fun _ => le_rfl)
    (fun _ => by simp) (fun _ positive => (lt_irrefl 0 positive).elim)
  norm_num [overcharged, realize, pairPrice] at bad

private theorem dependence : ObservationalDependence sig.{j} actual.{j} := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{j} Unit, inferInstance, fun _ => 1⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change @pairPrice (ULift.{j} Unit) _ (fun _ => 0) (fun _ => 1) ≠
    @pairPrice (ULift.{j} Unit) _ (fun _ => 1) (fun _ => 1)
  norm_num [pairPrice]

def evidence :
    Registration arena.{x,j} (type_of% @likelihood_dual_slack_ge_pair_price.{x,j}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@likelihood_dual_slack_ge_pair_price.{x,j}, overcharged, overcharged_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity law actual overcharged overcharged_fails
  dependence := dependence

def pairedPriceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@likelihood_dual_slack_ge_pair_price.{x,j}) (Realization sig.{j}) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack.likelihood_dual_slack_ge_pair_price.__information_unit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{x,j}⟩
  objectArena := .source ⟨arena.{x,j}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence.{x,j}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p mass => @pairPrice p.1 p.2.1 mass p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack
    definition := none
    coordinates := #[1, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Estimation.DecisionRisk.PairedLikelihoodSlack
