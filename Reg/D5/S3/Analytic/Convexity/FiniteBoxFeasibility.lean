import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Analytic.Convexity.FiniteBoxFeasibility

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Convexity.FiniteBoxFeasibility (box_row_choice_iff)

namespace Reg.D5.S3.Analytic.Convexity.FiniteBoxFeasibility

universe u v w

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ R : Type u, Σ J : Type v, Σ K : Type w, Σ _ : Fintype R, Σ _ : Fintype J,
    Σ _ : Fintype K, Σ _ : J → K → ℝ, ℝ

private abbrev Weights (p : Params.{u,v,w}) : Type (max u v) := p.1 → p.2.1 → ℝ

set_option linter.checkUnivs false in
abbrev signature : Signature.{max (u+1) (v+1) (w+1),max u v,0,0,0} :=
  Reg.Support.UniverseSingleReadout.signature Params.{u,v,w} Weights.{u,v,w} (fun _ => ℝ)

private def supportBonus (p : Params.{u,v,w}) (W : Weights.{u,v,w} p) : ℝ :=
  let ⟨_, _, _, finiteR, finiteJ, finiteK, signs, e⟩ := p
  letI := finiteR
  letI := finiteJ
  letI := finiteK
  e * ∑ k, |∑ r, ∑ j, W r j * signs j k|

def actual : Realization signature.{u,v,w} :=
  realize signature.{u,v,w} (fun _ p W => supportBonus p W) (fun e => nomatch e)

def rejected : Realization signature.{u,v,w} :=
  realize signature.{u,v,w} (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law model := ∀ {R : Type u} {J : Type v} {K : Type w}
    [finiteR : Fintype R] [finiteJ : Fintype J] [Nonempty J] [finiteK : Fintype K]
    (c : R → J → ℝ) (signs : J → K → ℝ) (e : ℝ) (_ : 0 ≤ e),
    (∃ δ : K → ℝ, (∀ k, |δ k| ≤ e) ∧
      (∀ f : R → J, 0 ≤ ∑ r, (c r (f r) + ∑ k, signs (f r) k * δ k))) ↔
    ∀ W : R → J → ℝ, (∀ r j, 0 ≤ W r j) → (∀ r, ∑ j, W r j = 1) →
      0 ≤ (∑ r, ∑ j, W r j * c r j) +
        model.readout () ⟨R, J, K, finiteR, finiteJ, finiteK, signs, e⟩ W

private theorem rejectedLaw : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  have he := @h (ULift.{u} Unit) (ULift.{v} Unit) (ULift.{w} Unit)
    _ _ _ _ (fun _ _ => -1) (fun _ _ => 1) 1 zero_le_one
  have hz := he.mp ⟨fun _ => 1, by simp, by simp⟩ (fun _ _ => 1)
    (fun _ _ => zero_le_one) (by simp)
  norm_num [rejected, realize] at hz

private theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro role
  let signs : ULift.{v} Bool → ULift.{w} Unit → ℝ := fun j _ => if j.down then 1 else 0
  let p : Params.{u,v,w} :=
    ⟨ULift.{u} Unit, ULift.{v} Bool, ULift.{w} Unit, inferInstance, inferInstance,
      inferInstance, signs, 1⟩
  let l : Weights.{u,v,w} p := fun _ j => if j.down then 0 else 1
  let r : Weights.{u,v,w} p := fun _ j => if j.down then 1 else 0
  refine ⟨p, l, r, ?_⟩
  have hl : supportBonus p l = 0 := by
    norm_num [supportBonus, p, l, signs]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j.down = true <;> simp [h]
  have hr : supportBonus p r = 1 := by
    norm_num [supportBonus, p, r, signs]
    rw [Finset.sum_eq_single (ULift.up true)]
    · norm_num
    · intro j _ hj
      have h : j.down ≠ true := fun hj' => hj (ULift.ext hj')
      simp [h]
    · simp
  change supportBonus p l ≠ supportBonus p r
  rw [hl, hr]
  norm_num

def source : Registration arena.{u,v,w} (type_of% @box_row_choice_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@box_row_choice_iff.{u,v,w}, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@box_row_choice_iff.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Convexity.FiniteBoxFeasibility.boxRowChoiceUnit
  realizationName := `Reg.D5.S3.Analytic.Convexity.FiniteBoxFeasibility.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v,w} (fun _ p W => supportBonus p W) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.FiniteBoxFeasibility
    definition := none
    coordinates := #[0, 1, 2, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "body", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Analytic.Convexity.FiniteBoxFeasibility
