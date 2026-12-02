import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast

open _root_.D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support

abbrev Params := Σ m : ℕ, Σ _ : ℕ, Fin m → ℝ
abbrev sig := SingleDependentReadout.signature Params (fun p => Fin p.1 → ℝ) (fun _ => ℝ)

def actual : Realization sig :=
  realize sig (fun _ p y => mixed p.2.2 y p.2.1 0) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law V := ∀ {m d : ℕ} (w y : Fin m → ℝ), (∀ l < d, mixed w y l 0 = 0) →
    (∀ n < d, ∀ j ≤ n, countContrast w y n j = 0) ∧
    (∀ j ≤ d, countContrast w y d j =
      (d.choose j : ℝ) * (-1 : ℝ) ^ (d-j) * mixed w y d 0) ∧
    (∑ j ∈ Finset.range (d+1), |countContrast w y d j|) / 2 =
      2 ^ d * |V.readout () ⟨m,d,w⟩ y| / 2

private def weights (i : Fin 2) : ℝ := if i = 0 then -1 else 1
private def intensity (i : Fin 2) : ℝ := if i = 0 then 0 else 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have cancel : ∀ l < 1, mixed weights intensity l 0 = 0 := by
    intro l hl
    have e : l = 0 := by omega
    norm_num [e, mixed, weights, Fin.sum_univ_two]
  have fail := (h (d := 1) weights intensity cancel).2.2
  norm_num [countContrast, mixed, weights, intensity, Fin.sum_univ_two, Finset.sum_range_succ,
    erased, realize] at fail

private theorem dependence : ObservationalDependence sig actual := by
  rintro ⟨⟩
  refine ⟨⟨2, 1, weights⟩, (fun _ => 0), intensity, ?_⟩
  change mixed weights (fun _ => 0) 1 0 ≠ mixed weights intensity 1 0
  norm_num [mixed, weights, intensity, Fin.sum_univ_two]

def evidence : Registration arena (type_of% @count_contrast_at_first_unmatched_moment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@count_contrast_at_first_unmatched_moment, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def contrastRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@count_contrast_at_first_unmatched_moment) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast.count_contrast_at_first_unmatched_moment.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y => mixed p.2.2 y p.2.1 0)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms contrastRegistration

end Reg.D5.S3.Estimation.DecisionRisk.BinomialCountMomentContrast
