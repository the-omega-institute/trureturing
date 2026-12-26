import D5.S0.Computability.GuardedRules.ScheduleIndependence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of firing counts and of the computed function for rules that do not commute. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.GuardedRules.ScheduleIndependence

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.GuardedRules.Commutation
open _root_.D5.S0.Computability.GuardedRules.FiringSequences
open _root_.D5.S0.Computability.GuardedRules.ReducedSchedules
open _root_.D5.S0.Computability.GuardedRules.ComputedFunctions
open _root_.D5.S0.Computability.GuardedRules.ScheduleIndependence

/-- Four rules that remove one, two, three and four units from the first register. -/
private noncomputable def take : Fin 4 → Rule (Fin 3) :=
  fun j => ⟨0, Finsupp.single 0 (j.val + 1)⟩

/-- A program without rules whose output register holds zero. -/
private def idle : Program 1 where
  I := Option (Fin 1)
  J := Empty
  finI := inferInstance
  finJ := inferInstance
  rule j := j.elim
  input := Function.Embedding.some
  const _ := 0
  output := none

private theorem idle_commuting : idle.Commuting :=
  ⟨fun j => (j : Empty).elim, fun j => (j : Empty).elim, fun j => (j : Empty).elim,
    fun j => (j : Empty).elim⟩

private theorem idle_computes : idle.Computes fun _ => 0 := by
  refine fun x => ⟨fun ⟨σ, _⟩ => (σ 0 : Empty).elim, fun w _ => ?_⟩
  cases w with
  | nil => exact Function.extend_apply' x (fun _ => 0) none (by rintro ⟨i, hi⟩; exact nomatch hi)
  | cons j _ => exact (j : Empty).elim

namespace AgreementWithoutCommuting

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Fin 4 → Rule (Fin 3), (Fin 3 →₀ ℕ)) (fun _ => Fin 4) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p j => firingCount (p.1 j) p.2) (fun e => nomatch e)

/-- No rule is allowed to fire. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
      (∃ r : Fin 2 → Rule (Fin 3), (∀ j, (r j).Reduced) ∧ (∀ j, (r j).d ≠ 0) ∧
      (∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧ ∃ (t : Fin 3 →₀ ℕ) (c : Fin 2 → ℕ),
        ∀ w, IsMaximalWord r s w → run r w s = t ∧ ∀ j, w.count j = c j) ∧
      ¬ Pairwise fun j t => Function.Commute (r j).T (r t).T) ∧
    ∃ r : Fin 4 → Rule (Fin 3), (∀ j, (r j).Reduced) ∧ (∀ j, (r j).d ≠ 0) ∧
      (∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w → w.length = ∑ j, R.readout () ⟨r, s⟩ j) ∧
      ¬ Pairwise fun j t => Function.Commute (r j).T (r t).T

private theorem rejected_fails : ¬ arena.Law rejected := by
  rintro ⟨_, r, _, _, h, _⟩
  obtain ⟨hinf, hlen⟩ := h (r 0).d
  obtain ⟨w, hw⟩ := (exists_maximalWord_or_infiniteFiring r _).resolve_right hinf
  have hw0 : w = [] := List.length_eq_zero_iff.1 ((hlen w hw).trans Finset.sum_const_zero)
  subst hw0
  exact hw.2 0 le_rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨take, Finsupp.single 0 1⟩, 0, 1, fun h => ?_⟩
  have h1 : firingCount (take 0) (Finsupp.single 0 1) =
      firingCount (take 1) (Finsupp.single 0 1) := h
  have h2 : 1 ≤ firingCount (take 0) (Finsupp.single 0 1) :=
    (le_firingCount (by simp [take])).2 fun i => by simp [take]
  have h3 := (le_firingCount (r := take 1) (by simp [take])).1 (h1 ▸ h2) 0
  simp [take] at h3

noncomputable def source :
    Registration arena (type_of% @agreement_without_commuting) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@agreement_without_commuting, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@agreement_without_commuting)
    (Realization signature) Unit Unit where
  unitName := .str ``agreement_without_commuting "__information_unit"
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
  readout := some
    (realize signature (fun _ p j => firingCount (p.1 j) p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ScheduleIndependence
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "arg", "fn", "arg", "body", "arg", "body", "body",
        "arg", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AgreementWithoutCommuting

namespace CommutingClassStrict

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Fin 1 → ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ x => x 0 + x 0 / 2) (fun e => nomatch e)

/-- In the second clause the function is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
      (∃ P : Program 1, (∀ j, (P.rule j).Reduced) ∧ (∀ j, (P.rule j).d ≠ 0) ∧
      Function.Injective P.rule ∧ P.Computes fun x => x 0 + x 0 / 2) ∧
    ¬ ∃ P : Program 1, P.Commuting ∧ P.Computes fun x => R.readout () () x

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact law.2 ⟨idle, idle_commuting, idle_computes⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), fun _ => 0, fun _ => 1, fun h => absurd h (by simp [actual, realize])⟩

noncomputable def source :
    Registration arena (type_of% @commuting_class_strict) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@commuting_class_strict, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commuting_class_strict)
    (Realization signature) Unit Unit where
  unitName := .str ``commuting_class_strict "__information_unit"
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
  readout := some
    (realize signature (fun _ _ x => x 0 + x 0 / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ScheduleIndependence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "body", "arg", "arg", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommutingClassStrict

end Reg.D5.S0.Computability.GuardedRules.ScheduleIndependence
