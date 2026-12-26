import D5.S0.Computability.GuardedRules.ScheduleCharacterisation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of end states and firing counts in the characterisation of commuting families. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.GuardedRules.ScheduleCharacterisation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Function
open _root_.D5.S0.Computability.GuardedRules.Commutation
open _root_.D5.S0.Computability.GuardedRules.FiringSequences
open _root_.D5.S0.Computability.GuardedRules.ReducedSchedules
open _root_.D5.S0.Computability.GuardedRules.ScheduleCharacterisation

universe u v

/-- One register holding the value one. -/
private noncomputable def one : PUnit.{u + 1} →₀ ℕ := Finsupp.single PUnit.unit 1

/-- The rule on one register that removes one. -/
private noncomputable def remove : Rule PUnit.{u + 1} := ⟨0, one⟩

namespace CommutingTfae

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, (I →₀ ℕ))
    (fun p => List p.2.1) (fun p => p.1 →₀ ℕ)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e)

/-- Every word is sent to the zero state. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} {r : J → Rule I} [DecidableEq J] (_ : ∀ j, (r j).Reduced),
      List.TFAE [
      (∀ j, (r j).d ≠ 0) ∧ Pairwise (Disjoint on fun j => (r j).d.support) ∧
        ∀ j t, Disjoint (r j).d.support (r t).a.support,
      (∀ j, (r j).d ≠ 0) ∧ Injective r ∧ Pairwise fun j t => Function.Commute (r j).T (r t).T,
      ∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w ↔ ∀ j, w.count j = firingCount (r j) s,
      ∀ s, {j | firingCount (r j) s ≠ 0}.Finite ∧ (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w → ∀ i, (R.readout () ⟨I, J, r, s⟩ w i : ℤ) = finalState r s i,
      ∀ s, {j | firingCount (r j) s ≠ 0}.Finite ∧ (∀ i, 0 ≤ finalState r s i) ∧
        ∀ j, ¬ ∀ i, ((r j).d i : ℤ) ≤ finalState r s i]

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := (law (I := PUnit) (J := PEmpty) (r := fun j => j.elim) fun j => j.elim).out 1 4
  have h1 := (h.1 ⟨fun j => j.elim, fun j => j.elim, fun j => j.elim⟩ one).2.2 []
    ⟨trivial, fun j => j.elim⟩ PUnit.unit
  simp [rejected, realize, one, finalState, finsum_of_isEmpty] at h1

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, PUnit.{v + 1}, fun _ => remove, one⟩, [], [PUnit.unit], fun h => ?_⟩
  have h1 : one.{u} = remove.{u}.T one := h
  have h2 := DFunLike.congr_fun h1 PUnit.unit
  simp [remove, Rule.T, one] at h2

noncomputable def source :
    Registration arena.{u,v} (type_of% @commuting_tfae.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@commuting_tfae, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commuting_tfae.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``commuting_tfae "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p w => run p.2.2.1 w p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ScheduleCharacterisation
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg",
        "body", "arg", "arg", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommutingTfae

namespace LetterCountsIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type u, Σ J : Type v, Σ _ : J → Rule I, (I →₀ ℕ))
    (fun p => p.2.1) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u,v} :=
  realize signature (fun _ p j => firingCount (p.2.2.1 j) p.2.2.2) (fun e => nomatch e)

/-- Every rule is counted as never firing. -/
private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {J : Type v} [DecidableEq J] (r : J → Rule I),
      (∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w ↔ ∀ j, w.count j = R.readout () ⟨I, J, r, s⟩ j) ↔
      (∀ j, (r j).Reduced) ∧ (∀ j, (r j).d ≠ 0) ∧ Function.Injective r ∧
        Pairwise fun j t => Function.Commute (r j).T (r t).T

private theorem remove_guard : remove.{u}.d ≠ 0 := by simp [remove, one]

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro law
  have h := ((law (I := PUnit) (J := PUnit) fun _ => remove).2 ⟨fun _ _ => by simp [remove],
    fun _ => remove_guard, fun _ _ _ => rfl, fun _ _ h => absurd rfl h⟩ one).2 []
  exact (h.2 fun _ => by simp [rejected, realize]).2 PUnit.unit le_rfl

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} Bool, fun b => if b.down then remove else ⟨0, 0⟩, one⟩,
    ⟨true⟩, ⟨false⟩, fun h => ?_⟩
  have h1 : firingCount remove.{u} one = firingCount (⟨0, 0⟩ : Rule PUnit.{u + 1}) one := by
    simpa [actual, realize] using h
  have h2 : 1 ≤ firingCount remove.{u} one :=
    (le_firingCount remove_guard).2 fun i => by simp [remove]
  rw [h1] at h2
  simp [firingCount] at h2

noncomputable def source :
    Registration arena.{u,v} (type_of% @letter_counts_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@letter_counts_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@letter_counts_iff.{u,v})
    (Realization signature.{u,v}) Unit Unit where
  unitName := .str ``letter_counts_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p j => firingCount (p.2.2.1 j) p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ScheduleCharacterisation
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "arg", "body", "arg", "body",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LetterCountsIff

end Reg.D5.S0.Computability.GuardedRules.ScheduleCharacterisation
