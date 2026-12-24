import D5.S3.Algebra.DeMorganInvolutions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the image of a set in the classification and the fixed-set equation. -/

namespace Reg.D5.S3.Algebra.DeMorganInvolutions

open _root_.D5.S3.Algebra.DeMorganInvolutions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev Params := Σ X : Type u, Set X → Set X

private abbrev imageSignature := signature Params.{u} (fun p => Set p.1) (fun p => Set p.1)

private def actual : Realization imageSignature.{u} :=
  realize imageSignature (fun _ p S => p.2 S) (fun e => nomatch e)

private def erased : Realization imageSignature.{u} :=
  realize imageSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev existenceArena : Arena where
  signature := imageSignature.{u}
  Law R := ∀ {X : Type u} {κ : Set X → Set X}, Antitone κ → Function.Involutive κ →
    ((∃ S, R.readout () ⟨X, κ⟩ S = S) ↔ ∀ x, κ {x} ≠ {x}ᶜ)

private theorem erased_rejected : ¬ existenceArena.{u}.Law erased := by
  intro h
  exact (h (X := PUnit.{u + 1}) (κ := compl) (fun _ _ => Set.compl_subset_compl.2)
    compl_compl).1 ⟨∅, rfl⟩ PUnit.unit rfl

private theorem dependence : ObservationalDependence imageSignature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, compl⟩, ∅, Set.univ, ?_⟩
  change (∅ : Set PUnit.{u + 1})ᶜ ≠ Set.univᶜ
  rw [Set.compl_empty, Set.compl_univ]
  exact Set.univ_nonempty.ne_empty

def existenceSource :
    Registration existenceArena.{u} (type_of% @exists_fixed_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_fixed_iff, erased, erased_rejected⟩
  sensitivity := sensitivity existenceArena.Law actual erased erased_rejected
  dependence := dependence

def existenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_fixed_iff.{u}) (Realization imageSignature.{u}) Unit Unit where
  unitName := .str ``exists_fixed_iff "audit"
  realizationName := ``existenceSource
  realizationSource := none
  generated := false
  arena := .source ⟨existenceArena⟩
  objectArena := .source ⟨existenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existenceArena ⟨existenceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize imageSignature (fun _ p S => p.2 S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.DeMorganInvolutions
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev classificationArena : Arena where
  signature := imageSignature.{u}
  Law R := ∀ {X : Type u} (κ : Set X → Set X), Antitone κ ∧ Function.Involutive κ ↔
    ∃ σ : X → X, Function.Involutive σ ∧ (∀ S, R.readout () ⟨X, κ⟩ S = (σ ⁻¹' S)ᶜ) ∧
      ∀ τ : X → X, (∀ S, κ S = (τ ⁻¹' S)ᶜ) → τ = σ

private theorem classification_rejected : ¬ classificationArena.{u}.Law erased := by
  intro h
  obtain ⟨σ, -, hσ, -⟩ := (h (X := PUnit.{u + 1}) compl).1
    ⟨fun _ _ => Set.compl_subset_compl.2, compl_compl⟩
  have h1 := hσ ∅
  change (∅ : Set PUnit.{u + 1}) = _ at h1
  rw [Set.preimage_empty, Set.compl_empty] at h1
  exact Set.univ_nonempty.ne_empty h1.symm

def classificationSource :
    Registration classificationArena.{u} (type_of% @antitone_involutive_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨antitone_involutive_iff, erased, classification_rejected⟩
  sensitivity := sensitivity classificationArena.Law actual erased classification_rejected
  dependence := dependence

def classificationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@antitone_involutive_iff.{u}) (Realization imageSignature.{u}) Unit Unit where
  unitName := .str ``antitone_involutive_iff "audit"
  realizationName := ``classificationSource
  realizationSource := none
  generated := false
  arena := .source ⟨classificationArena⟩
  objectArena := .source ⟨classificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classificationArena ⟨classificationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize imageSignature (fun _ p S => p.2 S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.DeMorganInvolutions
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def swap (x : ULift.{u} Bool) : ULift.{u} Bool := ⟨!x.down⟩

private theorem swap_swap : Function.Involutive swap.{u} := fun ⟨x⟩ => by
  simp [swap]

private abbrev countArena : Arena where
  signature := imageSignature.{u}
  Law R := ∀ {X : Type u} [Finite X] {κ : Set X → Set X}, Antitone κ → Function.Involutive κ →
    (Nat.card {S // R.readout () ⟨X, κ⟩ S = S} ^ 2 = 2 ^ Nat.card X ↔ ∀ x, κ {x} ≠ {x}ᶜ)

private theorem count_rejected : ¬ countArena.{u}.Law erased := by
  intro h
  have : Finite (ULift.{u} Bool) := Finite.of_equiv _ Equiv.ulift.symm
  have hκ := (antitone_involutive_iff fun S => (swap.{u} ⁻¹' S)ᶜ).2
    ⟨swap, swap_swap, fun _ => rfl, fun τ hτ => funext fun x =>
      ((compl_injective (hτ {τ x})).symm.subset (rfl : x ∈ τ ⁻¹' {τ x})).symm⟩
  have h1 := (h hκ.1 hκ.2).2 fun x hx => by
    have h2 : swap x = x := (compl_injective hx).symm.subset rfl
    exact Bool.not_ne_self x.down (congrArg ULift.down h2)
  change Nat.card {S : Set (ULift.{u} Bool) // ∅ = S} ^ 2 = _ at h1
  have : Unique {S : Set (ULift.{u} Bool) // ∅ = S} :=
    { default := ⟨∅, rfl⟩, uniq := fun S => Subtype.ext S.2.symm }
  rw [Nat.card_unique, Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card,
    Fintype.card_bool] at h1
  exact absurd h1 (by decide)

def countSource :
    Registration countArena.{u} (type_of% @card_fixed_sq_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_fixed_sq_iff, erased, count_rejected⟩
  sensitivity := sensitivity countArena.Law actual erased count_rejected
  dependence := dependence

def countAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_fixed_sq_iff.{u}) (Realization imageSignature.{u}) Unit Unit where
  unitName := .str ``card_fixed_sq_iff "audit"
  realizationName := ``countSource
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize imageSignature (fun _ p S => p.2 S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.DeMorganInvolutions
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg",
        "arg", "arg", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.DeMorganInvolutions
