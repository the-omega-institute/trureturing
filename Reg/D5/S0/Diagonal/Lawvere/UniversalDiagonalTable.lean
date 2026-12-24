import D5.S0.Diagonal.Lawvere.UniversalDiagonalTable
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits that select the fixed-point equation in the table condition. -/

set_option autoImplicit false
noncomputable section

universe u v

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Diagonal.Lawvere.UniversalDiagonalTable

namespace Reg.D5.S0.Diagonal.Lawvere.UniversalDiagonalTable

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type v) (fun B => B) (fun B => B)

private def actual : Realization signature.{v} :=
  realize signature.{v} (fun _ _ y => y) (fun e => nomatch e)

/-- The observed value is replaced by one chosen point of the value type. -/
private def rejected : Realization signature.{v} :=
  realize signature.{v} (fun _ _ y => Classical.choice ⟨y⟩) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature.{v} actual := by
  intro i
  refine ⟨ULift.{v} Bool, ⟨false⟩, ⟨true⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg ULift.down (show (⟨false⟩ : ULift.{v} Bool) = ⟨true⟩ from h))

/-- After the replacement the condition would also demand a row for Boolean negation. -/
private theorem no_table {A : Type u} :
    ¬ ∃ T : A → A → ULift.{v} Bool, ∀ σ : ULift.{v} Bool → ULift.{v} Bool,
      (∃ y, σ y = rejected.readout () (ULift.{v} Bool) y) → ∃ p, ∀ a, T p a = σ (T a a) := by
  rintro ⟨T, hT⟩
  let c : ULift.{v} Bool := Classical.choice ⟨⟨true⟩⟩
  obtain ⟨p, hp⟩ := hT (fun y => ⟨!y.down⟩)
    ⟨⟨!c.down⟩, show (⟨!!c.down⟩ : ULift.{v} Bool) = c by simp⟩
  have h := congrArg ULift.down (hp p)
  revert h
  cases (T p p).down <;> simp

private abbrev surjectionArena : Arena where
  signature := signature.{v}
  Law R := ∀ {A : Type u} {B : Type v},
    (∃ T : A → A → B, ∀ σ : B → B, (∃ y, σ y = R.readout () B y) →
      ∃ p, ∀ a, T p a = σ (T a a)) ↔
      ∃ f : A → {σ : B → B // ∃ y, σ y = y}, Function.Surjective f

private theorem surjection_rejected : ¬ surjectionArena.{u,v}.Law rejected := by
  intro h
  have h' := @h (ULift.{u} ℕ) (ULift.{v} Bool)
  have : Nonempty {σ : ULift.{v} Bool → ULift.{v} Bool // ∃ y, σ y = y} :=
    ⟨⟨id, ⟨true⟩, rfl⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {σ : ULift.{v} Bool → ULift.{v} Bool // ∃ y, σ y = y}
  exact no_table (h'.mpr ⟨fun n => f n.down, fun σ => (hf σ).elim fun n hn => ⟨⟨n⟩, hn⟩⟩)

def surjectionFamily : Registration surjectionArena.{u,v} (type_of% @exists_universal_table_iff_surjection.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_universal_table_iff_surjection.{u,v}, rejected, surjection_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity surjectionArena.{u,v}.Law actual
    rejected surjection_rejected
  dependence := depends

def surjectionRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_universal_table_iff_surjection.{u,v}) (Realization signature.{v}) Unit Unit where
  unitName := `D5.S0.Diagonal.Lawvere.UniversalDiagonalTable.exists_universal_table_iff_surjection.__information_unit
  realizationName := `Reg.D5.S0.Diagonal.Lawvere.UniversalDiagonalTable.surjectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨surjectionArena.{u,v}⟩
  objectArena := .source ⟨surjectionArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source surjectionArena.{u,v} ⟨surjectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{v} (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Diagonal.Lawvere.UniversalDiagonalTable
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "body", "domain", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cardinalArena : Arena where
  signature := signature.{v}
  Law R := ∀ {A : Type u} {B : Type v} [Finite B] [Nonempty B],
    (∃ T : A → A → B, ∀ σ : B → B, (∃ y, σ y = R.readout () B y) →
      ∃ p, ∀ a, T p a = σ (T a a)) ↔
      ((Nat.card B ^ Nat.card B - (Nat.card B - 1) ^ Nat.card B : ℕ) : ℕ∞) ≤ ENat.card A

private theorem cardinal_rejected : ¬ cardinalArena.{u,v}.Law rejected := by
  intro h
  have h' := @h (ULift.{u} ℕ) (ULift.{v} Bool) _ _
  exact no_table (h'.mpr (by simp))

def cardinalFamily : Registration cardinalArena.{u,v} (type_of% @exists_universal_table_iff_card_le.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_universal_table_iff_card_le.{u,v}, rejected, cardinal_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity cardinalArena.{u,v}.Law actual
    rejected cardinal_rejected
  dependence := depends

def cardinalRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_universal_table_iff_card_le.{u,v}) (Realization signature.{v}) Unit Unit where
  unitName := `D5.S0.Diagonal.Lawvere.UniversalDiagonalTable.exists_universal_table_iff_card_le.__information_unit
  realizationName := `Reg.D5.S0.Diagonal.Lawvere.UniversalDiagonalTable.cardinalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cardinalArena.{u,v}⟩
  objectArena := .source ⟨cardinalArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cardinalArena.{u,v} ⟨cardinalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{v} (fun _ _ y => y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Diagonal.Lawvere.UniversalDiagonalTable
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "body", "domain", "arg", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Diagonal.Lawvere.UniversalDiagonalTable
