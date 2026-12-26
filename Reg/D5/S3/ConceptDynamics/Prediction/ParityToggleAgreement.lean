import D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement

open _root_.D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement (twice_agreement_card)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Parameters := Σ Assignment : Type, Σ _ : Assignment → Bool, Assignment → Bool

private abbrev agreementSignature : Signature where
  Params := Parameters
  State p := p.1
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization agreementSignature :=
  realize agreementSignature (fun role p x =>
    match role with
    | false => p.2.1 x
    | true => p.2.2 x) (fun e => nomatch e)

private def merged (role : Bool) : Realization agreementSignature :=
  realize agreementSignature (fun r p x =>
    if r = role then actual.readout (!r) p x else actual.readout r p x) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := agreementSignature
  Law R := ∀ {Assignment : Type} [Fintype Assignment]
    (toggle : Assignment → Assignment) (_ : Function.Involutive toggle)
    (predict target : Assignment → Bool)
    (_ : ∀ x, predict (toggle x) = predict x)
    (_ : ∀ x, target (toggle x) ≠ target x),
    2 * (Finset.univ.filter (fun x =>
      R.readout false ⟨Assignment, predict, target⟩ x = R.readout true ⟨Assignment, predict, target⟩ x)).card =
      Fintype.card Assignment

private theorem merged_fails (role : Bool) : ¬ arena.Law (merged role) := by
  intro law
  have reverses : ∀ x : Bool, id (!x) ≠ id x := by
    intro x
    cases x <;> decide
  have involutive : Function.Involutive Bool.not := by
    intro x
    cases x <;> rfl
  have result := law (Assignment := Bool) Bool.not involutive (fun _ => false) id (fun _ => rfl) reverses
  cases role with
  | false => exact (by decide : (4 : Nat) ≠ 2) result
  | true => exact (by decide : (4 : Nat) ≠ 2) result

private theorem actual_dependence : ObservationalDependence agreementSignature actual := by
  intro role
  cases role with
  | false => exact ⟨⟨Bool × Bool, Prod.snd, Prod.fst⟩, (false, false), (false, true), by decide⟩
  | true => exact ⟨⟨Bool × Bool, Prod.snd, Prod.fst⟩, (false, false), (true, false), by decide⟩

def family : Registration arena (type_of% @twice_agreement_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@twice_agreement_card, merged false, merged_fails false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨merged role, ?_, rfl, merged_fails role⟩
      intro other different
      funext p x
      simp [merged, realize, different]
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twice_agreement_card) (Realization agreementSignature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement.twice_agreement_card.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize agreementSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[
      -- The compiled Fintype Bool lists the target role true before the prediction role false.
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "arg", "arg", "fn", "fn", "arg", "body", "arg"]
        stateBinder := 8
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "arg", "arg", "fn", "fn", "arg", "body", "fn", "arg"]
        stateBinder := 8
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.ConceptDynamics.Prediction.ParityToggleAgreement
