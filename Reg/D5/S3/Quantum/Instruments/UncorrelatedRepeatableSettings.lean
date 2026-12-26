import D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings

open Matrix
open scoped ComplexOrder MatrixOrder
open _root_.D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

/-- A counter that reports two settings whatever the family is. -/
private def two : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev cardArena : Arena where
  signature := signature
  Law R := ∀ {d n : ℕ} (A σp σm : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (_hA : ∀ i, (1 - A i).PosSemidef ∧ (1 + A i).PosSemidef)
    (_hp : ∀ i, (σp i).PosSemidef ∧ (σp i).trace = 1)
    (_hm : ∀ i, (σm i).PosSemidef ∧ (σm i).trace = 1)
    (_hpA : ∀ i j, (σp i * A j).trace = if i = j then 1 else 0)
    (_hmA : ∀ i j, (σm i * A j).trace = if i = j then -1 else 0),
    LinearIndependent ℂ A ∧
    R.readout () () n +
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => σp i + σm i)) ≤ d ^ 2 ∧
    (0 < n → n + 1 = d ^ 2 → Even d ∧ ∀ i,
      σp i = (1 / d : ℂ) • (1 + A i) ∧ σm i = (1 / d : ℂ) • (1 - A i) ∧ A i * A i = 1) ∧
    (0 < n → Odd d → n + 2 ≤ d ^ 2)

/-- In dimension one the empty family is admissible, and a count of two exceeds one. -/
private theorem card_rejected : ¬ cardArena.Law two := by
  intro h
  have hbad := (h (d := 1) (n := 0) Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)).2.1
  exact absurd ((Nat.le_add_right 2 _).trans hbad) (by decide)

def cardFamily : Registration cardArena (type_of% @uncorrelated_settings_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uncorrelated_settings_card, two, card_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ card_rejected
  dependence := depends

def cardRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uncorrelated_settings_card) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings.uncorrelated_settings_card.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings.cardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cardArena⟩
  objectArena := .source ⟨cardArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cardArena ⟨cardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings
