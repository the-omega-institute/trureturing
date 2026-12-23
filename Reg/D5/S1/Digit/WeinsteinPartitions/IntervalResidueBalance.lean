import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Digit.WeinsteinPartitions.IntervalResidueBalance
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Digit.WeinsteinPartitions.IntervalResidueBalance

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.WeinsteinFullClaim (residueCount result)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Parameters := Σ _ : ℕ, Σ _ : ℕ, ℕ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p => residueCount (p.1 - 1) (p.2.1 - p.1 + 1) p.2.2)
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (a b n : ℕ) (_ha : 0 < a) (_hab : a ≤ b) (_hn : 0 < n),
    let r := R.readout () ⟨a, ⟨b, n⟩⟩
    (∀ i j : ℕ, i < 3 → j < 3 → (r i : ℤ) - (r j : ℤ) ≤ 1) ∧
      ((r 0 : ℤ) - (r 1 : ℤ)) * ((r 0 : ℤ) - (r 2 : ℤ)) * ((r 1 : ℤ) - (r 2 : ℤ)) = 0

private def rejected : Realization signature :=
  realize signature
    (fun _ p i =>
      if p.1 = 1 ∧ p.2.1 = 1 ∧ p.2.2 = 1 ∧ i = 2 then 2 else actual.readout () p i)
    (fun e => nomatch e)

private theorem actual_counts :
    let r := actual.readout () ⟨1, ⟨1, 1⟩⟩
    r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 0 :=
  by decide

private theorem rejected_counts :
    let r := rejected.readout () ⟨1, ⟨1, 1⟩⟩
    r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 2 :=
  ⟨by
    change actual.readout () ⟨1, ⟨1, 1⟩⟩ 0 = 0
    exact actual_counts.1,
   by
    change actual.readout () ⟨1, ⟨1, 1⟩⟩ 1 = 1
    exact actual_counts.2.1,
   rfl⟩

private theorem rejected_regression :
    let r := rejected.readout () ⟨1, ⟨1, 1⟩⟩
    ¬ ((r 2 : ℤ) - (r 0 : ℤ) ≤ 1) ∧
      ((r 0 : ℤ) - (r 1 : ℤ)) * ((r 0 : ℤ) - (r 2 : ℤ)) * ((r 1 : ℤ) - (r 2 : ℤ)) = -2 := by
  dsimp only
  rw [rejected_counts.1, rejected_counts.2.1, rejected_counts.2.2]
  decide

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hlocal := h 1 1 1 (by decide) (by decide) (by decide)
  exact rejected_regression.1 (hlocal.1 2 0 (by decide) (by decide))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, ⟨1, 1⟩⟩, 0, 1, ?_⟩
  change actual.readout () ⟨1, ⟨1, 1⟩⟩ 0 ≠ actual.readout () ⟨1, ⟨1, 1⟩⟩ 1
  rw [actual_counts.1, actual_counts.2.1]
  decide

def source_registration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `WeinsteinFullClaim.result.__information_unit
  realizationName :=
    `Reg.D5.S1.Digit.WeinsteinPartitions.IntervalResidueBalance.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p => residueCount (p.1 - 1) (p.2.1 - p.1 + 1) p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.WeinsteinPartitions.IntervalResidueBalance
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      -- Select the function bound by `let r` after the six theorem binders.
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Digit.WeinsteinPartitions.IntervalResidueBalance
