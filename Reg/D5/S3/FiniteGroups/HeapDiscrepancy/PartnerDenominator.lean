import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator

/-! Vary the initial carry depth and read the reduced denominator of the adjacent excess. -/

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator

private abbrev sig :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

private def observed : Realization sig :=
  realize sig (fun _ x t => (excess x.1 x.2 t).den) (fun a => nomatch a)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun a => nomatch a)

private theorem depends : ObservationalDependence sig observed := by
  rintro ⟨⟩
  refine ⟨⟨3, 2⟩, 0, 1, ?_⟩
  change (excess 3 2 0).den ≠ (excess 3 2 1).den
  rw [den_formula (by decide), den_formula (by decide)]
  decide

namespace Exact

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {p : ℕ}, 2 ≤ p → ∀ n t : ℕ, R.readout () ⟨p, n⟩ t = predictedDen p n t

private theorem fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : ¬ ((0 : ℕ) = predictedDen 3 2 0)) (@h 3 (by decide) 2 0)

def family : Registration arena (type_of% @den_formula) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨@den_formula, erased, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@den_formula) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator.Exact.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator.Exact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig observed.readout observed.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #[ "body", "body", "body", "body", "fn", "arg" ]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exact

namespace Growth

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {p n : ℕ}, 2 ≤ p → 0 < n → ∀ t : ℕ, p ^ n < R.readout () ⟨p, n⟩ t

private theorem fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : ¬ ((3 : ℕ) ^ 2 < 0)) (@h 3 2 (by decide) (by decide) 0)

def family : Registration arena (type_of% @base_power_lt_den) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨@base_power_lt_den, erased, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@base_power_lt_den) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator.Growth.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator.Growth.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig observed.readout observed.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #[ "body", "body", "body", "body", "body", "arg" ]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Growth

end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator
