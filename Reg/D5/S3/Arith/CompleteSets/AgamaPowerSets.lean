import D5.S3.Arith.CompleteSets.AgamaPowerSets
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The product of the distinct powers is an observation of the exponent bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.CompleteSets.AgamaPowerSets

open _root_.D5.S3.Arith.CompleteSets.AgamaPowerSets
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℤ (fun _ => ℕ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ r n => ∏ x ∈ powerSet r n, x) (fun e => nomatch e)

private def zeroProduct : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℤ) (n : ℕ), 1 ≤ n →
    (((∑ x ∈ powerSet r n, x) ∣ R.readout () r n) ↔
      n = 1 ∨ r = 0 ∨ r = 1 ∨ (r = -2 ∧ n = 2))

private theorem zeroProduct_fails : ¬ arena.Law zeroProduct := by
  intro law
  have h : (∑ x ∈ powerSet (2 : ℤ) 2, x) ∣ zeroProduct.readout () 2 2 := by
    change _ ∣ (0 : ℤ)
    exact dvd_zero _
  have impossible : ¬ (2 = (1 : ℕ) ∨ (2 : ℤ) = 0 ∨ (2 : ℤ) = 1 ∨
      ((2 : ℤ) = -2 ∧ (2 : ℕ) = 2)) := by decide
  exact impossible ((law 2 2 (by decide)).mp h)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(2 : ℤ), 1, 2, by decide⟩

def family : Registration arena (type_of% complete_powerSet_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨complete_powerSet_iff, zeroProduct, zeroProduct_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroProduct zeroProduct_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    complete_powerSet_iff (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.CompleteSets.AgamaPowerSets.complete_powerSet_iff.audit
  realizationName := `Reg.D5.S3.Arith.CompleteSets.AgamaPowerSets.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => ∏ x ∈ powerSet r n, x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CompleteSets.AgamaPowerSets
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CompleteSets.AgamaPowerSets
