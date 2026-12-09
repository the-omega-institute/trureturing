import D5.S3.Analytic.WalshVarianceEquality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The product-coordinate contribution controls membership in the equality set. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.WalshVarianceEquality
open WalshVarianceTradeoff (score)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.WalshVarianceEquality

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ v => (16 / 9) * v ^ 2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def equalityLaw (R : Realization signature) : Prop :=
  ∀ u y z v : ℝ, u ^ 2 + y ^ 2 + z ^ 2 + v ^ 2 ≤ 1 →
    let productBudget := R.readout () () v
    let attains := score u y z v = productBudget + (40 / 9) * (y ^ 2 + z ^ 2)
    (attains ↔ (y = 0 ∧ z = 0 ∧ v = 0) ∨
      (u ^ 2 = 3 / 4 ∧ y ^ 2 = 1 / 12 ∧ z ^ 2 = 1 / 12 ∧ v ^ 2 = 1 / 12 ∧
        u * v = 3 * y * z)) ∧
    (attains →
      (2 * (u * y + v * z)) ^ 2 = (16 / 3) * v ^ 2 ∧
      (2 * (u * z + v * y)) ^ 2 = (16 / 3) * v ^ 2 ∧
      (2 * (u * y + v * z)) * (2 * (u * z + v * y)) = (16 / 9) * (u * v))

private abbrev arena : Arena := ⟨signature, equalityLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law 0 0 0 1 (by norm_num)).1.mp (by norm_num [erased, realize, score])
  norm_num at h

def source : Registration arena (type_of% @walsh_variance_equality) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@walsh_variance_equality, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (16 / 9 : ℝ) * 0 ^ 2 ≠ (16 / 9) * 1 ^ 2
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@walsh_variance_equality) (Realization signature) Unit Unit where
  unitName := `WalshVarianceEquality.walsh_variance_equality.__information_unit
  realizationName := `Reg.D5.S3.Analytic.WalshVarianceEquality.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => (16 / 9) * v ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.WalshVarianceEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.WalshVarianceEquality
