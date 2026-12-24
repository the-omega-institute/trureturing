import D5.S3.Factorization.PowerTwoDifferenceSquare
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Factorization.PowerTwoDifferenceSquare

open _root_.D5.S3.Factorization.PowerTwoDifferenceSquare
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev squareArena : Arena where
  signature := signature
  Law R := ∀ (d L : ℕ), 1 ≤ d →
    (IsSquare ((2 ^ d : ℤ) ^ (R.readout () () L) - (2 ^ d - 1) ^ L) ↔ L ≤ 1 ∨ (d = 3 ∧ L = 3))

private theorem square_rejected : ¬ squareArena.Law one := by
  intro h
  have h1 : IsSquare ((2 ^ 1 : ℤ) ^ 1 - (2 ^ 1 - 1) ^ 2) ↔ 2 ≤ 1 ∨ (1 = 3 ∧ 2 = 3) :=
    h 1 2 (le_refl 1)
  have h2 := h1.1 ⟨1, by norm_num⟩
  omega

def squareFamily : Registration squareArena (type_of% @isSquare_two_pow_pow_sub_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isSquare_two_pow_pow_sub_iff,one,square_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ square_rejected
  dependence := depends

def squareRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isSquare_two_pow_pow_sub_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Factorization.PowerTwoDifferenceSquare.isSquare_two_pow_pow_sub_iff.__information_unit
  realizationName := `Reg.D5.S3.Factorization.PowerTwoDifferenceSquare.squareFamily
  realizationSource := none
  generated := false
  arena := .source ⟨squareArena⟩
  objectArena := .source ⟨squareArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source squareArena ⟨squareFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.PowerTwoDifferenceSquare
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Factorization.PowerTwoDifferenceSquare
