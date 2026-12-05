import D5.S3.QuadraticForms.LegendreThreeSquares
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.QuadraticForms.LegendreThreeSquares

open _root_.D5.S3.QuadraticForms.LegendreThreeSquares
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ b => 8 * b + 7) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, (∃ x y z : ℚ, x^2 + y^2 + z^2 = n) ↔
    ¬∃ a b : ℕ, n = 4^a * R.readout () () b

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have allowed := (h 0).mp ⟨0, 0, 0, by norm_num⟩
  exact allowed ⟨0, 0, rfl⟩

def family : Registration arena (type_of% @rational_ternary_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rational_ternary_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change (7 : ℕ) ≠ 15
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_ternary_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuadraticForms.LegendreThreeSquares.rational_ternary_iff.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => 8 * b + 7) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.LegendreThreeSquares
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.LegendreThreeSquares
