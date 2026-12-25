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

namespace Parity

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x y z : ℤ} (_h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2),
    2 ∣ R.readout () () x ∧ 2 ∣ y ∧ 2 ∣ z

private theorem bad : ¬ arena.Law rejected := by
  intro h
  have hf := (h (x := 0) (y := 0) (z := 0) (by norm_num)).1
  change (2 : ℤ) ∣ 1 at hf
  norm_num at hf

def source : Registration arena (type_of% @even_of_sum_three_sq_four_dvd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨even_of_sum_three_sq_four_dvd, rejected, bad⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, by change (0 : ℤ) ≠ 1; decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@even_of_sum_three_sq_four_dvd) (Realization signature) Unit Unit where
  unitName := .str ``even_of_sum_three_sq_four_dvd "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.LegendreThreeSquares
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Parity

end Reg.D5.S3.QuadraticForms.LegendreThreeSquares
