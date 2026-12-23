import D5.S3.Combinatorics.Graph.EdgeColouring.OddCompleteProduct
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The palette threshold as a dependent readout of the two complete graph orders. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.OddCompleteProduct

open _root_.OddCompleteProduct
open _root_.OddLexCycle (AVDColorable)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev thresholdSignature : Signature :=
  signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization thresholdSignature :=
  realize thresholdSignature
    (fun _ m n => if m = 1 ∨ n = 1 then 1 else (m - 1) * (n - 1) + 2)
    (fun e => nomatch e)

private def intervention : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := thresholdSignature
  Law R := ∀ {m n k : ℕ}, Odd m → Odd n →
    (AVDColorable (completeProduct m n) k ↔ R.readout () m n ≤ k)

private theorem intervention_fails : ¬ arena.Law intervention := by
  intro h
  have h₁ : Odd (1 : ℕ) := odd_one
  have hcolor := (@h 1 1 0 h₁ h₁).mpr (show (0 : ℕ) ≤ 0 from le_refl 0)
  have hthreshold := (avd_odd_complete_product_iff h₁ h₁).mp hcolor
  simpa using hthreshold

private def family : Registration arena (type_of% @avd_odd_complete_product_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@avd_odd_complete_product_iff, intervention, intervention_fails⟩
  sensitivity := sensitivity arena.Law actual intervention intervention_fails
  dependence := by
    intro i
    refine ⟨3, 1, 3, ?_⟩
    change (1 : ℕ) ≠ 6
    decide

def exactPaletteBinding : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@avd_odd_complete_product_iff) (Realization thresholdSignature) Unit Unit where
  unitName := `OddCompleteProduct.avd_odd_complete_product_iff.__information_unit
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
  readout := some (realize thresholdSignature
    (fun _ m n => if m = 1 ∨ n = 1 then 1 else (m - 1) * (n - 1) + 2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.OddCompleteProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.OddCompleteProduct
