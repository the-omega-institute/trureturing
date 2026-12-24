import D5.S3.Combinatorics.Graph.EdgeColouring.OddDirectProductPalette
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The native product palette size as a readout of the column order for each row order. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.OddDirectProductPalette

open _root_.OddDirectProductFactors
open _root_.OddLexCycle (AVDColorable)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev paletteSignature : Signature :=
  signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization paletteSignature :=
  realize paletteSignature (fun _ r n => 2 * r * (n - 1) + 2) (fun e => nomatch e)

private def intervention : Realization paletteSignature :=
  realize paletteSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := paletteSignature
  Law R := ∀ {r n : ℕ} [NeZero r] [NeZero n] [Fact (1 < n)], 5 ≤ n → Odd n →
    AVDColorable (directProduct r n) (R.readout () r n)

private theorem intervention_fails : ¬ arena.Law intervention := by
  intro h
  haveI : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  obtain ⟨c, _⟩ := @h 1 5 inferInstance inferInstance inferInstance (by decide) (by decide)
  exact Fin.elim0 (c.vertex (none, 0))

private def family : Registration arena (type_of% @avd_odd_product_large) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@avd_odd_product_large, intervention, intervention_fails⟩
  sensitivity := sensitivity arena.Law actual intervention intervention_fails
  dependence := by
    intro i
    refine ⟨1, 5, 7, ?_⟩
    change (10 : ℕ) ≠ 14
    decide

def largePaletteBinding : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@avd_odd_product_large) (Realization paletteSignature) Unit Unit where
  unitName := `OddDirectProductFactors.avd_odd_product_large.__information_unit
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
  readout := some (realize paletteSignature (fun _ r n => 2 * r * (n - 1) + 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.OddDirectProductPalette
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.OddDirectProductPalette
