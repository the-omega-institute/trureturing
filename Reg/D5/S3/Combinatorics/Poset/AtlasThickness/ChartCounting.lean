import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Poset.AtlasThickness.ChartCounting
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the atlas chart-count inequality. -/

namespace Reg.D5.S3.Combinatorics.Poset.AtlasThickness.ChartCounting

open _root_.D5.S3.Combinatorics.Poset.AtlasThickness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ m k => k * 2 ^ m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the total chart budget at fixed word length. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m k : ℕ} {fs : Fin k → Word m → ℝ × ℝ},
    IsAtlas fs → 3 ^ m ≤ R.readout () m k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let charts : Fin 1 → Word 0 → ℝ × ℝ := fun _ _ => (0, 0)
  have hatlas : IsAtlas charts := by
    refine ⟨fun _ x y _ => Subsingleton.elim (α := Unit) x y, ?_⟩
    intro x
    refine ⟨0, fun y => ?_⟩
    exact ⟨fun _ => le_rfl, fun _ => trivial⟩
  have hbad := h (m := 0) (k := 1) (fs := charts) hatlas
  change 1 ≤ (0 : ℕ) at hbad
  omega

def source_registration : Registration arena (type_of% (@atlas_card_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@atlas_card_bound, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨0, 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@atlas_card_bound) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Poset.AtlasThickness.ChartCounting.atlas_card_bound_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Poset.AtlasThickness.ChartCounting.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m k => k * 2 ^ m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.AtlasThickness.ChartCounting
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Poset.AtlasThickness.ChartCounting
