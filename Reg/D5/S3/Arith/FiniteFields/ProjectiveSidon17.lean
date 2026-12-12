import D5.S3.Arith.FiniteFields.ProjectiveSidon17
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The source observation is the cardinality in the quantified upper bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon17

open _root_.D5.S3.Arith.FiniteFields.ProjectiveSidon17 (IsProjectiveTwoSidon result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset (ZMod 17)) (fun _ => ℕ)

private def arena : Arena where
  signature := signature
  Law R :=
    ({0, 1, 4, 8, 11, 16} : Finset (ZMod 17)).card = 6 ∧
      IsProjectiveTwoSidon ({0, 1, 4, 8, 11, 16} : Finset (ZMod 17)) ∧
      ∀ s : Finset (ZMod 17), IsProjectiveTwoSidon s → R.readout () () s ≤ 6

private def shiftedCardinality : Realization signature :=
  realize signature (fun _ _ s => s.card + 1) (fun anchor => nomatch anchor)

private theorem shiftedCardinality_rejected : ¬ arena.Law shiftedCardinality := by
  intro h
  let s : Finset (ZMod 17) := {0, 1, 4, 8, 11, 16}
  have hcard : s.card = 6 := result.1
  have hsidon : IsProjectiveTwoSidon s := result.2.1
  have hle : s.card + 1 ≤ 6 := h.2.2 s hsidon
  rw [hcard] at hle
  exact (by decide : ¬ (6 : ℕ) + 1 ≤ 6) hle

def cardinalityEvidence : Registration arena (type_of% result) where
  actual := realize signature (fun _ _ s => s.card) (fun anchor => nomatch anchor)
  bridge := Iff.rfl
  variation := ⟨result, shiftedCardinality, shiftedCardinality_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law _ shiftedCardinality shiftedCardinality_rejected
  dependence := by
    intro _
    refine ⟨(), (∅ : Finset (ZMod 17)), ({0} : Finset (ZMod 17)), ?_⟩
    change (∅ : Finset (ZMod 17)).card ≠ ({0} : Finset (ZMod 17)).card
    simp

def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      result (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.ProjectiveSidon17.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon17.cardinalityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨cardinalityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FiniteFields.ProjectiveSidon17
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon17
