import D5.S3.Arith.FiniteFields.ProjectiveSidon13
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The source observation is the cardinality of the quantified subset. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon13

open _root_.D5.S3.Arith.FiniteFields.ProjectiveSidon13 (IsProjectiveTwoSidon result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset (ZMod 13)) (fun _ => ℕ)

private def arena : Arena where
  signature := signature
  Law R :=
    ({0, 1, 2, 3, 4} : Finset (ZMod 13)).card = 5 ∧
      ∀ s : Finset (ZMod 13), IsProjectiveTwoSidon s ↔ R.readout () () s ≤ 5

private def shiftedCardinality : Realization signature :=
  realize signature (fun _ _ s => s.card + 1) (fun anchor => nomatch anchor)

private theorem shiftedCardinality_rejected : ¬ arena.Law shiftedCardinality := by
  intro h
  let s : Finset (ZMod 13) := {0, 1, 2, 3, 4}
  have hcard : s.card = 5 := result.1
  have hsidon : IsProjectiveTwoSidon s := (result.2 s).2 hcard.le
  have hle : s.card + 1 ≤ 5 := (h.2 s).1 hsidon
  rw [hcard] at hle
  exact (by decide : ¬ (5 : ℕ) + 1 ≤ 5) hle

def cardinalityEvidence : Registration arena (type_of% result) where
  actual := realize signature (fun _ _ s => s.card) (fun anchor => nomatch anchor)
  bridge := Iff.rfl
  variation := ⟨result, shiftedCardinality, shiftedCardinality_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law _ shiftedCardinality shiftedCardinality_rejected
  dependence := by
    intro _
    refine ⟨(), (∅ : Finset (ZMod 13)), ({0} : Finset (ZMod 13)), ?_⟩
    change (∅ : Finset (ZMod 13)).card ≠ ({0} : Finset (ZMod 13)).card
    simp

def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      result (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.ProjectiveSidon13.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon13.cardinalityEvidence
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
    owner := `D5.S3.Arith.FiniteFields.ProjectiveSidon13
    definition := none
    coordinates := #[]
    readouts := #[{
      -- The occurrence of `s.card` in the universal classification over `s`.
      path := #["arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon13
