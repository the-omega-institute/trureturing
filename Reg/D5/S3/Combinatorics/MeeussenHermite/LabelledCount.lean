import Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.MeeussenHermite.LabelledCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.MeeussenHermite.LabelledCount

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.MeeussenHermite
open Finset
open _root_.Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount (zero_axes_count)

noncomputable section


namespace labelledCount_formulaAudit

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r m : ℕ, R.readout () r m =
    ∑ t ∈ range (m + 1), r.choose t *
      ∑ K ∈ compressedSkeletons m t,
        ((r + 1).choose 2 - (forcedQuadratics K).card).choose (m - K.card)

def actual : Realization signature :=
  realize signature (fun _ r m => idealCount r m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := (labelledCount_formula 0 0).trans (h 0 0).symm
  change idealCount 0 0 = 0 at h₀
  simp [zero_axes_count] at h₀

def familyRegistration : Registration arena (type_of% (@labelledCount_formula)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨labelledCount_formula, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨0, 0, 1, ?_⟩
    change idealCount 0 0 ≠ idealCount 0 1
    simp [zero_axes_count]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@labelledCount_formula) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.labelledCount_formula.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.LabelledCount.labelledCount_formulaAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r m => idealCount r m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.LabelledCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end labelledCount_formulaAudit

end

end Reg.D5.S3.Combinatorics.MeeussenHermite.LabelledCount
