import D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Shelling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the rank in the circular and Möbius ladder shellings. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Shelling

open _root_.BipartiteLadder (sourceCut3 sourceCut3_shellable)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => 2 * n - 3) (fun e => nomatch e)

private def zeroRank : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (hn : 5 ≤ n) (twisted : Bool),
    (sourceCut3 n hn twisted).IsPureShellableOfRank (R.readout () () n)

private theorem zero_rank_invalid : ¬ arena.Law zeroRank := by
  intro h
  have hn : 5 ≤ (5 : ℕ) := le_rfl
  have actualShelling := sourceCut3_shellable 5 hn false
  have zeroShelling : (sourceCut3 5 hn false).IsPureShellableOfRank 0 := h 5 hn false
  unfold PreAbstractSimplicialComplex.IsPureShellableOfRank at actualShelling zeroShelling
  obtain ⟨actualLength, actualFacets, actualNonempty, actualCard, _⟩ := actualShelling
  obtain ⟨zeroLength, zeroFacets, _, zeroCard, _⟩ := zeroShelling
  -- Both orders enumerate all facets. Compare the same facet in the two orders.
  let i : Fin actualLength := ⟨0, actualNonempty⟩
  let j : Fin zeroLength := zeroFacets.symm (actualFacets i)
  have sameFacet : zeroFacets j = actualFacets i := zeroFacets.apply_symm_apply _
  have rankEquality : (0 : ℕ) = 2 * 5 - 3 := calc
    0 = (zeroFacets j).val.card := (zeroCard j).symm
    _ = (actualFacets i).val.card := by rw [sameFacet]
    _ = 2 * 5 - 3 := actualCard i
  exact (by decide : (0 : ℕ) ≠ 2 * 5 - 3) rankEquality

def evidence : Registration arena (type_of% (@sourceCut3_shellable)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sourceCut3_shellable, zeroRank, zero_rank_invalid⟩
  sensitivity := sensitivity arena.Law actual zeroRank zero_rank_invalid
  dependence := by
    intro _
    refine ⟨(), 5, 6, ?_⟩
    change (2 * 5 - 3 : ℕ) ≠ 2 * 6 - 3
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@sourceCut3_shellable) (Realization signature) Unit Unit where
  unitName := `BipartiteLadder.sourceCut3_shellable.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Shelling.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => 2 * n - 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound certificate derives the escape origin from this selector.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Shelling
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Shelling
