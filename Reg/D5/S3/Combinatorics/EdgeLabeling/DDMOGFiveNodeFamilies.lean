import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the feasible common lengths as a function of the cycle count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => fiveNodeLengths p) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ}, 6 ≤ p →
    IsLeast (R.readout () () p) (if p % 4 = 2 then 4 else 3) ∧
    (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g →
      (if p % 4 = 0 ∨ p % 4 = 2 then 5 ≤ Fintype.card V
        else Fintype.card V = (if p % 4 = 3 then 7 else 6)) →
      let L := if p % 4 = 2 then 4 else 3
      letI : NeZero L := ⟨by dsimp [L]; split <;> decide⟩
      ∃ h, WeightedSum.UnshiftedAttachment 5 G g (WeightedSum.cycles p L) h)

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact (h (p := 6) (by decide)).1.1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 6, 7, ?_⟩
  change fiveNodeLengths 6 ≠ fiveNodeLengths 7
  intro heq
  have h6 : IsLeast (fiveNodeLengths 6) 4 :=
    (fiveNode_minimum_lengths_ge_six (p := 6) (by decide)).1
  have h7 : IsLeast (fiveNodeLengths 7) 3 :=
    (fiveNode_minimum_lengths_ge_six (p := 7) (by decide)).1
  have h3 : 3 ∈ fiveNodeLengths 6 := heq.symm ▸ h7.1
  have := h6.2 h3
  omega

def family : Registration arena (type_of% @fiveNode_minimum_lengths_ge_six) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fiveNode_minimum_lengths_ge_six, empty, empty_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiveNode_minimum_lengths_ge_six) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => fiveNodeLengths p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
