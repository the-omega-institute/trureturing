import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe which cycle counts admit the four prescribed attachment magnitudes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open OrnamentBlocks

private theorem zero_cycles_impossible (n L : ℕ) :
    ¬ HasMagnitudes n 0 L {1, 2, 3, 4} := by
  rintro ⟨offset, _, support⟩
  have h : 1 ∈ magnitudes (rowWeight offset) := by simp [support]
  obtain ⟨v, _, _⟩ := Finset.mem_image.mp h
  exact Fin.elim0 v.1

namespace fourNode_quadrilaterals

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ n p => HasMagnitudes n p 4 {1, 2, 3, 4})
    (fun e => nomatch e)

private def impossible : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n p : ℕ}, 4 ≤ p → R.readout () n p

private theorem impossible_fails : ¬ arena.Law impossible := by
  intro h
  exact h (n := 0) (p := 4) (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨0, 4, 0, ?_⟩
  change HasMagnitudes 0 4 4 {1, 2, 3, 4} ≠ HasMagnitudes 0 0 4 {1, 2, 3, 4}
  intro eq
  have witness : HasMagnitudes 0 4 4 {1, 2, 3, 4} :=
    fourNode_quadrilaterals (n := 0) (p := 4) (by decide)
  exact zero_cycles_impossible 0 4 (Eq.mp eq witness)

def family : Registration arena (type_of% @fourNode_quadrilaterals) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fourNode_quadrilaterals, impossible, impossible_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ impossible_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourNode_quadrilaterals) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks.fourNode_quadrilaterals
    "__information_unit"
  realizationName := .str (.str
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
    "fourNode_quadrilaterals")
    "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ n p => HasMagnitudes n p 4 {1, 2, 3, 4}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end fourNode_quadrilaterals

namespace fourNode_triangles_multiple

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ n p => HasMagnitudes n p 3 {1, 2, 3, 4})
    (fun e => nomatch e)

private def impossible : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n p : ℕ}, 8 ≤ p → p % 4 = 0 → R.readout () n p

private theorem impossible_fails : ¬ arena.Law impossible := by
  intro h
  exact h (n := 0) (p := 8) (by decide) (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨0, 8, 0, ?_⟩
  change HasMagnitudes 0 8 3 {1, 2, 3, 4} ≠ HasMagnitudes 0 0 3 {1, 2, 3, 4}
  intro eq
  have witness : HasMagnitudes 0 8 3 {1, 2, 3, 4} :=
    fourNode_triangles_multiple (n := 0) (p := 8) (by decide) (by decide)
  exact zero_cycles_impossible 0 3 (Eq.mp eq witness)

def family : Registration arena (type_of% @fourNode_triangles_multiple) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fourNode_triangles_multiple, impossible, impossible_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ impossible_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourNode_triangles_multiple) (Realization signature) Type Unit where
  unitName := .str (.str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
    "fourNode_triangles_multiple")
    "__information_unit"
  realizationName := .str (.str
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
    "fourNode_triangles_multiple")
    "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ n p => HasMagnitudes n p 3 {1, 2, 3, 4}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end fourNode_triangles_multiple

namespace fourNode_triangles_odd

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ p => HasMagnitudes (if p % 4 = 3 then 7 else 4) p 3 {1, 2, 3, 4})
    (fun e => nomatch e)

private def impossible : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ}, 7 ≤ p → p % 2 = 1 → R.readout () () p

private theorem impossible_fails : ¬ arena.Law impossible := by
  intro h
  exact h (p := 7) (by decide) (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 7, 0, ?_⟩
  change HasMagnitudes 7 7 3 {1, 2, 3, 4} ≠ HasMagnitudes 4 0 3 {1, 2, 3, 4}
  intro eq
  have witness : HasMagnitudes 7 7 3 {1, 2, 3, 4} :=
    fourNode_triangles_odd (p := 7) (by decide) (by decide)
  exact zero_cycles_impossible 4 3 (Eq.mp eq witness)

def family : Registration arena (type_of% @fourNode_triangles_odd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fourNode_triangles_odd, impossible, impossible_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ impossible_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourNode_triangles_odd) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks.fourNode_triangles_odd
    "__information_unit"
  realizationName := .str (.str
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
    "fourNode_triangles_odd")
    "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => HasMagnitudes (if p % 4 = 3 then 7 else 4) p 3 {1, 2, 3, 4}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end fourNode_triangles_odd

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
