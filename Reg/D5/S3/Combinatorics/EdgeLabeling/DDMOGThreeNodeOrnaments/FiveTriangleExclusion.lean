import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangleExclusion
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the balance of the offset bijection at each base order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangleExclusion

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open FiveTriangles OrnamentBlocks

private abbrev Offsets := Fin 5 × Fin 3 ≃ Fin 15

private noncomputable def fourMagnitudes : Offsets :=
  table (p := 5) (L := 3) #v[0, 1, 2,  3, 4, 5,  6, 7, 8,  9, 10, 13,  11, 12, 14] (by decide)

private noncomputable def twoMagnitudes : Offsets :=
  table (p := 5) (L := 3) #v[0, 2, 1,  3, 5, 4,  6, 8, 7,  9, 10, 11,  12, 13, 14] (by decide)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => Offsets) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ n offset => Balanced n offset (rowWeight offset)) (fun e => nomatch e)

private def always : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n (offset : Offsets),
    (∀ k ∈ magnitudes (rowWeight offset), k ≤ n) →
    (magnitudes (rowWeight offset)).card = 4 → ¬ R.readout () n offset

private theorem always_fails : ¬ arena.Law always := by
  intro h
  exact h 10 fourMagnitudes (by decide) (by decide) trivial

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨10, twoMagnitudes, fourMagnitudes, ?_⟩
  change Balanced 10 twoMagnitudes (rowWeight twoMagnitudes) ≠
    Balanced 10 fourMagnitudes (rowWeight fourMagnitudes)
  intro eq
  have htwo : Balanced 10 twoMagnitudes (rowWeight twoMagnitudes) := by
    unfold Balanced
    decide
  exact no_five_triangle_ornament_four 10 fourMagnitudes (by decide) (by decide) (eq ▸ htwo)

def family : Registration arena (type_of% @no_five_triangle_ornament_four) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨no_five_triangle_ornament_four, always, always_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ always_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_five_triangle_ornament_four) (Realization signature) Type Unit where
  unitName := .str (.str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangles
    "no_five_triangle_ornament_four")
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangleExclusion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n offset => Balanced n offset (rowWeight offset))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangleExclusion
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
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangleExclusion
