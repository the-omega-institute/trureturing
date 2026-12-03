import D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix
open scoped Quaternion

noncomputable section

abbrev productSignature :=
  signature (Σ _ : Fin 3 → ℝ, Fin 3 → ℝ) (fun _ => Fin 3 → ℝ) (fun _ => ℍ[ℝ])

def directedProduct : Realization productSignature :=
  realize productSignature (fun _ p a => boundary a p.1 p.2) (fun e => nomatch e)

private def zeroProduct : Realization productSignature :=
  realize productSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev productArena : Arena where
  signature := productSignature
  Law R := ∀ a b c : Fin 3 → ℝ,
    R.readout () ⟨b, c⟩ a = (2 * Real.sqrt ((b ⬝ᵥ b) * (c ⬝ᵥ c))) • representative a b c

private abbrev unitAxis : Fin 3 → ℝ := ![1, 0, 0]

private theorem boundary_zero_first : boundary 0 unitAxis unitAxis = 0 := by
  rw [boundary_eq]
  have h : representative 0 unitAxis unitAxis = 0 := by
    apply Quaternion.ext
    · change boundaryScalar 0 unitAxis unitAxis = 0
      norm_num [boundaryScalar, vec3_dotProduct]
    · change (_ * (0 : Fin 3 → ℝ) 0 : ℝ) = 0
      simp
    · change (_ * (0 : Fin 3 → ℝ) 1 : ℝ) = 0
      simp
    · change (_ * (0 : Fin 3 → ℝ) 2 : ℝ) = 0
      simp
  rw [h, smul_zero]

private theorem boundary_unit_axis_ne_zero : boundary unitAxis unitAxis unitAxis ≠ 0 := by
  intro h
  have scalar := congrArg QuaternionAlgebra.re h
  rw [boundary_eq] at scalar
  change (2 * Real.sqrt ((unitAxis ⬝ᵥ unitAxis) * (unitAxis ⬝ᵥ unitAxis))) *
    boundaryScalar unitAxis unitAxis unitAxis = 0 at scalar
  norm_num [boundaryScalar, vec3_dotProduct] at scalar

private theorem zero_product_fails : ¬productArena.Law zeroProduct := by
  intro law
  exact boundary_unit_axis_ne_zero
    ((boundary_eq unitAxis unitAxis unitAxis).trans (law unitAxis unitAxis unitAxis).symm)

private theorem product_depends : ObservationalDependence productSignature directedProduct := by
  intro _
  refine ⟨⟨unitAxis, unitAxis⟩, unitAxis, 0, ?_⟩
  change boundary unitAxis unitAxis unitAxis ≠ boundary 0 unitAxis unitAxis
  rw [boundary_zero_first]
  exact boundary_unit_axis_ne_zero

def productEvidence : Registration productArena (type_of% @boundary_eq) where
  actual := directedProduct
  bridge := Iff.rfl
  variation := ⟨boundary_eq, zeroProduct, zero_product_fails⟩
  sensitivity := sensitivity productArena.Law directedProduct zeroProduct zero_product_fails
  dependence := product_depends

def productRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boundary_eq) (Realization productSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField.productUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField.productEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨productArena⟩
  objectArena := .source ⟨productArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source productArena ⟨productEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productSignature
    (fun _ p a => boundary a p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev fieldSignature :=
  signature (Σ _ : Fin 3 → ℚ, Fin 3 → ℚ) (fun _ => Fin 3 → ℚ) (fun _ => ℍ[ℝ])

def rationalDirectedProduct : Realization fieldSignature :=
  realize fieldSignature
    (fun _ p a => boundary (realVector a) (realVector p.1) (realVector p.2))
    (fun e => nomatch e)

private def zeroRationalProduct : Realization fieldSignature :=
  realize fieldSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev fieldArena : Arena where
  signature := fieldSignature
  Law R := ∀ (K : IntermediateField ℚ ℝ) {a b c : Fin 3 → ℚ},
    IsPositiveTriangle a b c →
      (HasProjectiveCoefficients K (R.readout () ⟨b, c⟩ a) ↔
        pairNormRadical a b ∈ K ∧ pairNormRadical b c ∈ K ∧ pairNormRadical c a ∈ K)

private abbrev rationalAxis : Fin 3 → ℚ := ![1, 0, 0]
private abbrev secondVertex : Fin 3 → ℚ := ![1, 1, 0]
private abbrev thirdVertex : Fin 3 → ℚ := ![1, 0, 1]

private theorem positive_example : IsPositiveTriangle rationalAxis secondVertex thirdVertex := by
  unfold IsPositiveTriangle
  refine ⟨?_, ?_, ?_, ?_⟩
  · erw [Matrix.det_fin_three]
    norm_num [rationalAxis, secondVertex, thirdVertex]
  all_goals norm_num [vec3_dotProduct, rationalAxis, secondVertex, thirdVertex]

private theorem zero_rational_product_fails : ¬fieldArena.Law zeroRationalProduct := by
  intro law
  have h := (law (⊤ : IntermediateField ℚ ℝ) positive_example).mpr
    ⟨IntermediateField.mem_top, IntermediateField.mem_top, IntermediateField.mem_top⟩
  exact h.1 rfl

private abbrev alternateFirstVertex : Fin 3 → ℚ := ![2, 1, 0]

private theorem rational_product_depends :
    ObservationalDependence fieldSignature rationalDirectedProduct := by
  intro _
  refine ⟨⟨secondVertex, thirdVertex⟩, rationalAxis, alternateFirstVertex, ?_⟩
  intro h
  have him := congrArg QuaternionAlgebra.imJ h
  change (boundary (realVector rationalAxis) (realVector secondVertex)
    (realVector thirdVertex)).imJ =
      (boundary (realVector alternateFirstVertex) (realVector secondVertex)
        (realVector thirdVertex)).imJ at him
  rw [boundary_eq, boundary_eq] at him
  let b := realVector secondVertex
  let c := realVector thirdVertex
  let a := realVector rationalAxis
  let a' := realVector alternateFirstVertex
  change (2 * Real.sqrt ((b ⬝ᵥ b) * (c ⬝ᵥ c))) * ((Matrix.det ![a, b, c]) * a 1) =
    (2 * Real.sqrt ((b ⬝ᵥ b) * (c ⬝ᵥ c))) * ((Matrix.det ![a', b, c]) * a' 1) at him
  have hdet : Matrix.det ![a', b, c] = 1 := by
    erw [Matrix.det_fin_three]
    norm_num [a', b, c, realVector, alternateFirstVertex, secondVertex, thirdVertex]
  rw [hdet] at him
  norm_num [a, a', b, c, realVector, rationalAxis, alternateFirstVertex,
    secondVertex, thirdVertex, vec3_dotProduct] at him

def fieldEvidence : Registration fieldArena (type_of% @boundary_coefficients_iff) where
  actual := rationalDirectedProduct
  bridge := Iff.rfl
  variation := ⟨@boundary_coefficients_iff, zeroRationalProduct, zero_rational_product_fails⟩
  sensitivity := sensitivity fieldArena.Law rationalDirectedProduct zeroRationalProduct
    zero_rational_product_fails
  dependence := rational_product_depends

def fieldRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boundary_coefficients_iff) (Realization fieldSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField.fieldUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField.fieldEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨fieldArena⟩
  objectArena := .source ⟨fieldArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fieldArena ⟨fieldEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fieldSignature
    (fun _ p a => boundary (realVector a) (realVector p.1) (realVector p.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField
