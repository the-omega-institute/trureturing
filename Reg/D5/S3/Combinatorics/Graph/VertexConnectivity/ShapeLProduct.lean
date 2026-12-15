import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLProduct
import Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-! Source-bound audit of the product construction's upper connectivity bound. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLProduct

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

noncomputable section

private abbrev ProductCarrier (s : ℕ) := (ULift.{u} (Fin 2) × Fin 3 × Fin s) ⊕ (Fin 3 × Fin 2)

private abbrev productSignature : Signature where
  Params := ℕ
  State s := SimpleGraph (ProductCarrier.{u} s)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def productActual : Realization productSignature.{u} :=
  realize productSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def productErased : Realization productSignature.{u} :=
  realize productSignature (fun _ _ _ => 7) (fun e => nomatch e)

private abbrev productArena : Arena where
  signature := productSignature.{u}
  Law R := ∀ {s : ℕ}, 3 ≤ s →
    ∃ (G : SimpleGraph (ProductCarrier.{u} s)) (U : Finset (ProductCarrier.{u} s))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 2 * s) ∧ R.readout () s G ≤ 6

private theorem productErasedFails : ¬ productArena.{u}.Law productErased := by
  intro h
  obtain ⟨_, _, _, _, _, _, h⟩ := h (s := 3) le_rfl
  exact (by decide : ¬ (7 : ℕ) ≤ 6) h

def productFamily : Registration productArena.{u} (type_of% @exists_product_shapeL.{u}) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@exists_product_shapeL.{u}, productErased, productErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ productErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_twelve_shapeL.{u}
    refine ⟨6, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph (ProductCarrier.{u} 6))
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def productWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_product_shapeL.{u}) (Realization productSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLProduct.productUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLProduct.productFamily
  realizationSource := none
  generated := false
  arena := .source ⟨productArena.{u}⟩
  objectArena := .source ⟨productArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source productArena.{u} ⟨productFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLProduct
