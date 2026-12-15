import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
import Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-! Source-bound audit of vertex connectivity in the even-degree lower bound. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

noncomputable section

private abbrev WitnessVertex := (ULift.{u} (Fin 2) × Fin 3 × Fin 6) ⊕ (Fin 3 × Fin 2)

private abbrev boundSignature : Signature where
  Params := Σ V : Type u, Σ _ : Fintype V, DecidableEq V
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def boundActual : Realization boundSignature.{u} :=
  realize boundSignature (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G)
    (fun e => nomatch e)

private def boundErased : Realization boundSignature.{u} :=
  realize boundSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev boundArena : Arena where
  signature := boundSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {d : ℕ}, 12 ≤ d → Even d →
    (d % 6 = 0 ∨ d % 6 = 2) → G.Connected → (∀ v, G.degree v = d) → ShapeL G U →
    6 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem boundErasedFails : ¬ boundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg, _⟩ := exists_degree_twelve_shapeL.{u}
  letI := adj
  exact (by decide : ¬ (6 : ℕ) ≤ 0) (h (G := G) (U := U) (d := 12) (by decide) ⟨6, rfl⟩ (Or.inl rfl) hconn hreg hL)

def boundFamily : Registration boundArena.{u}
    (type_of% @six_le_vertexConnectivity_of_even_degree.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@six_le_vertexConnectivity_of_even_degree.{u}, boundErased, boundErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ boundErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_twelve_shapeL.{u}
    refine ⟨⟨WitnessVertex.{u}, inferInstance, inferInstance⟩, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u})
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def evenDegreeBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@six_le_vertexConnectivity_of_even_degree.{u}) (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.boundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena.{u}⟩
  objectArena := .source ⟨boundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena.{u} ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
