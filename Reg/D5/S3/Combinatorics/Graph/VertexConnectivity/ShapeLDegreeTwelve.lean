import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve
import Reg.Support.DependentFamily

/-! Source-bound audits of vertex connectivity in the universal bound and the sharp instance. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_minDegree vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

noncomputable section

private abbrev WitnessVertex := (ULift.{u} (Fin 2) × Fin 3 × Fin 6) ⊕ (Fin 3 × Fin 2)

private theorem emptyGraphConnectivity :
    vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u}) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [SimpleGraph.minDegree_bot_eq_zero] using
    connectivity_le_minDegree (⊥ : SimpleGraph WitnessVertex.{u})

private theorem unitSensitivity {A : Arena} (actual erased : Realization A.signature)
    (h : ¬ A.Law erased) [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor]
    (ha : actual.anchor = erased.anchor) : Sensitivity A actual :=
  ⟨fun i => ⟨erased, fun j hj => (hj (Subsingleton.elim j i)).elim, ha, h⟩, isEmptyElim⟩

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
    {U : Finset V} [DecidableRel G.Adj], G.Connected → (∀ v, G.degree v = 12) → ShapeL G U →
    6 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem boundErasedFails : ¬ boundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg, _⟩ := exists_degree_twelve_shapeL.{u}
  letI := adj
  exact (by decide : ¬ (6 : ℕ) ≤ 0) (h (G := G) (U := U) hconn hreg hL)

def boundFamily : Registration boundArena.{u}
    (type_of% @six_le_vertexConnectivity_of_degree_twelve.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@six_le_vertexConnectivity_of_degree_twelve.{u}, boundErased, boundErasedFails⟩
  sensitivity := unitSensitivity _ _ boundErasedFails rfl
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_twelve_shapeL.{u}
    refine ⟨⟨WitnessVertex.{u}, inferInstance, inferInstance⟩, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u})
    rw [h, emptyGraphConnectivity]
    decide

def degreeTwelveBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@six_le_vertexConnectivity_of_degree_twelve.{u}) (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve.boundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve.boundFamily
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
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev witnessSignature : Signature where
  Params := Unit
  State _ := SimpleGraph WitnessVertex.{u}
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def witnessActual : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def witnessErased : Realization witnessSignature.{u} :=
  realize witnessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev witnessArena : Arena where
  signature := witnessSignature.{u}
  Law R := ∃ (G : SimpleGraph WitnessVertex.{u}) (U : Finset WitnessVertex.{u})
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 12) ∧ R.readout () () G = 6

private theorem witnessErasedFails : ¬ witnessArena.{u}.Law witnessErased := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact (by decide : (0 : ℕ) ≠ 6) h

def witnessFamily : Registration witnessArena.{u}
    (type_of% @exists_degree_twelve_shapeL.{u}) where
  actual := witnessActual
  bridge := Iff.rfl
  variation := ⟨exists_degree_twelve_shapeL.{u}, witnessErased, witnessErasedFails⟩
  sensitivity := unitSensitivity _ _ witnessErasedFails rfl
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_twelve_shapeL.{u}
    refine ⟨(), G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph WitnessVertex.{u})
    rw [h, emptyGraphConnectivity]
    decide

def degreeTwelveWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_degree_twelve_shapeL.{u}) (Realization witnessSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve.witnessUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena.{u}⟩
  objectArena := .source ⟨witnessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena.{u} ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeTwelve
