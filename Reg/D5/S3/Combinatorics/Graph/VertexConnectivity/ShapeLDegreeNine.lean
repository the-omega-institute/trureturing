import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine
import Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-! Source-bound audits of vertex connectivity in the universal bound and the sharp instance. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

noncomputable section

private abbrev WitnessVertex := (Fin 3 × (Fin 5 × Fin 3)) ⊕ Fin 5

private theorem liftedWitness :
    ∃ (G : SimpleGraph (ULift.{u} WitnessVertex)) (U : Finset (ULift.{u} WitnessVertex))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 9) := by
  obtain ⟨G, U, adj, hL, hconn, hreg, _⟩ := exists_degree_nine_shapeL
  let : DecidableRel G.Adj := adj
  let H := G.comap (Equiv.ulift : ULift.{u} WitnessVertex ≃ WitnessVertex)
  let adjH : DecidableRel H.Adj := fun v w => adj v.down w.down
  let : DecidableRel H.Adj := adjH
  let e : H ≃g G := SimpleGraph.Iso.comap Equiv.ulift G
  let S := U.map e.toEquiv.symm.toEmbedding
  have mem (v : ULift.{u} WitnessVertex) : v ∈ S ↔ e v ∈ U := by
    simp [S, Finset.mem_map_equiv]
  have symm_mem (v : WitnessVertex) : e.symm v ∈ S ↔ v ∈ U := by
    rw [mem, e.apply_symm_apply]
  let lift (f : G ≃g G) := (e.trans f).trans e.symm
  have lift_apply (f : G ≃g G) (v : ULift.{u} WitnessVertex) :
      lift f v = e.symm (f (e v)) := rfl
  have lift_image {f : G ≃g G} {v w : ULift.{u} WitnessVertex}
      (h : f (e v) = e w) : lift f v = w := by
    rw [lift_apply, h, e.symm_apply_apply]
  refine ⟨H, S, adjH, ?_, e.connected_iff.mpr hconn, fun v =>
    (e.degree_eq v).symm.trans (hreg (e v))⟩
  constructor
  · intro f v
    rw [mem, mem]
    have h := hL.preserves ((e.symm.trans f).trans e) (e v)
    change e (f (e.symm (e v))) ∈ U ↔ e v ∈ U at h
    rwa [e.symm_apply_apply] at h
  · intro v w h
    obtain ⟨f, hf⟩ := hL.vertex_trans ((mem v).symm.trans (h.trans (mem w)))
    exact ⟨lift f, lift_image hf⟩
  · intro v w hv hw hadj
    exact hL.no_adj_outside (hv ∘ (mem v).mpr) (hw ∘ (mem w).mpr) (e.map_adj_iff.mpr hadj)
  · obtain ⟨v, hv, w, hw, hadj⟩ := hL.internal_nonempty
    exact ⟨e.symm v, (symm_mem v).mpr hv, e.symm w, (symm_mem w).mpr hw,
      e.symm.map_adj_iff.mpr hadj⟩
  · obtain ⟨v, hv, w, hw, hadj⟩ := hL.cross_nonempty
    exact ⟨e.symm v, (symm_mem v).mpr hv, e.symm w, hw ∘ (symm_mem w).mp,
      e.symm.map_adj_iff.mpr hadj⟩
  · intro v w x y hv hw hx hy hvw hxy
    obtain ⟨f, h | h⟩ := hL.internal_trans ((mem v).mp hv) ((mem w).mp hw)
      ((mem x).mp hx) ((mem y).mp hy) (e.map_adj_iff.mpr hvw) (e.map_adj_iff.mpr hxy)
    · exact ⟨lift f, Or.inl ⟨lift_image h.1, lift_image h.2⟩⟩
    · exact ⟨lift f, Or.inr ⟨lift_image h.1, lift_image h.2⟩⟩
  · intro v w x y hv hw hx hy hvw hxy
    obtain ⟨f, hf, hf'⟩ := hL.cross_trans ((mem v).mp hv) (hw ∘ (mem w).mpr)
      ((mem x).mp hx) (hy ∘ (mem y).mpr) (e.map_adj_iff.mpr hvw) (e.map_adj_iff.mpr hxy)
    exact ⟨lift f, lift_image hf, lift_image hf'⟩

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
    {U : Finset V} [DecidableRel G.Adj], G.Connected → (∀ v, G.degree v = 9) → ShapeL G U →
    5 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem boundErasedFails : ¬ boundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg⟩ := liftedWitness.{u}
  exact (by decide : ¬ (5 : ℕ) ≤ 0) (@h _ _ _ G U adj hconn hreg hL)

def boundFamily : Registration boundArena.{u}
    (type_of% @five_le_vertexConnectivity_of_degree_nine.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@five_le_vertexConnectivity_of_degree_nine.{u}, boundErased, boundErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ boundErasedFails
  dependence := by
    intro _
    obtain ⟨G, U, adj, hL, hconn, hreg⟩ := liftedWitness.{u}
    have h := @five_le_vertexConnectivity_of_degree_nine _ _ _ G U adj hconn hreg hL
    refine ⟨⟨ULift.{u} WitnessVertex, inferInstance, inferInstance⟩, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph (ULift.{u} WitnessVertex))
    rw [ShapeL.emptyGraphConnectivity]
    omega

def degreeNineBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@five_le_vertexConnectivity_of_degree_nine.{u})
      (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine.boundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine.boundFamily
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
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine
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
  State _ := SimpleGraph WitnessVertex
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def witnessActual : Realization witnessSignature :=
  realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def witnessErased : Realization witnessSignature :=
  realize witnessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev witnessArena : Arena where
  signature := witnessSignature
  Law R := ∃ (G : SimpleGraph WitnessVertex) (U : Finset WitnessVertex)
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 9) ∧ R.readout () () G = 5

private theorem witnessErasedFails : ¬ witnessArena.Law witnessErased := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact (by decide : (0 : ℕ) ≠ 5) h

def witnessFamily : Registration witnessArena
    (type_of% @exists_degree_nine_shapeL) where
  actual := witnessActual
  bridge := Iff.rfl
  variation := ⟨exists_degree_nine_shapeL, witnessErased, witnessErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ witnessErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ := exists_degree_nine_shapeL
    refine ⟨(), G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph WitnessVertex)
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def degreeNineWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      exists_degree_nine_shapeL (Realization witnessSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine.witnessUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine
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

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLDegreeNine
