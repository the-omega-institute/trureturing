import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower
import Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-! Source-bound audits of the connectivity bounds and sharpness at odd prime-power parameters. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

noncomputable section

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

private abbrev primePowerBoundArena : Arena where
  signature := boundSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {p e : ℕ}, Nat.Prime p → 3 ≤ p → 2 ≤ e →
    G.Connected → (∀ v, G.degree v = 3 * p ^ e + 1) → ShapeL G U →
    6 ≤ R.readout () ⟨V, inferInstance, inferInstance⟩ G

private theorem boundErasedFails : ¬ primePowerBoundArena.{u}.Law boundErased := by
  intro h
  obtain ⟨G, U, adj, hL, hconn, hreg, _⟩ :=
    exists_three_mul_prime_power_add_one_shapeL.{u} (p := 3) (e := 2) (by decide) le_rfl le_rfl
  let _ := adj
  exact (by decide : ¬ (6 : ℕ) ≤ 0)
    (h (G := G) (U := U) (p := 3) (e := 2) (by decide) le_rfl le_rfl hconn hreg hL)

def boundFamily : Registration primePowerBoundArena.{u}
    (type_of% @six_le_vertexConnectivity_of_three_mul_prime_power_add_one.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation :=
    ⟨@six_le_vertexConnectivity_of_three_mul_prime_power_add_one.{u}, boundErased, boundErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ boundErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ :=
      exists_three_mul_prime_power_add_one_shapeL.{u} (p := 3) (e := 2) (by decide) le_rfl le_rfl
    refine ⟨⟨_, inferInstance, inferInstance⟩, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph _)
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def primePowerDegreeBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@six_le_vertexConnectivity_of_three_mul_prime_power_add_one.{u})
      (Realization boundSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower.boundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨primePowerBoundArena.{u}⟩
  objectArena := .source ⟨primePowerBoundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source primePowerBoundArena.{u} ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature
    (fun _ p G => @vertexConnectivity p.1 p.2.1 p.2.2 G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev PrimePowerWitnessVertex (p e : ℕ) :=
  (ULift.{u} (Fin 2) × Fin 3 × Fin ((3 * p ^ e + 1) / 2)) ⊕ (Fin 3 × Fin 2)

private abbrev primePowerWitnessSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State pe := SimpleGraph (PrimePowerWitnessVertex.{u} pe.1 pe.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def primePowerWitnessActual : Realization primePowerWitnessSignature.{u} :=
  realize primePowerWitnessSignature (fun _ _ G => vertexConnectivity G) (fun e => nomatch e)

private def primePowerWitnessErased : Realization primePowerWitnessSignature.{u} :=
  realize primePowerWitnessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev primePowerWitnessArena : Arena where
  signature := primePowerWitnessSignature.{u}
  Law R := ∀ {p e : ℕ}, Nat.Prime p → 3 ≤ p → 2 ≤ e →
    ∃ (G : SimpleGraph (PrimePowerWitnessVertex.{u} p e))
      (U : Finset (PrimePowerWitnessVertex.{u} p e))
      (adj : DecidableRel G.Adj),
      let _ := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 3 * p ^ e + 1) ∧ R.readout () ⟨p, e⟩ G = 6

private theorem witnessErasedFails : ¬ primePowerWitnessArena.{u}.Law primePowerWitnessErased := by
  intro h
  obtain ⟨_, _, _, _, _, _, h⟩ := h (p := 3) (e := 2) (by decide) le_rfl le_rfl
  exact (by decide : (0 : ℕ) ≠ 6) h

def witnessFamily : Registration primePowerWitnessArena.{u}
    (type_of% @exists_three_mul_prime_power_add_one_shapeL.{u}) where
  actual := primePowerWitnessActual
  bridge := Iff.rfl
  variation := ⟨@exists_three_mul_prime_power_add_one_shapeL.{u},
    primePowerWitnessErased, witnessErasedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ witnessErasedFails
  dependence := by
    intro _
    obtain ⟨G, _, _, _, _, _, h⟩ :=
      exists_three_mul_prime_power_add_one_shapeL.{u} (p := 3) (e := 2) (by decide) le_rfl le_rfl
    refine ⟨⟨3, 2⟩, G, ⊥, ?_⟩
    change vertexConnectivity G ≠ vertexConnectivity (⊥ : SimpleGraph _)
    rw [h, ShapeL.emptyGraphConnectivity]
    decide

def primePowerDegreeWitnessAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_three_mul_prime_power_add_one_shapeL.{u})
      (Realization primePowerWitnessSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower.witnessUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨primePowerWitnessArena.{u}⟩
  objectArena := .source ⟨primePowerWitnessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source primePowerWitnessArena.{u} ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize primePowerWitnessSignature
    (fun _ _ G => vertexConnectivity G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLPrimePower
