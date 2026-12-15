import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
import Reg.Support.DependentFamily

/-! The dependence of the composite-degree bound on the least prime divisor. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ d => d.minFac + 1) (fun e => nomatch e)

private def intervention : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} [DecidableRel G.Adj] {d : ℕ}, 2 ≤ d → ¬ Nat.Prime d →
    G.Connected → (∀ v, G.degree v = d) → ShapeL G U →
    R.readout () () d ≤ vertexConnectivity G

private theorem intervention_fails : ¬ arena.{u}.Law intervention := by
  intro h
  obtain ⟨G, U, adj, hshape, hconn, hreg, hκ⟩ := exists_degree_four_shapeL.{u}
  letI := adj
  have hbad : 4 ≤ vertexConnectivity G :=
    h (d := 4) (by decide) (by decide) hconn hreg hshape
  omega

def sourceRegistration : Registration arena.{u}
    (type_of% @minFac_add_one_le_vertexConnectivity.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minFac_add_one_le_vertexConnectivity.{u}, intervention, intervention_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨intervention, (fun other h => (h (Subsingleton.elim other role)).elim),
        rfl, intervention_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 4, 9, ?_⟩
    change Nat.minFac 4 + 1 ≠ Nat.minFac 9 + 1
    have h4 := (Nat.minFac_eq_two_iff 4).mpr (by decide)
    have h9 := (Nat.minFac_prime (n := 9) (by decide)).two_le
    have hnine : Nat.minFac 9 ≠ 2 := fun he => (by decide : ¬ 2 ∣ 9)
      ((Nat.minFac_eq_two_iff 9).mp he)
    omega

def connectivityBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@minFac_add_one_le_vertexConnectivity.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.connectivityBoundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d.minFac + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
