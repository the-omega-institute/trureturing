import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.Betweenness.BoundedGeodesics

/-! Native distance as the observation in the bounded walk search. -/
namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.BoundedGeodesics

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

open MostafaBoundedGeodesics

universe u

private abbrev lengthSignature : Signature.{u + 1, u, 0, u, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Type u) SimpleGraph (fun V => V → V → ℕ)

private noncomputable def lengthActual : Realization lengthSignature.{u} :=
  realize lengthSignature (fun _ _ G => G.dist) (fun e => nomatch e)

private def lengthRejected : Realization lengthSignature.{u} :=
  realize lengthSignature (fun _ _ _ _ _ => 1) (fun e => nomatch e)

private noncomputable def lengthArena : Arena.{u + 1, u, 0, u, 0} where
  signature := lengthSignature
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (s t : V),
    firstWalkLength G s t = if G.Reachable s t then some (R.readout () V G s t) else none

private theorem length_rejected_law : ¬ lengthArena.{u}.Law lengthRejected := by
  intro h
  let v : ULift.{u} PUnit.{1} := ⟨PUnit.unit⟩
  have hfalse := h (⊥ : SimpleGraph (ULift.{u} PUnit.{1})) v v
  rw [firstWalkLength_eq, ite_eq_left Reachable.rfl, ite_eq_left Reachable.rfl, dist_self] at hfalse
  exact Nat.zero_ne_one (Option.some.inj hfalse)

noncomputable def lengthFamily : Registration lengthArena.{u}
    (type_of% @firstWalkLength_eq.{u}) where
  actual := lengthActual
  bridge := Iff.rfl
  variation := ⟨firstWalkLength_eq, lengthRejected, length_rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    lengthArena.Law lengthActual lengthRejected length_rejected_law
  dependence := by
    intro _
    let x : ULift.{u} (Fin 2) := ⟨0⟩
    let y : ULift.{u} (Fin 2) := ⟨1⟩
    refine ⟨ULift.{u} (Fin 2), (⊥ : SimpleGraph (ULift.{u} (Fin 2))),
      (⊤ : SimpleGraph (ULift.{u} (Fin 2))), fun h => ?_⟩
    have hxy : x ≠ y := by decide
    have htop : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).dist x y = 1 :=
      dist_eq_one_iff_adj.mpr (by simpa using hxy)
    have he := congrFun (congrFun h x) y
    change (⊥ : SimpleGraph (ULift.{u} (Fin 2))).dist x y = _ at he
    exact Nat.zero_ne_one (dist_bot.symm.trans (he.trans htop))

noncomputable def lengthAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, u, 0, 0}
    (@firstWalkLength_eq.{u}) (Realization lengthSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``firstWalkLength_eq "__information_unit"
  realizationName := ``lengthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lengthArena⟩
  objectArena := .source ⟨lengthArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source lengthArena ⟨lengthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lengthSignature (fun _ _ G => G.dist) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.BoundedGeodesics
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Betweenness.BoundedGeodesics
