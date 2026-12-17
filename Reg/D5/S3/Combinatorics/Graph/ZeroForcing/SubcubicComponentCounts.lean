import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The component contribution as a function of the white rank. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts

open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicLogConcavity
open _root_.D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (Black)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph LeanInformationAudit

universe u v

noncomputable section

private abbrev Params := Σ V : Type u, Fintype V × DecidableEq V × SimpleGraph V

private abbrev signature : Signature where
  Params := Params.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.2.2.ConnectedComponent → ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p k => @componentCount p.1 p.2.1 p.2.2.1 p.2.2.2 k)
    (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p k C => @componentCount p.1 p.2.1 p.2.2.1 p.2.2.2 k C + 1)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R :=
    ∀ {V : Type u} [f : Fintype V] [d : DecidableEq V] {U : Type v} [Fintype U] [DecidableEq U]
      (K : SimpleGraph U) [DecidableRel K.Adj] {H : SimpleGraph V} [DecidableRel H.Adj]
      {C : H.ConnectedComponent}, K ≃g C.toSimpleGraph →
        (∀ u, (H.neighborFinset u).card ≤ 3) → 5 ≤ Fintype.card V →
        ∀ k, 1 ≤ k → R.readout () ⟨V, f, d, H⟩ (k + 1 + 1) C = (localFamily K (k + 1)).card +
          (Fintype.card V - Fintype.card U) * (localResidues K k).card

private def exampleGraph : SimpleGraph (ULift.{u} (Fin 5)) := ⊥

private def exampleComponent : exampleGraph.{u}.ConnectedComponent :=
  exampleGraph.connectedComponentMk ⟨0⟩

private abbrev exampleComponent_unique : Unique exampleComponent.{u} := by
  let c : exampleComponent.{u} := ⟨⟨0⟩, rfl⟩
  refine ⟨⟨c⟩, fun x => Subtype.ext ?_⟩
  have h := SimpleGraph.ConnectedComponent.eq.mp x.property
  simpa [exampleGraph, exampleComponent, c, SimpleGraph.reachable_bot] using h

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  let H := exampleGraph.{u}
  let C := exampleComponent.{u}
  let _ : DecidableRel H.Adj := fun x y => isFalse (fun a => a)
  let _ : Unique C := exampleComponent_unique
  let K : SimpleGraph (ULift.{v} Unit) := ⊥
  let _ : DecidableRel K.Adj := fun x y => isFalse (fun a => a)
  let e : K ≃g C.toSimpleGraph := ⟨Equiv.ofUnique _ _, fun {_ _} => Iff.rfl⟩
  have hD (x : ULift (Fin 5)) : (H.neighborFinset x).card ≤ 3 := by
    have hempty : H.neighborFinset x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (SimpleGraph.mem_neighborFinset H x y).mp hy
    simp [hempty]
  have h5 : 5 ≤ Fintype.card (ULift.{u} (Fin 5)) := by simp
  have ha := component_count_of_iso K e hD h5 1 (by decide)
  have hb := @h (ULift.{u} (Fin 5)) _ _ (ULift.{v} Unit) _ _ K _ H _ C e hD h5 1 (by decide)
  change componentCount H 3 C + 1 = _ at hb
  rw [ha] at hb
  omega

private theorem count_zero {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (C : H.ConnectedComponent) : componentCount H 0 C = 1 := by
  classical
  have h : componentFamily H 0 C = {∅} := by
    ext W
    simp only [componentFamily, mem_filter, mem_whiteSets, Nat.zero_sub, Nat.zero_le, and_true,
      mem_singleton, card_eq_zero]
    exact ⟨And.left, fun he => ⟨he, fun x => Black.init (by simp [he])⟩⟩
  simp [componentCount, h]

private theorem count_large {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (C : H.ConnectedComponent) : componentCount H (Fintype.card V + 1) C = 0 := by
  classical
  rw [componentCount, card_eq_zero, eq_empty_iff_forall_notMem]
  intro W hw
  have hc := (mem_whiteSets.mp (mem_filter.mp hw).1).1
  have hle := card_le_univ W
  omega

def transportFamily : Registration arena.{u, v} (type_of% @component_count_of_iso.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨component_count_of_iso, rejected, rejected_law⟩
  sensitivity :=
    ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
      funext (fun e => nomatch e), rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    let V := ULift.{u} (Fin 5)
    refine ⟨(⟨V, inferInstance, inferInstance, exampleGraph⟩ : Params), (0 : ℕ),
      Fintype.card V + 1, ?_⟩
    intro h
    have he := congrFun h exampleComponent
    change componentCount exampleGraph 0 exampleComponent =
      componentCount exampleGraph (Fintype.card V + 1) exampleComponent at he
    rw [count_zero, count_large] at he
    omega

def transportAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@component_count_of_iso.{u, v}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``component_count_of_iso "__information_unit"
  realizationName := ``transportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨transportFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p k => @componentCount p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts
    definition := none
    coordinates := #[0, 1, 2, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 14
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicComponentCounts
