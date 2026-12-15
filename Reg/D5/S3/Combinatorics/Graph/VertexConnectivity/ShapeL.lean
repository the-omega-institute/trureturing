import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL
import Reg.Support.DependentFamily

/-! The dependence of the composite-degree bound on the least prime divisor. -/

namespace Reg.D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

open _root_.D5.S3.Combinatorics.Graph.VertexConnectivity
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility (Separates vertexConnectivity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph LeanInformationAudit

set_option autoImplicit false
universe u

private abbrev WitnessVertex := (ULift.{u} (Fin 2) × Fin 2) ⊕ Fin 3

private def degreeFourAdj : WitnessVertex → WitnessVertex → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr _, .inr _ => False

private def degreeFourGraph : SimpleGraph WitnessVertex where
  Adj := degreeFourAdj
  symm.symm := by
    intro u v h
    cases u <;> cases v
    · exact ⟨h.1.symm, h.2.symm⟩
    · trivial
    · trivial
    · exact h
  loopless.irrefl := by
    intro v
    cases v <;> simp [degreeFourAdj]

instance : DecidableRel degreeFourGraph.Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))
  | .inl _, .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl _ => inferInstanceAs (Decidable True)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private def degreeFourU : Finset WitnessVertex := univ.filter (fun v => v.isLeft = true)

@[simp] private theorem inl_mem_U (u : ULift.{u} (Fin 2) × Fin 2) :
    Sum.inl u ∈ degreeFourU := by simp [degreeFourU]

@[simp] private theorem inr_not_mem_U (w : Fin 3) :
    Sum.inr w ∉ degreeFourU := by simp [degreeFourU]

private def degreeFourIso (p : Equiv.Perm (ULift.{u} (Fin 2))) (q : Equiv.Perm (Fin 2))
    (r : Equiv.Perm (Fin 3)) :
    degreeFourGraph.{u} ≃g degreeFourGraph.{u} where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr p q) r
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;>
      simp [degreeFourGraph, degreeFourAdj]

private theorem two_common_neighbors_detect_U :
    ∀ v : WitnessVertex, v ∈ degreeFourU ↔
      ∃ u : WitnessVertex, degreeFourGraph.Adj v u ∧
        ∃ x y : WitnessVertex, x ≠ y ∧ degreeFourGraph.Adj v x ∧
          degreeFourGraph.Adj u x ∧ degreeFourGraph.Adj v y ∧ degreeFourGraph.Adj u y := by
  decide

private theorem degreeFour_preserves (f : degreeFourGraph.{u} ≃g degreeFourGraph.{u})
    (v : WitnessVertex) : f v ∈ degreeFourU ↔ v ∈ degreeFourU := by
  have h (g : degreeFourGraph.{u} ≃g degreeFourGraph.{u}) (a : WitnessVertex)
      (ha : a ∈ degreeFourU) : g a ∈ degreeFourU := by
    obtain ⟨u, hau, x, y, hxy, hax, hux, hay, huy⟩ := (two_common_neighbors_detect_U a).mp ha
    exact (two_common_neighbors_detect_U (g a)).mpr
      ⟨g u, g.map_adj_iff.mpr hau, g x, g y, fun he => hxy (g.injective he),
        g.map_adj_iff.mpr hax, g.map_adj_iff.mpr hux,
        g.map_adj_iff.mpr hay, g.map_adj_iff.mpr huy⟩
  exact ⟨fun hv => by simpa using h f.symm (f v) hv, h f v⟩

private theorem finTwo_other : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide

private theorem degreeFour_shape : ShapeL degreeFourGraph degreeFourU where
  preserves := degreeFour_preserves
  vertex_trans := by
    intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        exact ⟨degreeFourIso (Equiv.swap u.1 v.1) (Equiv.swap u.2 v.2) (Equiv.refl _),
          by change Sum.inl (_, _) = Sum.inl v; simp⟩
      | inr v => simp at h
    | inr u =>
      cases v with
      | inl v => simp at h
      | inr v =>
        exact ⟨degreeFourIso (Equiv.refl _) (Equiv.refl _) (Equiv.swap u v),
          by change Sum.inr _ = Sum.inr v; simp⟩
  no_adj_outside := by
    intro u v hu hv
    cases u with
    | inl u => exact (hu (inl_mem_U u)).elim
    | inr u =>
      cases v with
      | inl v => exact (hv (inl_mem_U v)).elim
      | inr v => exact id
  internal_nonempty := ⟨.inl (⟨0⟩, 0), inl_mem_U _, .inl (⟨0⟩, 1), inl_mem_U _, by decide⟩
  cross_nonempty := ⟨.inl (⟨0⟩, 0), inl_mem_U _, .inr 0, inr_not_mem_U _, trivial⟩
  internal_trans := by
    intro u v x y hu hv hx hy huv hxy
    cases u with
    | inr u => exact (inr_not_mem_U u hu).elim
    | inl u =>
      cases v with
      | inr v => exact (inr_not_mem_U v hv).elim
      | inl v =>
        cases x with
        | inr x => exact (inr_not_mem_U x hx).elim
        | inl x =>
          cases y with
          | inr y => exact (inr_not_mem_U y hy).elim
          | inl y =>
            change u.1 = v.1 ∧ u.2 ≠ v.2 at huv
            change x.1 = y.1 ∧ x.2 ≠ y.2 at hxy
            let p := Equiv.swap u.1 x.1
            let q := Equiv.swap u.2 x.2
            refine ⟨degreeFourIso p q (Equiv.refl _), Or.inl ⟨?_, ?_⟩⟩
            · change Sum.inl (p u.1, q u.2) = Sum.inl x
              simp [p, q]
            · change Sum.inl (p v.1, q v.2) = Sum.inl y
              have hq : q u.2 = x.2 := Equiv.swap_apply_left _ _
              have hne : x.2 ≠ q v.2 := hq ▸ fun h => huv.2 (q.injective h)
              have heq := finTwo_other x.2 (q v.2) y.2 hne hxy.2
              rw [← huv.1, heq]
              exact congrArg Sum.inl (Prod.ext ((Equiv.swap_apply_left _ _).trans hxy.1) rfl)
  cross_trans := by
    intro u w x z hu hw hx hz _ _
    cases u with
    | inr u => exact (inr_not_mem_U u hu).elim
    | inl u =>
      cases w with
      | inl w => exact (hw (inl_mem_U w)).elim
      | inr w =>
        cases x with
        | inr x => exact (inr_not_mem_U x hx).elim
        | inl x =>
          cases z with
          | inl z => exact (hz (inl_mem_U z)).elim
          | inr z =>
            refine ⟨degreeFourIso (Equiv.swap u.1 x.1) (Equiv.swap u.2 x.2)
              (Equiv.swap w z), ?_, ?_⟩
            · change Sum.inl (_, _) = Sum.inl x
              simp
            · change Sum.inr _ = Sum.inr z
              simp

private theorem degreeFour_connected : degreeFourGraph.Connected := by
  refine (connected_iff_exists_forall_reachable (G := degreeFourGraph)).mpr ⟨.inr 0, ?_⟩
  intro v
  cases v with
  | inl u => exact (show degreeFourGraph.Adj (.inr 0) (.inl u) from trivial).reachable
  | inr w =>
    exact (show degreeFourGraph.Adj (.inr 0) (.inl (⟨0⟩, 0)) from trivial).reachable.trans
      (show degreeFourGraph.Adj (.inl (⟨0⟩, 0)) (.inr w) from trivial).reachable

private theorem degreeFour_regular : ∀ v, degreeFourGraph.degree v = 4 := by decide

/-- The matching joined to three independent vertices supplies a sharp intervention. -/
private theorem degree_four_sharp :
    ShapeL degreeFourGraph.{u} degreeFourU ∧ degreeFourGraph.{u}.Connected ∧
      (∀ v, degreeFourGraph.{u}.degree v = 4) ∧ vertexConnectivity degreeFourGraph.{u} = 3 := by
  refine ⟨degreeFour_shape, degreeFour_connected, degreeFour_regular, le_antisymm ?_ ?_⟩
  · let A : Finset (WitnessVertex.{u}) := {.inl (⟨0⟩, 0), .inl (⟨0⟩, 1)}
    let W : Finset (WitnessVertex.{u}) := univ \ degreeFourU
    have hA : A.Nonempty := ⟨.inl (⟨0⟩, 0), by decide⟩
    have hfar : (opposite degreeFourGraph A).Nonempty := ⟨.inl (⟨1⟩, 0), by decide⟩
    have hb : boundary degreeFourGraph A = W := by decide
    have hcard : W.card = 3 := by decide
    exact Nat.sInf_le ⟨W, hcard, hb ▸ boundary_separates hA hfar⟩
  · exact minFac_add_one_le_vertexConnectivity (d := 4)
      (by decide) (by decide) degreeFour_connected degreeFour_regular degreeFour_shape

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
  obtain ⟨hshape, hconn, hreg, hκ⟩ := degree_four_sharp.{u}
  have hbad : 4 ≤ vertexConnectivity degreeFourGraph.{u} :=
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
