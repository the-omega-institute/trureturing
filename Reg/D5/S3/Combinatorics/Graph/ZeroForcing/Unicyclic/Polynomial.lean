import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.Polynomial

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open SimpleGraph Polynomial
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic
open D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation (coefficient)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.Polynomial

universe u

abbrev Parameters := Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V, ℕ

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun _ => ℕ[X]) (fun _ => ℕ)

/-- The observation reads the actual degree coefficient from its polynomial operand. -/
def actual : Realization signature.{u} :=
  realize signature (fun _ p polynomial => polynomial.coeff p.2.2.2) (fun e => nomatch e)

private def increased : Realization signature.{u} :=
  realize signature (fun _ p polynomial => (polynomial.coeff p.2.2.2).succ) (fun e => nomatch e)

/-- The law preserves every binder and replaces the left-hand coefficient by the observation. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} {a : V} [i : Fintype V] [d : DecidableEq V]
    (hG : G.Connected) (c : G.Walk a a) (_ : UniqueCycle c) (k : ℕ),
    R.readout () ⟨V, i, d, k⟩ (unicyclicPolynomial c hG) = coefficient G k

private theorem triangle_uniqueCycle : UniqueCycle (cycleGraph.cycle 0) := by
  classical
  let : Fintype (cycleGraph 3).edgeSet := Fintype.ofFinite _
  have hn : (cycleGraph 3).edgeFinset.card ≤ 3 := by
    simpa using (cycleGraph 3).card_edgeFinset_le_card_choose_two
  have everyEdge {v : Fin 3} (p : (cycleGraph 3).Walk v v) (hp : p.IsCycle) :
      p.edgeSet = (cycleGraph 3).edgeSet := by
    have hs : p.edges.toFinset ⊆ (cycleGraph 3).edgeFinset := by
      intro e he
      exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hC : p.edges.toFinset.card = p.length :=
      (List.toFinset_card_of_nodup hp.isTrail.edges_nodup).trans p.length_edges
    have hEq : p.edges.toFinset = (cycleGraph 3).edgeFinset :=
      Finset.eq_of_subset_of_card_le hs (hC.symm ▸ le_trans hn hp.three_le_length)
    ext e
    simpa using (show e ∈ p.edges.toFinset ↔ e ∈ (cycleGraph 3).edgeFinset from hEq ▸ Iff.rfl)
  exact ⟨cycleGraph.isCycle_cycle,
    fun v p hp => (everyEdge p hp).trans
      (everyEdge (cycleGraph.cycle 0) cycleGraph.isCycle_cycle).symm⟩

private theorem rejected_law : ¬ arena.{u}.Law increased := by
  intro h
  let e := Iso.comap (Equiv.ulift : ULift.{u} (Fin 3) ≃ Fin 3) (cycleGraph 3)
  let c := (cycleGraph.cycle 0).map e.symm.toHom
  have hG := e.connected_iff.mpr connected_cycleGraph_add_one
  have hc : UniqueCycle c := by
    refine ⟨triangle_uniqueCycle.1.map e.symm.injective, ?_⟩
    intro v p hp
    apply (Sym2.map.injective e.injective).image_injective
    change Sym2.map e.toHom '' p.edgeSet = Sym2.map e.toHom '' c.edgeSet
    rw [← Walk.edgeSet_map e.toHom p, ← Walk.edgeSet_map e.toHom c]
    rw [triangle_uniqueCycle.2 _ (p.map e.toHom) (hp.map e.injective)]
    change (cycleGraph.cycle 0).edgeSet =
      (((cycleGraph.cycle 0).map e.symm.toHom).map e.toHom).edgeSet
    rw [Walk.edgeSet_map, Walk.edgeSet_map, Set.image_image]
    have he : (e.toHom : ULift.{u} (Fin 3) → Fin 3) ∘
        (e.symm.toHom : Fin 3 → ULift.{u} (Fin 3)) = id :=
      funext e.apply_symm_apply
    have imageMap : (fun x : Sym2 (Fin 3) =>
        Sym2.map e.toHom (Sym2.map e.symm.toHom x)) = id := by
      funext x
      rw [Sym2.map_map, he, Sym2.map_id]
    rw [imageMap, Set.image_id]
  have wrong := h hG c hc 0
  have right := result hG c hc 0
  exact Nat.succ_ne_self _ (wrong.trans right.symm)

def family : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, increased, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual increased rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨⟨ULift.{u} Unit, inferInstance, inferInstance, 0⟩, 0, 1, ?_⟩
    change (0 : ℕ[X]).coeff 0 ≠ (1 : ℕ[X]).coeff 0
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.Polynomial.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p polynomial => polynomial.coeff p.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.Polynomial
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.Polynomial
