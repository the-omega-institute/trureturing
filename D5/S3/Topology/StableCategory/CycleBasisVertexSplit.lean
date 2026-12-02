/- GID: D5/S3/Topology/StableCategory/CycleBasisVertexSplit
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CycleBasisVertexSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Connected vertex splittings are trivial when every binary basis cycle lifts. -/

import D5.S3.Fourier.CharacterSelection.SimpleGraphCycleSpace

/-! Edge-preserving vertex splittings detected by a binary cycle basis. -/

open SimpleGraph
open D5.S3.Fourier.CharacterSelection.SimpleGraphCycleSpace

namespace D5.S3.Topology.StableCategory.CycleBasisVertexSplit

set_option autoImplicit false

private theorem cycleSpace_finrank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (connected : G.Connected) :
    Module.finrank (ZMod 2) (simpleCycleSpace G) =
      Nat.card G.edgeSet + 1 - Fintype.card V := by
  classical
  let : MeasurableSpace (ZMod 2) := ⊤
  let : MeasurableSingletonClass (ZMod 2) := ⟨fun _ => trivial⟩
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let : Subsingleton G.ConnectedComponent :=
    connected.preconnected.subsingleton_connectedComponent
  let : Nonempty V := connected.nonempty
  have hc : Fintype.card G.ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_unique
  have h := finite_graph_cycle_space G
  obtain ⟨T, hle, ha, hr⟩ := h.2.1
  obtain ⟨cycles, hc', hp, hd, basis, hb, ht, hbound, hD, hrank, hz, hfin, rest⟩ :=
    h.2.2 T hle ha hr
  rw [hfin, hrank, hc, Nat.card_eq_fintype_card]

/-- A connected vertex splitting with the same edges is trivial if a whole
binary cycle basis still lifts. The edge correspondence is induced by the
graph homomorphism, and the lifts live in the actual cycle space. -/
theorem injective_of_binary_cycle_basis_lifts
    {V W I : Type*} [Finite V] [Finite W] [Finite I]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (p : G →g H)
    (connectedG : G.Connected) (connectedH : H.Connected)
    (onto : Function.Surjective p)
    (edges : Function.Bijective
      (fun e : G.edgeSet => (⟨e.val.map p, p.map_mem_edgeSet e.property⟩ : H.edgeSet)))
    (basis : Module.Basis I (ZMod 2) (simpleCycleSpace H))
    (lifts : I → simpleCycleSpace G)
    (lifts_eq : ∀ i (e : G.edgeSet),
      (lifts i).val e = (basis i).val ⟨e.val.map p, p.map_mem_edgeSet e.property⟩) :
    Function.Injective p := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W := Fintype.ofFinite W
  let : Fintype I := Fintype.ofFinite I
  let eMap : G.edgeSet ≃ H.edgeSet := Equiv.ofBijective _ edges
  let pull : (H.edgeSet → ZMod 2) ≃ₗ[ZMod 2] (G.edgeSet → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eMap
  have independent : LinearIndependent (ZMod 2) (fun i => (basis i).val) :=
    basis.linearIndependent.map' (simpleCycleSpace H).subtype
      (Submodule.ker_subtype _)
  have pulled : LinearIndependent (ZMod 2) (fun i => (lifts i).val) := by
    have heq : (fun i => (lifts i).val) = fun i => pull ((basis i).val) := by
      funext i e
      exact lifts_eq i e
    rw [heq]
    exact independent.map' pull.toLinearMap (LinearMap.ker_eq_bot.mpr pull.injective)
  have independentLifts : LinearIndependent (ZMod 2) lifts :=
    LinearIndependent.of_comp (simpleCycleSpace G).subtype pulled
  have dim : Module.finrank (ZMod 2) (simpleCycleSpace H) ≤
      Module.finrank (ZMod 2) (simpleCycleSpace G) := by
    rw [Module.finrank_eq_card_basis basis]
    exact independentLifts.fintype_card_le_finrank
  have edgeCard := Nat.card_congr eMap
  have hbound := connectedG.card_vert_le_card_edgeSet_add_one
  rw [cycleSpace_finrank H connectedH, cycleSpace_finrank G connectedG, edgeCard] at dim
  rw [Nat.card_eq_fintype_card, edgeCard] at hbound
  have card_le := Fintype.card_le_of_surjective p onto
  have card_eq : Fintype.card V = Fintype.card W := by omega
  exact (Fintype.bijective_iff_surjective_and_card p).mpr ⟨onto, card_eq⟩ |>.1

end D5.S3.Topology.StableCategory.CycleBasisVertexSplit
