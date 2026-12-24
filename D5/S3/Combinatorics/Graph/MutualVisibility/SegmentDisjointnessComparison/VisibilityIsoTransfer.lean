/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison/VisibilityIsoTransfer
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Transport of visibility, slides, mobile states, and strict cardinality bounds across graph isomorphisms. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.Model
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Chain

set_option autoImplicit false

namespace VisibilityIsoTransfer

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A shortest walk meets the occupied set only at its endpoints. -/
def Sees (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.length = G.dist u v ∧
    ∀ z ∈ p.support, z ∈ S → z = u ∨ z = v

abbrev Visible (G : SimpleGraph V) (S : Finset V) : Prop :=
  D5.S3.Combinatorics.Graph.MutualVisibility.Visible G S

def Outer (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, u ≠ v → (u ∈ S ∨ v ∈ S) → Sees G S u v

def Dual (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, u ≠ v → (u ∈ S ↔ v ∈ S) → Sees G S u v

def Slide [DecidableEq V] (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S ∧ T = insert v (S.erase u)

def Mobile [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ tail : List (Finset V),
    (S :: tail).IsChain (Slide G) ∧
    (∀ T ∈ S :: tail, Visible G T) ∧
    ∀ v, ∃ T ∈ S :: tail, v ∈ T

abbrev mapSet (e : G ≃g H) := e.toEquiv.finsetCongr

@[simp] private theorem mem_mapSet (e : G ≃g H) (S : Finset V) (v : V) :
    e v ∈ mapSet e S ↔ v ∈ S :=
  Finset.mem_map' e.toEquiv.toEmbedding

@[simp] private theorem card_mapSet (e : G ≃g H) (S : Finset V) :
    (mapSet e S).card = S.card :=
  Finset.card_map _

@[simp] private theorem mapSet_symm_mapSet (e : G ≃g H) (S : Finset V) :
    mapSet e.symm (mapSet e S) = S :=
  (mapSet e).symm_apply_apply S

private theorem vertex_symm_apply (e : G ≃g H) (u : V) : e.symm (e u) = u :=
  e.left_inv u

private theorem dist_eq (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  by_cases h : G.Reachable u v
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := (Iso.reachable_iff.mpr h :
      H.Reachable (e u) (e v)).exists_walk_length_eq_dist
    apply le_antisymm
    · have hd := H.dist_le (p.map e.toHom)
      change H.dist (e u) (e v) ≤ (p.map e.toHom).length at hd
      rwa [Walk.length_map, hp] at hd
    · have hd := G.dist_le (q.map e.symm.toHom)
      change G.dist (e.symm (e u)) (e.symm (e v)) ≤ (q.map e.symm.toHom).length at hd
      simpa only [vertex_symm_apply, Walk.length_map, hq] using hd
  · rw [G.dist_eq_zero_of_not_reachable h,
      H.dist_eq_zero_of_not_reachable (fun hr => h (Iso.reachable_iff.mp hr))]

private theorem sees_map (e : G ≃g H) {S : Finset V} {u v : V}
    (h : Sees G S u v) : Sees H (mapSet e S) (e u) (e v) := by
  obtain ⟨p, hp, hclear⟩ := h
  refine ⟨p.map e.toHom, by rw [Walk.length_map, dist_eq, hp], ?_⟩
  intro z hz hm
  rw [Walk.support_map] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  rcases hclear w hw ((mem_mapSet e S w).mp hm) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sees_iff (e : G ≃g H) (S : Finset V) (u v : V) :
    Sees H (mapSet e S) (e u) (e v) ↔ Sees G S u v := by
  refine ⟨fun h => ?_, sees_map e⟩
  simpa only [mapSet_symm_mapSet, vertex_symm_apply] using
    sees_map e.symm h

private theorem visible_iff (e : G ≃g H) (S : Finset V) :
    Visible H (mapSet e S) ↔ Visible G S := by
  constructor
  · intro h u hu v hv huv
    exact (sees_iff e S u v).mp
      (h (e u) ((mem_mapSet e S u).mpr hu) (e v) ((mem_mapSet e S v).mpr hv)
        (e.injective.ne huv))
  · intro h u hu v hv huv
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    exact (sees_iff e S x y).mpr
      (h x ((mem_mapSet e S x).mp hu) y ((mem_mapSet e S y).mp hv)
        (fun hxy => huv (congrArg e hxy)))

private theorem forall_pair_iff (e : G ≃g H) {P : W → W → Prop} {Q : V → V → Prop}
    (h : ∀ u v, P (e u) (e v) ↔ Q u v) :
    (∀ u v, P u v) ↔ ∀ u v, Q u v := by
  constructor
  · intro hP u v
    exact (h u v).mp (hP (e u) (e v))
  · intro hQ u v
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    exact (h x y).mpr (hQ x y)

private theorem outer_iff (e : G ≃g H) (S : Finset V) :
    Outer H (mapSet e S) ↔ Outer G S := by
  unfold Outer
  apply forall_pair_iff e
  intro u v
  simp only [e.injective.ne_iff, mem_mapSet, sees_iff]

private theorem dual_iff (e : G ≃g H) (S : Finset V) :
    Dual H (mapSet e S) ↔ Dual G S := by
  unfold Dual
  apply forall_pair_iff e
  intro u v
  simp only [e.injective.ne_iff, mem_mapSet, sees_iff]

private theorem slide_map [DecidableEq V] [DecidableEq W] (e : G ≃g H)
    {S T : Finset V} (h : Slide G S T) : Slide H (mapSet e S) (mapSet e T) := by
  obtain ⟨u, v, hadj, hu, hv, rfl⟩ := h
  refine ⟨e u, e v, e.map_adj_iff.mpr hadj, (mem_mapSet e S u).mpr hu,
    fun hm => hv ((mem_mapSet e S v).mp hm), ?_⟩
  simp [Equiv.finsetCongr_apply, Finset.map_insert]

private theorem cover_iff [DecidableEq V] [Fintype V] (states : List (Finset V)) :
    states.toFinset.biUnion id = Finset.univ ↔ ∀ v, ∃ S ∈ states, v ∈ S := by
  simp [Finset.ext_iff]

private theorem mobile_map [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) {S : Finset V} (h : Mobile G S) : Mobile H (mapSet e S) := by
  obtain ⟨tail, hchain, hvis, hcover⟩ := h
  refine ⟨tail.map (mapSet e), ?_, ?_, ?_⟩
  · exact List.isChain_cons_map_of_isChain_cons (mapSet e)
      (fun _ _ => slide_map e) hchain
  · intro T hT
    change T ∈ (S :: tail).map (mapSet e) at hT
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
    exact (visible_iff e U).mpr (hvis U hU)
  · intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨T, hT, hv⟩ := hcover v
    exact ⟨mapSet e T, List.mem_map_of_mem hT, (mem_mapSet e T v).mpr hv⟩

private theorem mobile_iff [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) (S : Finset V) :
    Mobile H (mapSet e S) ↔ Mobile G S := by
  refine ⟨fun h => ?_, mobile_map e⟩
  simpa only [mapSet_symm_mapSet] using mobile_map e.symm h

/-- A strict cardinality bound over all qualifying sets transports in both directions. -/
private theorem forall_card_lt_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {P : Finset V → Prop} {Q : Finset W → Prop}
    (h : ∀ T, Q (mapSet e T) ↔ P T) (S : Finset V) :
    (∀ T, Q T → T.card < (mapSet e S).card) ↔
      (∀ T, P T → T.card < S.card) := by
  constructor
  · intro hbound T hT
    simpa only [card_mapSet] using hbound (mapSet e T) ((h T).mpr hT)
  · intro hbound T hT
    obtain ⟨U, rfl⟩ := (mapSet e).surjective T
    simpa only [card_mapSet] using hbound U ((h U).mp hT)

end VisibilityIsoTransfer
