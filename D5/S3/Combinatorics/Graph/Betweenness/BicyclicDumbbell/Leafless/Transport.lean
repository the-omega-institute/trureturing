/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/Transport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove score transport under graph isomorphisms. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Circulant

open SimpleGraph Finset MostafaGeometry
open scoped BigOperators Sym2

namespace MostafaWedge

noncomputable section

variable {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable [DecidableRel H.Adj] [DecidableRel G.Adj]

/-- A length-preserving injective vertex map transports the exact fraction when
it reaches every ambient geodesic between the given endpoints. -/
theorem fraction_of_geodesic_surjection (f : H →g G) (hf : Function.Injective f)
    (x s t : U) (hd : H.dist s t = G.dist (f s) (f t))
    (hsurj : ∀ q ∈ geodesics G (f s) (f t), ∃ p : H.Walk s t, p.map f = q) :
    pathFraction H x s t = pathFraction G (f x) (f s) (f t) := by
  have hlen (p : H.Walk s t) : p.map f ∈ geodesics G (f s) (f t) ↔
      p ∈ geodesics H s t := by simp only [mem_geodesics, Walk.length_map, hd]
  have hsup (p : H.Walk s t) : f x ∈ (p.map f).support ↔ x ∈ p.support := by
    rw [Walk.support_map, List.mem_map]
    exact ⟨fun ⟨y, hy, he⟩ => hf he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hinj := Walk.map_injective_of_injective hf s t
  have hden : (geodesics H s t).card = (geodesics G (f s) (f t)).card := by
    refine card_bij (fun p _ => p.map f) (fun p hp => (hlen p).2 hp)
      (fun _ _ _ _ h => hinj h) ?_
    intro q hq
    obtain ⟨p, rfl⟩ := hsurj q hq
    exact ⟨p, (hlen p).1 hq, rfl⟩
  have hnum : throughCount H x s t = throughCount G (f x) (f s) (f t) := by
    unfold throughCount
    refine card_bij (fun p _ => p.map f) ?_ (fun _ _ _ _ h => hinj h) ?_
    · intro p hp
      simpa only [mem_filter, hlen, hsup] using hp
    · intro q hq
      obtain ⟨p, rfl⟩ := hsurj q (mem_filter.mp hq).1
      exact ⟨p, by simpa only [mem_filter, hlen, hsup] using hq, rfl⟩
  simp only [pathFraction, hden, hnum]

/-- Shortest walks with endpoints in a connected subgraph preserve the exact
fraction if every ambient shortest walk between those endpoints lies in it. -/
theorem fraction_subgraph (S : G.Subgraph) [Fintype S.verts] [DecidableEq S.verts]
    [DecidableRel S.coe.Adj] (x s t : S.verts) (hr : S.coe.Reachable s t)
    (hstay : ∀ q ∈ geodesics G s.val t.val, q.toSubgraph ≤ S) :
    pathFraction S.coe x s t = pathFraction G x.val s.val t.val := by
  have lift (q : G.Walk s.val t.val) (hq : q.toSubgraph ≤ S) :
      ∃ p : S.coe.Walk s t, p.map S.hom = q := by
    refine ⟨q.mapToSubgraph.map (Subgraph.inclusion hq), ?_⟩
    exact (Walk.map_map _ _ _).trans q.map_mapToSubgraph_hom
  obtain ⟨q, hq⟩ := hr.map S.hom |>.exists_walk_length_eq_dist
  obtain ⟨p, hp⟩ := lift q (hstay q (mem_geodesics.mpr hq))
  obtain ⟨r, hrlen⟩ := hr.exists_walk_length_eq_dist
  have h₁ := S.coe.dist_le p
  have h₂ := G.dist_le (r.map S.hom)
  rw [← Walk.length_map S.hom p, hp, hq] at h₁
  rw [Walk.length_map, hrlen] at h₂
  exact fraction_of_geodesic_surjection S.hom Subtype.val_injective x s t
    (le_antisymm h₁ h₂) (fun w hw => lift w (hstay w hw))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem iso_dist (e : H ≃g G) (s t : U) : H.dist s t = G.dist (e s) (e t) := by
  by_cases hr : H.Reachable s t
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := (hr.map e.toHom).exists_walk_length_eq_dist
    have h₁ := G.dist_le (p.map e.toHom)
    have h₂ := H.dist_le (q.map e.symm.toHom)
    rw [Walk.length_map, hp] at h₁
    simpa [Walk.length_map, hq] using
      le_antisymm (by simpa [Walk.length_map, hq] using h₂ :
        H.dist s t ≤ G.dist (e s) (e t)) h₁
  · have hg : ¬ G.Reachable (e s) (e t) := fun h => hr (by simpa using h.map e.symm.toHom)
    rw [dist_eq_zero_of_not_reachable hr, dist_eq_zero_of_not_reachable hg]

theorem fraction_iso (e : H ≃g G) (x s t : U) :
    pathFraction H x s t = pathFraction G (e x) (e s) (e t) := by
  apply fraction_of_geodesic_surjection e.toHom e.injective x s t (iso_dist e s t)
  intro q _
  refine ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply s) (e.symm_apply_apply t), ?_⟩
  have hcomp : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by
    ext z
    exact e.apply_symm_apply z
  simp only [Walk.map_copy, Walk.map_map]
  rw [Walk.map_eq_of_eq _ _ hcomp, Walk.map_id]
  exact Walk.copy_copy _ _ _ _ _

end

end MostafaWedge
