/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/ThetaTransport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transport first-edge traffic through theta graph symmetries. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.ThetaTraffic
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Scores

open SimpleGraph Finset MostafaGeometry
open scoped BigOperators Sym2

open private firstEdgeTraffic firstEdgeFraction firstEdgeTraffic_eq_sum_univ
  chainForwardTraffic chainForwardTraffic_monotoneOn_of_bypass
  from D5.S3.Combinatorics.Graph.Betweenness.MostafaEdgeTraffic

namespace MostafaTheta

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private theorem firstEdgeFraction_iso (e : G ≃g G) (x y t : V) :
    firstEdgeFraction G x y t = firstEdgeFraction G (e x) (e y) (e t) := by
  classical
  let F (p : G.Walk x t) := p.map e.toHom
  have hsurj : Function.Surjective F := by
    intro q
    refine ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply t), ?_⟩
    have hcomp : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by
      ext z
      exact e.apply_symm_apply z
    simp only [F, Walk.map_copy, Walk.map_map]
    rw [Walk.map_eq_of_eq _ _ hcomp, Walk.map_id]
    exact Walk.copy_copy _ _ _ _ _
  have hlen (p : G.Walk x t) :
      F p ∈ geodesics G (e x) (e t) ↔ p ∈ geodesics G x t := by
    simp only [F, mem_geodesics, Walk.length_map, MostafaWedge.iso_dist e x t]
  have hstep (p : G.Walk x t) :
      (¬(F p).Nil ∧ (F p).snd = e y) ↔ (¬p.Nil ∧ p.snd = y) := by
    have hs : (F p).snd = e p.snd := Walk.getVert_map _ _ _
    rw [hs, e.injective.eq_iff]
    simp only [Walk.not_nil_iff_lt_length, F, Walk.length_map]
  have hinj : Function.Injective F := Walk.map_injective_of_injective e.injective x t
  have cards {P : G.Walk x t → Prop} {Q : G.Walk (e x) (e t) → Prop}
      [DecidablePred P] [DecidablePred Q] (h : ∀ p, Q (F p) ↔ P p) :
      ((geodesics G x t).filter P).card = ((geodesics G (e x) (e t)).filter Q).card := by
    refine card_bij (fun p _ => F p) ?_ (fun _ _ _ _ he => hinj he) ?_
    · intro p hp
      simpa only [mem_filter, hlen, h] using hp
    · intro q hq
      obtain ⟨p, rfl⟩ := hsurj q
      exact ⟨p, by simpa only [mem_filter, hlen, h] using hq, rfl⟩
  have hd : (geodesics G x t).card = (geodesics G (e x) (e t)).card := by
    simpa using cards (P := fun _ => True) (Q := fun _ => True) (fun _ => Iff.rfl)
  unfold firstEdgeFraction
  dsimp only
  rw [cards (P := fun p => ¬p.Nil ∧ p.snd = y)
    (Q := fun p => ¬p.Nil ∧ p.snd = e y) hstep, hd]

theorem traffic_iso (e : G ≃g G) (x y : V) :
    traffic G x y = traffic G (e x) (e y) := by
  classical
  change firstEdgeTraffic G x y = firstEdgeTraffic G (e x) (e y)
  rw [firstEdgeTraffic_eq_sum_univ, firstEdgeTraffic_eq_sum_univ]
  refine sum_bij (fun t _ => e t) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => e.injective h) ?_ (fun t _ => firstEdgeFraction_iso e x y t)
  intro t _
  obtain ⟨s, rfl⟩ := e.surjective t
  exact ⟨s, mem_univ _, rfl⟩

/-- Reflecting the two ends of a bypassed chain orders its opposing first-edge traffic. -/
theorem traffic_le_reverse_of_reflection (hG : G.Connected) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hdeg : ∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2)
    (q : G.Walk u v) (havoid : ∀ j, 0 < j → j < p.length → p.getVert j ∉ q.support)
    (e : G ≃g G) (hu : e u = v) (hs : e p.snd = p.penultimate) :
    traffic G u p.snd ≤ traffic G p.snd u := by
  have hmono := chainForwardTraffic_monotoneOn_of_bypass G hG hp hlen hdeg q havoid
  have h := hmono (show (0 : ℕ) ≤ p.length from Nat.zero_le _)
    (show p.length - 1 ≤ p.length from Nat.sub_le _ _) (Nat.zero_le (p.length - 1))
  have h0 : chainForwardTraffic G p 0 = traffic G u p.snd := by
    simp [chainForwardTraffic, show 0 < p.length by omega]
  have hlast : chainForwardTraffic G p (p.length - 1) = traffic G p.penultimate v := by
    simp [chainForwardTraffic, show p.length - 1 < p.length by omega,
      show p.length - 1 + 1 = p.length by omega]
  rw [h0, hlast] at h
  simpa only [traffic_iso e p.snd u, hs, hu] using h


/-- Along the first half of a reflected bypassed chain, the next degree-two
vertex has at most the preceding vertex's native betweenness. -/
theorem betweenness_next_le_of_reflection (hG : G.Connected) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hdeg : ∀ j, 0 < j → j < p.length → G.degree (p.getVert j) = 2)
    (q : G.Walk u v) (havoid : ∀ j, 0 < j → j < p.length → p.getVert j ∉ q.support)
    (e : G ≃g G) (he : ∀ j, j ≤ p.length →
      e (p.getVert j) = p.getVert (p.length - j))
    {i : ℕ} (hi : i + 1 < p.length) (hhalf : 2 * i + 1 ≤ p.length) :
    MostafaSpearmanGraph.betweenness G (p.getVert (i + 1)) ≤
      MostafaSpearmanGraph.betweenness G (p.getVert i) := by
  have hmono := chainForwardTraffic_monotoneOn_of_bypass G hG hp hlen hdeg q havoid
  have hle := hmono (show i ≤ p.length by omega)
    (show p.length - (i + 1) ≤ p.length by omega)
    (show i ≤ p.length - (i + 1) by omega)
  have hrev := traffic_iso e (p.getVert (i + 1)) (p.getVert i)
  rw [he (i + 1) hi.le, he i (by omega)] at hrev
  have hj : p.length - (i + 1) + 1 = p.length - i := by omega
  unfold chainForwardTraffic at hle
  rw [ite_eq_left (show i < p.length by omega),
    ite_eq_left (show p.length - (i + 1) < p.length by omega), hj] at hle
  apply betweenness_le_of_traffic_le_of_degree_two G
    (p.adj_getVert_succ (show i < p.length by omega)) (hdeg _ (by omega) hi)
  rw [hrev]
  exact hle

end MostafaTheta
