/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/CertificateImport
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Soundness of importing a finite labeled certificate into a graph trace. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.LabeledTrace
import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.LabeledCertificate
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison

/-! Import labeled finite certificates and take their traces to geometric segments. -/

set_option autoImplicit false

namespace CompleteMobileTransport

open SimpleGraph
open VisibilitySourceBridge (certificateGraph)

open private walk_iff shortest_iff_dist
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityWalkBridge
open private chain_iff_isChain
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison
private abbrev positions (s : CompleteMobileCertificate.Config) : Fin 4 → Fin 10 := s.at

private theorem labelVisible_ofCertificate {es : CompleteMobileCertificate.Edges}
    {s : CompleteMobileCertificate.Config} (h : CompleteMobileCertificate.Visible es s) :
    LabelVisible (certificateGraph es) (positions s) := by
  let G := certificateGraph es
  have hEdge : ∀ u v, FivePointVisibility.edge es u v = true ↔ G.Adj u v :=
    fun _ _ => Iff.rfl
  have ordered :
      ∀ i j : Fin 4, i < j →
        ∃ p : G.Walk (s.at i) (s.at j), p.length = G.dist (s.at i) (s.at j) ∧
          ∀ k : Fin 4, k ≠ i → k ≠ j → s.at k ∉ p.support := by
    intro i j hij
    obtain ⟨n, support, hwalk, hshort, hclear⟩ := h i j hij
    obtain ⟨p, hlen, hsupp⟩ := (walk_iff hEdge).mp hwalk
    refine ⟨p, hlen.trans ((shortest_iff_dist hEdge hwalk).mp hshort), ?_⟩
    intro k hki hkj
    rw [hsupp]
    exact hclear k hki hkj
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ordered i j hij
  · obtain ⟨p, hlen, hclear⟩ := ordered j i hji
    change ∃ q : G.Walk (s.at i) (s.at j), q.length = G.dist (s.at i) (s.at j) ∧
      ∀ k : Fin 4, k ≠ i → k ≠ j → s.at k ∉ q.support
    refine ⟨p.reverse, ?_, ?_⟩
    · rw [Walk.length_reverse, G.dist_comm]
      exact hlen
    · intro k hki hkj hmem
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact hclear k hkj hki hmem

theorem ofCertificate
    {es : CompleteMobileCertificate.Edges} {trace : List CompleteMobileCertificate.Config}
    (c : CompleteMobileCertificate.CompleteTrace es trace) :
    FullyCoveringTrace (certificateGraph es)
      (positions CompleteMobileCertificate.launch) (trace.map positions) := by
  have hs := c.start
  cases trace with
  | nil => simp at hs
  | cons first tail =>
    change some first = some CompleteMobileCertificate.launch at hs
    have heq : first = CompleteMobileCertificate.launch := Option.some.inj hs
    subst first
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · exact List.isChain_cons_map_of_isChain_cons positions
        (fun _ _ hmove => hmove) (chain_iff_isChain.mp c.moves)
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact c.distinct s hs
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact labelVisible_ofCertificate (c.visible s hs)
    · intro i v
      obtain ⟨s, hs, hpos⟩ := c.coverage i v
      exact ⟨positions s, List.mem_map_of_mem hs, hpos⟩

end CompleteMobileTransport
