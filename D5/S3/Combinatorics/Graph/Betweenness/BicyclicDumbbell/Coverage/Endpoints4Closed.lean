/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints4Closed
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the complete endpoint enumeration on four vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part00
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part01
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part02
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part03
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part04
namespace MostafaLeaf
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem allEndpoints4 :
    ∀ a ∈ coreEndpoints 4, EndpointClassified families4 a := by
  intro a ha
  obtain ⟨startPair, hp, hs⟩ := mem_endpoint_prefix (k := 4) (m := 3) ha
  rw [prefixes4_eq] at hp
  simp only [pairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact classify4_0 a hs
  · exact classify4_1 a hs
  · exact classify4_2 a hs
  · exact classify4_3 a hs
  · exact classify4_4 a hs
  · exact classify4_5 a hs
  · exact classify4_6 a hs
  · exact classify4_7 a hs
  · exact classify4_8 a hs
  · exact classify4_9 a hs
  · exact classify4_10 a hs
  · exact classify4_11 a hs
  · exact classify4_12 a hs
  · exact classify4_13 a hs
  · exact classify4_14 a hs
  · exact classify4_15 a hs
  · exact classify4_16 a hs
  · exact classify4_17 a hs
  · exact classify4_18 a hs
  · exact classify4_19 a hs
  · exact classify4_20 a hs
  · exact classify4_21 a hs
  · exact classify4_22 a hs
  · exact classify4_23 a hs
  · exact classify4_24 a hs
  · exact classify4_25 a hs
  · exact classify4_26 a hs
  · exact classify4_27 a hs
  · exact classify4_28 a hs
  · exact classify4_29 a hs
  · exact classify4_30 a hs
  · exact classify4_31 a hs
  · exact classify4_32 a hs
  · exact classify4_33 a hs
  · exact classify4_34 a hs
  · exact classify4_35 a hs
end MostafaLeaf
