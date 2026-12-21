/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints4Closed
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay the endpoint classification on four vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part00
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part01
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part02
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part03
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Four.Endpoint4Part04
namespace MostafaLeaf
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "replayMostafaAllEndpoints4" : term =>
  `(show ∀ a ∈ coreEndpoints 4, EndpointClassified families4 a from by
      intro a ha
      obtain ⟨startPair, hp, hs⟩ := mem_endpoint_prefix (k := 4) (m := 3) ha
      rw [show firstPrefixes 4 = pairs4 from Eq.refl pairs4] at hp
      simp only [pairs4, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq
      · subst startPair
        exact replayMostafaClassify4_0 a hs
      · subst startPair
        exact replayMostafaClassify4_1 a hs
      · subst startPair
        exact replayMostafaClassify4_2 a hs
      · subst startPair
        exact replayMostafaClassify4_3 a hs
      · subst startPair
        exact replayMostafaClassify4_4 a hs
      · subst startPair
        exact replayMostafaClassify4_5 a hs
      · subst startPair
        exact replayMostafaClassify4_6 a hs
      · subst startPair
        exact replayMostafaClassify4_7 a hs
      · subst startPair
        exact replayMostafaClassify4_8 a hs
      · subst startPair
        exact replayMostafaClassify4_9 a hs
      · subst startPair
        exact replayMostafaClassify4_10 a hs
      · subst startPair
        exact replayMostafaClassify4_11 a hs
      · subst startPair
        exact replayMostafaClassify4_12 a hs
      · subst startPair
        exact replayMostafaClassify4_13 a hs
      · subst startPair
        exact replayMostafaClassify4_14 a hs
      · subst startPair
        exact replayMostafaClassify4_15 a hs
      · subst startPair
        exact replayMostafaClassify4_16 a hs
      · subst startPair
        exact replayMostafaClassify4_17 a hs
      · subst startPair
        exact replayMostafaClassify4_18 a hs
      · subst startPair
        exact replayMostafaClassify4_19 a hs
      · subst startPair
        exact replayMostafaClassify4_20 a hs
      · subst startPair
        exact replayMostafaClassify4_21 a hs
      · subst startPair
        exact replayMostafaClassify4_22 a hs
      · subst startPair
        exact replayMostafaClassify4_23 a hs
      · subst startPair
        exact replayMostafaClassify4_24 a hs
      · subst startPair
        exact replayMostafaClassify4_25 a hs
      · subst startPair
        exact replayMostafaClassify4_26 a hs
      · subst startPair
        exact replayMostafaClassify4_27 a hs
      · subst startPair
        exact replayMostafaClassify4_28 a hs
      · subst startPair
        exact replayMostafaClassify4_29 a hs
      · subst startPair
        exact replayMostafaClassify4_30 a hs
      · subst startPair
        exact replayMostafaClassify4_31 a hs
      · subst startPair
        exact replayMostafaClassify4_32 a hs
      · subst startPair
        exact replayMostafaClassify4_33 a hs
      · subst startPair
        exact replayMostafaClassify4_34 a hs
      · subst startPair
        exact replayMostafaClassify4_35 a hs
  )
end MostafaLeaf
