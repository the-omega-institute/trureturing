/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43
   generality: G
   mirror-B: Blueprint/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43.md
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An odd overfull receiver excludes the normalized thirteen-pure Case 43 layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Normalization

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43

open Finset
open BalancedCriticalSpectrum (Q)
open Q9ChosenBankTransport (chosenSupport)
open Q9FourteenPureCandidate (Candidate)
open Q9MonochromaticProfiles (cubeMask)
open Q9ThirteenCase43Factors (redSupport blueSupport no_red_two_mode_star)
open Q9ThirteenCase43Normalization (normalize_to_common_star)

open Classical in
/-- The two-colour thirteen-pure layout with the Case 43 masks is impossible. -/
theorem no_case43 {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding)
    (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding) : False := by
  obtain ⟨o, _, hN, hRN, _, _, σ, x, y, hs, hmode, hstar⟩ :=
    normalize_to_common_star h hR hB
  exact no_red_two_mode_star hN.regularR hs hRN x y
    (fun u hu => (hstar u hu).1) (fun u hu => (hstar u hu).2) hmode

#print axioms no_case43

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase43
