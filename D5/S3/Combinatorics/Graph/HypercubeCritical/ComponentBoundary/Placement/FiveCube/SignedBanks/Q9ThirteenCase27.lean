/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27
   generality: G
   mirror-B: Blueprint/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27.md
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two axis orbits and a one-bank receiver shadow exclude Case 27. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27ChosenRed
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27CapacityLift

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27

open Finset
open BalancedCriticalSpectrum (Q)
open Q9ChosenBankTransport (chosenSupport)
open Q9FourteenPureCandidate (Candidate)
open Q9MonochromaticProfiles (cubeMask)
open Q9ThirteenCase27Factors (redSupport blueSupport case27_common_star case27_star_profiles)
open Q9ThirteenCase27WordCapacity (excludes_encoded_profiles mem_chosenRed_iff)
open private pairs profile from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafIncidence

open Classical in
/-- The normalized Case 27 layout cannot support the 258-vertex cubic pair. -/
theorem no_case27 {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding)
    (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding) : False := by
  obtain ⟨R', B', h', hR', hB', _, σ, x, y, hs, hmode, hstar⟩ :=
    case27_common_star h hR hB
  have hx (u : Q 5) (hu : ∀ i, u ≠ Q9FiveCubeStarSupport.leaf i) : x u = 0 :=
    (hstar u hu).1
  have hy (u : Q 5) (hu : ∀ i, u ≠ Q9FiveCubeStarSupport.leaf i) : y u = 0 :=
    (hstar u hu).2
  have hprofiles := case27_star_profiles h'.regularR hs hR' x y hx hy hmode
  exact excludes_encoded_profiles h' (List.ofFn (pairs x y))
    (fun w => mem_chosenRed_iff hs x y hx hy hmode w) hB' hprofiles

#print axioms no_case27

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27
