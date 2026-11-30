/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenSiblingExclusion
   generality: G
   mirror-B: Blueprint/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenSiblingExclusion.md
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common one-receiver capacity excludes thirteen-pure Cases 37 and 48. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenSiblingTransport
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27

/-! Cases 37 and 48 share the Case 27 red profiles and the same one-receiver capacity bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenSiblingBlue

open Finset
open BalancedCriticalSpectrum (Q)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9FourteenPureCandidate (Candidate)
open Q9TransverseEdgeProfile (bank)
open Q9ThirteenCase27Factors (common_star_of_blue_sync case27_star_profiles redMode)
open Q9ThirteenCase27WordCapacity
  (chosenRed availableBlueWith excludes_encoded_profiles_with mem_chosenRed_iff)
open Q9ThirteenCase43LeafCounts (Pair)
open Q9ThirteenCase27LeafProfiles (diagonalProfile)
open private pairs profile from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafIncidence
open private diagonal from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27WordCapacity
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

private def blueMasks (b : Bool) : List Nat := [0, 1, 3, (third b).val, 7, 8, 9, 11, 13, 14, 15]
private def mixedMasks (b : Bool) : List Nat := [0, 3, (third b).val]

private def checked (b : Bool) (xs : List Pair) : Bool :=
  decide ((chosenRed xs).length + (availableBlueWith (blueMasks b) (mixedMasks b) xs).length ≤ 127)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
-- There are two ordered five-axis orbit checks for the diagonal profile.
private theorem check_siblings : ∀ b, (diagonal.permutations'.all (checked b)) = true := by
  decide +kernel

private theorem diagonal_bound (b : Bool) {xs : List Pair}
    (h : (xs : Multiset Pair) = diagonalProfile) :
    (chosenRed xs).length + (availableBlueWith (blueMasks b) (mixedMasks b) xs).length ≤ 127 :=
  of_decide_eq_true (List.all_eq_true.mp (check_siblings b) _
    (List.mem_permutations'.mpr (Multiset.coe_eq_coe.mp h)))

open Classical in
/-- Neither sibling support pair can contain 258 vertices. -/
theorem excludes_siblings (b : Bool) {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = (originalRed b).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (originalBlue b).map cubeMask.toEmbedding) : False := by
  obtain ⟨C, D, hCD, hC, hD⟩ := sibling_transport b h hR hB
  have h0 : ∀ b, (0 : Mask) ∈ support b := by decide +kernel
  have h3 : ∀ b, (3 : Mask) ∈ mixed b := by decide +kernel
  have hthird : ∀ b, third b ∈ mixed b := by decide +kernel
  have he : ∀ b (p : Mask), p ∈ mixed b → cubeParity (cubeMask p) = false := by decide +kernel
  have hcoef : ∀ b (y : ZMod 3), redMode 0 y (third b) = 0 → y = 0 := by decide +kernel
  have hsync {C D : Finset (Q 9)} (h' : Candidate C D)
      (hd' : chosenSupport D false = (support b).map cubeMask.toEmbedding) :
      ∀ p ∈ mixed b, ∀ u : Q 5,
        lift u (cubeMask p) ∈ bank D transverse false (cubeMask p) ↔
          lift u (cubeMask 0) ∈ bank D transverse false (cubeMask 0) := by
    obtain ⟨τ, hs⟩ := h'.balancedB
    exact blue_sibling_sync b h'.regularB hs hd'
  obtain ⟨C', D', h', hC', hD', _, σ, x, y, hs, hmode, hstar⟩ :=
    common_star_of_blue_sync hCD hC hD (h0 b) (h3 b) (hthird b) (he b) (hcoef b) hsync
  have hx (v : Q 5) (hv : ∀ i, v ≠ Q9FiveCubeStarSupport.leaf i) : x v = 0 := (hstar v hv).1
  have hy (v : Q 5) (hv : ∀ i, v ≠ Q9FiveCubeStarSupport.leaf i) : y v = 0 := (hstar v hv).2
  have hprofiles := case27_star_profiles h'.regularR hs hC' x y hx hy hmode
  refine excludes_encoded_profiles_with h' (List.ofFn (pairs x y)) (blueMasks b) (mixedMasks b)
    (mem_chosenRed_iff hs x y hx hy hmode) ?_ ?_ ?_ (diagonal_bound b) hprofiles
  · intro p hp
    rw [hD'] at hp
    have hmem : p ∈ support b := by simpa using hp
    exact (by decide +kernel : ∀ c (p : Mask), p ∈ support c → (blueMasks c).contains p.val = true)
      b p hmem
  · exact (by decide +kernel : ∀ c (q : Nat), q ∈ mixedMasks c → q < 16) b
  · intro p q hp hq u hu
    have hm : ∀ c (p : Mask), p.val ∈ mixedMasks c → p ∈ mixed c := by decide +kernel
    exact (hsync h' hD' q (hm b q hq) u).mpr ((hsync h' hD' p (hm b p hp) u).mp hu)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenSiblingBlue
