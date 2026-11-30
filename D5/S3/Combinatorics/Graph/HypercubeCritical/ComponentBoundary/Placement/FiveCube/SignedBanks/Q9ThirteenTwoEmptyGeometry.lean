import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseOverlap

/-! In the thirteen-pure branch, the parity pairing excludes a single mixed
chosen bank regardless of the two empty chosen banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenTwoEmpty

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport)
open Q9MonochromaticProfiles (Mask cubeMask)

open Classical in
/-- In a separated union of at least 258 vertices of two balanced cubic
components, two empty chosen banks cannot coexist with exactly one mixed
chosen bank. -/
theorem no_two_empty {C D : Finset (Q 9)} (b : Bool)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (_hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (_hlargeC : 66 ≤ C.card) (_hlargeD : 66 ≤ D.card) (_hsize : 258 ≤ C.card + D.card)
    {R B : Finset Mask} (hC : chosenSupport C b = R.map cubeMask.toEmbedding)
    (hD : chosenSupport D b = B.map cubeMask.toEmbedding)
    (hM : (R ∩ B).card = 1) (_hE : (R ∪ B)ᶜ.card = 2) : False := by
  have h := Q9TransverseOverlap.no_single_mixed b hrC hrD hbC hbD
  rw [hC, hD, ← Finset.map_inter, card_map] at h
  exact h hM

#print axioms no_two_empty

end Q9ThirteenTwoEmpty
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
