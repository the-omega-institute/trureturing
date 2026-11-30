/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FiveChosenSupportExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A balanced cubic support of order at least 66 occupies at least six chosen banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveChosenSupportShape
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SmallChosenSupport

/-! In the five-free-axis split, every large balanced cubic component occupies
at least six transverse banks in either parity once the small-support bound is used. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveChosenSupportExclusion

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9TransverseEdgeProfile (bank)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private leaf freeAxis freeAxis_cover from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar

private theorem map_closedStar (p : Mask) :
    (Q9FiveChosenSupportShape.closedStar p).map cubeMask.toEmbedding =
      Q9AnyTransverseStar.fullStar (cubeMask p) := by
  classical
  ext q
  simp only [mem_map_equiv, Q9FiveChosenSupportShape.closedStar,
    Q9AnyTransverseStar.fullStar, mem_insert, mem_image, mem_univ, true_and, leaf]
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl (by simpa using congrArg cubeMask h)
    · exact Or.inr ⟨i, (decode_flip p i).symm.trans (by rw [h]; simp)⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl (cubeMask.symm_apply_apply p)
    · exact Or.inr ⟨i, by rw [← decode_flip, cubeMask.symm_apply_apply]⟩

open Classical in
/-- Cubicity and the signed transverse rows exclude exactly five occupied
banks of either parity for a balanced cubic component with at least 66 vertices. -/
theorem chosenSupport_card_ne_five {C : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    (hlarge : 66 ≤ C.card) : (chosenSupport C b).card ≠ 5 := by
  intro hcard
  obtain ⟨p, hp⟩ := Q9FiveChosenSupportShape.exists_closedStar b hr hb hcard
  rw [map_closedStar] at hp
  exact Q9AnyTransverseStar.no_chosenSupport_fullStar (cubeMask p) hr hb hlarge hp

#print axioms chosenSupport_card_ne_five

open Classical in
/-- In either parity, a balanced cubic component of order at least 66 occupies
at least six transverse banks. -/
theorem six_le_chosenSupport_card {C : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    (hlarge : 66 ≤ C.card) : 6 ≤ (chosenSupport C b).card := by
  have hC : C.Nonempty := card_pos.mp (by omega)
  have h5 := Q9SmallChosenSupport.five_le_chosenSupport_of_geometry
    C b freeAxis transverse freeAxis_cover hb hr hC
  have hmap : (Q9SmallChosenSupport.chosenSupport
      (fun p => (bank C transverse b (cubeMask p)).card)).map cubeMask.toEmbedding =
      chosenSupport C b := by
    ext p
    simp [Q9SmallChosenSupport.chosenSupport, Q9ChosenBankTransport.chosenSupport, card_pos]
  have hc := congrArg Finset.card hmap
  rw [card_map] at hc
  have hne := chosenSupport_card_ne_five b hr hb hlarge
  omega

#print axioms six_le_chosenSupport_card

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveChosenSupportExclusion
