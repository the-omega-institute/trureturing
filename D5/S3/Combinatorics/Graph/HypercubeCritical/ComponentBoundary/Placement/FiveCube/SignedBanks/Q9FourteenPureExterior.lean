/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureExterior
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The geometric colour supports satisfy the exterior cubic incidence rows. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows

/-! The geometric colour supports satisfy the exterior cubic incidence rows. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureIncidenceRows

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9OneEmptyColourProfile (ofComponents)
open Q9OneEmptyUnionProfile (profile)
open Q9TransverseEdgeProfile (bank)
open Q9ChosenBankTransport (transverse chosenSupport mem_chosenSupport_iff
  opposite_bank_eq_empty_of_incoming_card_le_two chosen_bank_card_eq_of_incoming_card_eq_two)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

open Classical in
private theorem incoming_map (S : Finset Mask) (p : Mask) :
    (Q9ChosenBankTransport.incoming (S.map cubeMask.toEmbedding) (cubeMask p)).image
      (maskFlip p) = incoming S p := by
  ext q
  simp only [mem_image, Q9ChosenBankTransport.mem_incoming, incoming, mem_filter]
  simp only [← decode_flip, mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hq, i, rfl⟩
    exact ⟨i, hq, rfl⟩

private theorem flip_mask_injective : ∀ p : Mask, Function.Injective (maskFlip p) := by
  decide +kernel

open Classical in
private theorem incoming_card (S : Finset Mask) (p : Mask) :
    (Q9ChosenBankTransport.incoming (S.map cubeMask.toEmbedding) (cubeMask p)).card =
      (incoming S p).card := by
  rw [← incoming_map, card_image_of_injective _ (flip_mask_injective p)]

open Classical in
private theorem component_rows {C : Finset (Q 9)} {b : Bool} {S : Finset Mask}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = S.map cubeMask.toEmbedding) :
    (∀ p ∈ S, 1 ≤ (bank C transverse b (cubeMask p)).card) ∧
    (∀ p ∉ S, (incoming S p).card ≤ 2 → bank C transverse (!b) (cubeMask p) = ∅) ∧
    (∀ p q, (∃ r : Mask, r ∉ S ∧ incoming S r = {p,q} ∧ p ≠ q) →
      (bank C transverse b (cubeMask p)).card = (bank C transverse b (cubeMask q)).card) := by
  have hm (p : Mask) : cubeMask p ∈ chosenSupport C b ↔ p ∈ S := by simp [hS]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have ht : cubeMask p ∈ chosenSupport C b := (hm p).mpr hp
    have hp' : (bank C transverse b (cubeMask p)).Nonempty := by
      simpa only [chosenSupport, mem_filter, mem_univ, true_and] using ht
    exact Nat.succ_le_iff.mpr hp'.card_pos
  · intro p hp hsmall
    exact opposite_bank_eq_empty_of_incoming_card_le_two hr (mt (hm p).mp hp)
      (by simpa only [hS, incoming_card] using hsmall)
  · rintro p q ⟨r, hrout, hpair, hpq⟩
    let I := Q9ChosenBankTransport.incoming (chosenSupport C b) (cubeMask r)
    have himage : I.image (maskFlip r) = {p,q} := by
      dsimp [I]
      rw [hS, incoming_map, hpair]
    have hc : I.card = 2 := by
      dsimp [I]
      rw [hS, incoming_card, hpair, card_pair hpq]
    have hpI : p ∈ I.image (maskFlip r) := by rw [himage]; simp
    have hqI : q ∈ I.image (maskFlip r) := by rw [himage]; simp
    obtain ⟨i, hi, hip⟩ := mem_image.mp hpI
    obtain ⟨j, hj, hjq⟩ := mem_image.mp hqI
    have he := chosen_bank_card_eq_of_incoming_card_eq_two hr hb (mt (hm r).mp hrout) hc hi hj
    simpa only [← decode_flip, hip, hjq] using he

open Classical in
/-- A separated pair in the standard coordinates realizes all exterior rows
whenever the pure and empty masks specify its two chosen supports. -/
theorem exterior_of_geometry {C D : Finset (Q 9)} (b : Bool) (e : Fin 5 ↪ Fin 9)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    {P : Bool → Finset Mask} {E : Finset Mask}
    (hC : chosenSupport C b = (support P E false).map cubeMask.toEmbedding)
    (hD : chosenSupport D b = (support P E true).map cubeMask.toEmbedding) :
    Exterior (ofComponents C D b e transverse) P E := by
  have h0 := component_rows hrC hbC hC
  have h1 := component_rows hrD hbD hD
  constructor
  · intro c
    cases c
    · exact h0.1
    · exact h1.1
  · intro c p hp hsmall
    cases c
    · exact card_eq_zero.mpr (h0.2.1 p hp hsmall)
    · exact card_eq_zero.mpr (h1.2.1 p hp hsmall)
  · intro c
    cases c
    · exact h0.2.2
    · exact h1.2.2

#print axioms exterior_of_geometry

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureIncidenceRows
