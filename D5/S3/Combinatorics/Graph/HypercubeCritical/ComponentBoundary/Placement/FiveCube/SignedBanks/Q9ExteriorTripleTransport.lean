/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ExteriorTripleTransport
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A three-source exterior bank is the intersection of its transported chosen source banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

/-! Three incoming directions turn cubic regularity and exterior evenness
into an exact free-word intersection formula. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenBankTransport

open Finset
open BalancedCriticalSpectrum (Q IsBalanced flip)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions exterior_even)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9TransverseEdgeProfile (bank mem_bank)
open private lift_transverse flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private opposite_directions_subset from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

open Classical in
/-- When precisely three transverse directions can lead to a chosen bank,
an opposite-parity point is selected exactly when all three incident
chosen words are selected at the same free coordinate. -/
theorem opposite_mem_iff_of_three_incoming {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∉ chosenSupport C b)
    (hthree : (incoming (chosenSupport C b) p).card = 3)
    (u : Q 5) (hu : parity (lift u p) = !b) :
    lift u p ∈ bank C transverse (!b) p ↔
      ∀ i ∈ incoming (chosenSupport C b) p,
        lift u (flip p i) ∈ bank C transverse b (flip p i) := by
  let I := incoming (chosenSupport C b) p
  let v := lift u p
  let D := directions C v
  have hs : D ⊆ I.map transverse := opposite_directions_subset hp u hu
  have hi (i : Fin 4) : transverse i ∈ D ↔
      lift u (flip p i) ∈ bank C transverse b (flip p i) := by
    change transverse i ∈ directions C (lift u p) ↔ _
    rw [mem_directions, mem_bank, lift_transverse, eq_self_iff_true, and_true,
      ← flip_lift_transverse]
    have hpar : parity (flip (lift u p) (transverse i)) = b := by
      rw [parity_flip, hu, Bool.not_not]
    simp only [hpar, and_true]
  have hv : v ∈ bank C transverse (!b) p ↔ v ∈ C := by
    simp [v, mem_bank, hu, lift_transverse]
  rw [show lift u p = v from rfl, hv]
  constructor
  · intro h i hI
    have hcard : D.card = 3 := regular_directions C hr h
    have he : D = I.map transverse := eq_of_subset_of_card_le hs (by rw [hcard, card_map, hthree])
    exact (hi i).mp (he.symm ▸ mem_map.mpr ⟨i, hI, rfl⟩)
  · intro h
    have he : D = I.map transverse := by
      apply le_antisymm hs
      intro j hj
      obtain ⟨i, hI, rfl⟩ := mem_map.mp hj
      exact (hi i).mpr (h i hI)
    by_contra hn
    have even := exterior_even C hr hb v hn
    rw [show directions C v = D from rfl, he, card_map, hthree] at even
    exact (by decide : ¬ Even (3 : ℕ)) even

#print axioms opposite_mem_iff_of_three_incoming

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenBankTransport
