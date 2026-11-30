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
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCriticalSpectrum (Q IsBalanced)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions exterior_even)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9TransverseEdgeProfile (bank mem_bank)
open private lift_transverse flip_lift_free flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private opposite_directions_subset from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

open Classical in
/-- An exterior opposite-parity point is selected exactly when three of its
four transverse neighbours are selected at its free word. -/
theorem opposite_mem_iff_card_selected_incoming {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∉ chosenSupport C b)
    (u : Q 5) (hu : parity (lift u p) = !b) :
    lift u p ∈ bank C transverse (!b) p ↔
      (univ.filter fun i : Fin 4 =>
        lift u (flip p i) ∈ bank C transverse b (flip p i)).card = 3 := by
  let v := lift u p
  let D := directions C v
  let S := univ.filter fun i : Fin 4 =>
    lift u (flip p i) ∈ bank C transverse b (flip p i)
  have hs : D ⊆ (incoming (chosenSupport C b) p).map transverse :=
    opposite_directions_subset hp u hu
  have hi (i : Fin 4) : transverse i ∈ D ↔ i ∈ S := by
    change transverse i ∈ directions C (lift u p) ↔ i ∈ S
    rw [mem_directions, mem_filter, mem_bank, lift_transverse, ← flip_lift_transverse]
    have hpar : parity (flip (lift u p) (transverse i)) = b := by
      rw [parity_flip, hu, Bool.not_not]
    simp only [hpar, mem_univ, and_true, true_and]
  have he : D = S.map transverse := by
    apply le_antisymm
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp (hs hj)
      exact mem_map.mpr ⟨i, (hi i).mp hj, rfl⟩
    · intro j hj
      obtain ⟨i, hiS, rfl⟩ := mem_map.mp hj
      exact (hi i).mpr hiS
  have hv : v ∈ bank C transverse (!b) p ↔ v ∈ C := by
    simp [v, mem_bank, hu, lift_transverse]
  change v ∈ bank C transverse (!b) p ↔ S.card = 3
  rw [hv, ← card_map transverse, ← he]
  constructor
  · exact regular_directions C hr
  · intro hcard
    by_contra hn
    have even := exterior_even C hr hb v hn
    rw [show directions C v = D from rfl, hcard] at even
    exact (by decide : ¬ Even (3 : ℕ)) even

open Classical in
/-- If only three directions can supply an exterior bank, its opposite points
are the intersection of all three transported chosen-point sets. -/
theorem opposite_mem_iff_of_three_incoming {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∉ chosenSupport C b)
    (hthree : (incoming (chosenSupport C b) p).card = 3)
    (u : Q 5) (hu : parity (lift u p) = !b) :
    lift u p ∈ bank C transverse (!b) p ↔
      ∀ i ∈ incoming (chosenSupport C b) p,
        lift u (flip p i) ∈ bank C transverse b (flip p i) := by
  rw [opposite_mem_iff_card_selected_incoming hr hb hp u hu]
  let S := univ.filter fun i : Fin 4 =>
    lift u (flip p i) ∈ bank C transverse b (flip p i)
  let I := incoming (chosenSupport C b) p
  change S.card = 3 ↔ ∀ i ∈ I, lift u (flip p i) ∈ bank C transverse b (flip p i)
  have hS : S ⊆ I := by
    intro i hi
    have h := mem_bank.mp (mem_filter.mp hi).2
    exact mem_incoming.mpr (mem_chosenSupport_iff.mpr ⟨u, h.1, h.2.1⟩)
  have hI : I.card = 3 := hthree
  constructor
  · intro h i hi
    have he : S = I := eq_of_subset_of_card_le hS (by rw [h, hI])
    have hiS : i ∈ S := he.symm ▸ hi
    simpa only [S, mem_filter, mem_univ, true_and] using hiS
  · intro h
    have he : S = I := le_antisymm hS fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩
    rw [he, hI]

#print axioms opposite_mem_iff_card_selected_incoming

#print axioms opposite_mem_iff_of_three_incoming

open Classical in
/-- If no exterior bank has three candidate directions, the chosen support contains
the whole component. Each exterior square corner with two candidate directions
then identifies the occupied free words of its two incident banks on both parities. -/
theorem lift_mem_iff_of_two_incoming_without_receivers {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hsmall : ∀ p ∉ chosenSupport C b, (incoming (chosenSupport C b) p).card < 3)
    {p : Q 4} (hp : p ∉ chosenSupport C b) {i j : Fin 4}
    (hij : i ≠ j) (hpair : incoming (chosenSupport C b) p = {i, j}) (u : Q 5) :
    lift u (flip p i) ∈ C ↔ lift u (flip p j) ∈ C := by
  have hnone {q : Q 4} (hq : q ∉ chosenSupport C b) (v : Q 5) : lift v q ∉ C := by
    intro hv
    by_cases hpar : parity (lift v q) = b
    · exact hq (mem_chosenSupport_iff.mpr ⟨v, hv, hpar⟩)
    have hpar' : parity (lift v q) = !b := by
      cases b <;> cases h : parity (lift v q) <;> simp_all
    have hcard := card_le_card (opposite_directions_subset hq v hpar')
    rw [regular_directions C hr hv, card_map] at hcard
    exact (not_le_of_gt (hsmall q hq)) hcard
  let D := directions C (lift u p)
  have hsub : D ⊆ ({i, j} : Finset (Fin 4)).map transverse := by
    intro k hk
    have hm := (mem_directions C (lift u p) k).mp hk
    revert hm
    refine Fin.addCases (m := 5) (n := 4)
      (motive := fun k => flip (lift u p) k ∈ C → k ∈ _)
      (fun a ha => ?_) (fun a ha => ?_) k
    · exact (hnone hp (flip u a) (flip_lift_free u p a ▸ ha)).elim
    · have hm : lift u (flip p a) ∈ C := flip_lift_transverse u p a ▸ ha
      exact mem_map.mpr ⟨a, hpair ▸ mem_incoming.mpr
        (by by_contra hn; exact hnone hn u hm), rfl⟩
  have hcap := card_le_card hsub
  rw [card_map, card_pair hij] at hcap
  have heven : Even D.card := exterior_even C hr hb _ (hnone hp u)
  have hmem (a : Fin 4) : transverse a ∈ D ↔ lift u (flip p a) ∈ C := by
    change transverse a ∈ directions C (lift u p) ↔ _
    rw [mem_directions, flip_lift_transverse]
  have hfull (hD : D.Nonempty) : D = ({i, j} : Finset (Fin 4)).map transverse := by
    have hpos := card_pos.mpr hD
    obtain ⟨k, hk⟩ := heven
    have hc : D.card = 2 := by omega
    exact eq_of_subset_of_card_le hsub (by rw [hc, card_map, card_pair hij])
  constructor
  · intro hi
    have hi' := (hmem i).mpr hi
    apply (hmem j).mp
    rw [hfull ⟨_, hi'⟩]
    exact mem_map.mpr ⟨j, by simp, rfl⟩
  · intro hj
    have hj' := (hmem j).mpr hj
    apply (hmem i).mp
    rw [hfull ⟨_, hj'⟩]
    exact mem_map.mpr ⟨i, by simp, rfl⟩

#print axioms lift_mem_iff_of_two_incoming_without_receivers

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenBankTransport
