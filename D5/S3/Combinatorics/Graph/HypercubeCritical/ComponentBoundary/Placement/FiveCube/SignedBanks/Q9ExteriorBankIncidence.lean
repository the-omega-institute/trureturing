/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ExteriorBankIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three cubic neighbours in an exterior bank must use incoming transverse directions. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

/-! Exterior bank constraints for the coloured incidence model in the standard `Q 5 × Q 4` split. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenBankTransport

open Finset
open scoped Classical
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching switchingVector)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9TransverseEdgeProfile (bank mem_bank)
open private lift_transverse lift_of_project flip_lift_free flip_lift_transverse transportSign_sq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

local notation "flip" => BalancedCriticalSpectrum.flip

/-- At a mask outside the chosen support, every neighbour of an opposite-parity vertex
is transverse and points to a mask in the chosen support. -/
private theorem opposite_directions_subset {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hp : p ∉ chosenSupport C b) (u : Q 5) (hu : parity (lift u p) = !b) :
    directions C (lift u p) ⊆ (incoming (chosenSupport C b) p).map transverse := by
  intro k hk
  have hpar (k : Fin 9) : parity (flip (lift u p) k) = b := by
    rw [parity_flip, hu, Bool.not_not]
  have hmem := (mem_directions C (lift u p) k).mp hk
  revert hmem
  refine Fin.addCases (m := 5) (n := 4)
    (motive := fun k => flip (lift u p) k ∈ C →
      k ∈ (incoming (chosenSupport C b) p).map transverse) ?_ ?_ k
  · intro i hi
    rw [flip_lift_free] at hi
    exact (hp (mem_chosenSupport_iff.mpr ⟨flip u i, hi,
      by simpa only [flip_lift_free] using hpar (i.castAdd 4)⟩)).elim
  · intro i hi
    change flip (lift u p) (transverse i) ∈ C at hi
    rw [flip_lift_transverse] at hi
    exact mem_map.mpr ⟨i, mem_incoming.mpr (mem_chosenSupport_iff.mpr ⟨u, hi,
      by simpa only [flip_lift_transverse] using hpar (transverse i)⟩), rfl⟩

/-- An exterior opposite bank with at most two incoming directions is empty. -/
theorem opposite_bank_eq_empty_of_incoming_card_le_two {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hp : p ∉ chosenSupport C b) (hsmall : (incoming (chosenSupport C b) p).card ≤ 2) :
    bank C transverse (!b) p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxC, hxb, hxp⟩ := mem_bank.mp hx
  let u : Q 5 := x ∘ fun i : Fin 5 => i.castAdd 4
  have hxu : lift u p = x := by
    rw [← hxp]
    exact lift_of_project x
  have hdegree := card_le_card (opposite_directions_subset hp u (hxu ▸ hxb))
  rw [hxu, regular_directions C hr hxC, card_map] at hdegree
  omega

private theorem bankVector_ne_zero_iff_mem_bank {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (b : Bool) (p : Q 4) (u : Q 5) :
    bankVector C σ b p u ≠ 0 ↔ lift u p ∈ bank C transverse b p := by
  rw [mem_bank, lift_transverse, eq_self_iff_true, and_true]
  by_cases hu : lift u p ∈ C
  · rcases hs.1 _ hu with h | h <;> simp [bankVector, switchingVector, hu, h]
  · simp [bankVector, switchingVector, hu]

/-- With two incoming directions, the two chosen banks occupy the same free words. -/
theorem lift_mem_bank_iff_of_incoming_pair {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    {i j : Fin 4} (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∉ chosenSupport C b) (hij : i ≠ j)
    (hpair : incoming (chosenSupport C b) p = {i, j}) (u : Q 5) :
    lift u (flip p i) ∈ bank C transverse b (flip p i) ↔
      lift u (flip p j) ∈ bank C transverse b (flip p j) := by
  obtain ⟨σ, hs⟩ := hb
  have hsign : transportSign p i j ≠ 0 := by
    intro hzero
    simpa [hzero] using transportSign_sq p i j
  rw [← bankVector_ne_zero_iff_mem_bank hs, ← bankVector_ne_zero_iff_mem_bank hs,
    bankVector_transport hr hs hp hij hpair, mul_ne_zero_iff, and_iff_right hsign]

private theorem bank_card_eq_free_words (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    (bank C transverse b p).card = (univ.filter fun u : Q 5 =>
      lift u p ∈ bank C transverse b p).card := by
  classical
  let project (x : Q 9) : Q 5 := x ∘ fun i : Fin 5 => i.castAdd 4
  have hlift (x : Q 9) (hx : x ∈ bank C transverse b p) : lift (project x) p = x := by
    rw [← (mem_bank.mp hx).2.2]
    exact lift_of_project x
  refine card_bij (fun x _ => project x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (hlift x hx).symm ▸ hx⟩
  · intro x hx y hy h
    rw [← hlift x hx, ← hlift y hy, h]
  · intro u hu
    exact ⟨lift u p, (mem_filter.mp hu).2, funext (Fin.append_left u p)⟩

open Classical in
/-- Any two incoming directions at a two-direction exterior mask have equal chosen bank sizes. -/
theorem chosen_bank_card_eq_of_incoming_card_eq_two {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    {i j : Fin 4} (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hp : p ∉ chosenSupport C b)
    (hcard : (incoming (chosenSupport C b) p).card = 2)
    (hi : i ∈ incoming (chosenSupport C b) p) (hj : j ∈ incoming (chosenSupport C b) p) :
    (bank C transverse b (flip p i)).card = (bank C transverse b (flip p j)).card := by
  by_cases hij : i = j
  · subst j
    rfl
  have hpair : incoming (chosenSupport C b) p = {i, j} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hi (singleton_subset_iff.mpr hj)
    · rw [hcard, card_pair hij]
  rw [bank_card_eq_free_words, bank_card_eq_free_words]
  congr 1
  exact filter_congr (fun u _ => lift_mem_bank_iff_of_incoming_pair hr hb hp hij hpair u)

#print axioms opposite_bank_eq_empty_of_incoming_card_le_two
#print axioms lift_mem_bank_iff_of_incoming_pair
#print axioms chosen_bank_card_eq_of_incoming_card_eq_two

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenBankTransport
