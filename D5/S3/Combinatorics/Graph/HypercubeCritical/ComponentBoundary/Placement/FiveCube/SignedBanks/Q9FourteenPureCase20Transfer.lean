/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase20Transfer
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two transverse row cancellations identify three chosen sources of an exterior bank. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeProportionalBanks
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorTripleTransport
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! Two short signed row combinations identify the selected free words
in three banks of the same transverse parity. The common intersection
gives the exact opposite population of a fourth bank. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20Transfer

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (transverse lift chosenSupport incoming mem_incoming
  opposite_mem_iff_of_three_incoming)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9IsotropicHuang (flipSign parity)
open Q9ModThreeTransverseCompression (chosen_bank_mem_iff_of_proportional)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private bank_card_eq_free_words from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
open private flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

def chosenMasks : Finset Mask := {0, 2, 3, 6, 8, 9, 11, 12, 15}

private theorem sum_four {A : Type} [AddCommMonoid A] (f : Fin 4 → A) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;>
    congr 1 <;> rfl

private theorem proportional (x : Q 4 → ZMod 3)
    (hz : ∀ p : Mask, p ∉ chosenMasks → x (cubeMask p) = 0)
    (he : ∀ p : Q 4, (∑ i, (flipSign i p : ZMod 3) * x (flip p i)) = x p) :
    x (cubeMask 3) = x (cubeMask 0) ∧ x (cubeMask 9) = x (cubeMask 0) := by
  have h₂ := he (cubeMask 2)
  have h₆ := he (cubeMask 6)
  have h₈ := he (cubeMask 8)
  have h₁₂ := he (cubeMask 12)
  rw [sum_four] at h₂ h₆ h₈ h₁₂
  have he₂ : x (cubeMask 3) - x (cubeMask 0) - x (cubeMask 6) = x (cubeMask 2) := by
    simp only [← decode_flip, show maskFlip 2 0 = 3 from rfl, show maskFlip 2 1 = 0 from rfl,
      show maskFlip 2 2 = 6 from rfl, show maskFlip 2 3 = 10 from rfl, hz 10 (by decide),
      show (flipSign 0 (cubeMask 2) : ZMod 3) = 1 by decide,
      show (flipSign 1 (cubeMask 2) : ZMod 3) = -1 by decide,
      show (flipSign 2 (cubeMask 2) : ZMod 3) = -1 by decide,
      mul_zero, add_zero, one_mul, neg_one_mul, sub_eq_add_neg] at h₂ ⊢
    exact h₂
  have he₆ : -x (cubeMask 2) = x (cubeMask 6) := by
    simp only [← decode_flip, show maskFlip 6 0 = 7 from rfl, show maskFlip 6 1 = 4 from rfl,
      show maskFlip 6 2 = 2 from rfl, show maskFlip 6 3 = 14 from rfl, hz 7 (by decide),
      hz 4 (by decide), hz 14 (by decide), show (flipSign 2 (cubeMask 6) : ZMod 3) = -1 by decide,
      mul_zero, zero_add, add_zero, neg_one_mul] at h₆
    exact h₆
  have he₈ : x (cubeMask 9) + x (cubeMask 12) - x (cubeMask 0) = x (cubeMask 8) := by
    simp only [← decode_flip, show maskFlip 8 0 = 9 from rfl, show maskFlip 8 1 = 10 from rfl,
      show maskFlip 8 2 = 12 from rfl, show maskFlip 8 3 = 0 from rfl, hz 10 (by decide),
      show (flipSign 0 (cubeMask 8) : ZMod 3) = 1 by decide,
      show (flipSign 2 (cubeMask 8) : ZMod 3) = 1 by decide,
      show (flipSign 3 (cubeMask 8) : ZMod 3) = -1 by decide,
      mul_zero, add_zero, one_mul, neg_one_mul, sub_eq_add_neg] at h₈ ⊢
    exact h₈
  have he₁₂ : x (cubeMask 8) = x (cubeMask 12) := by
    simp only [← decode_flip, show maskFlip 12 0 = 13 from rfl, show maskFlip 12 1 = 14 from rfl,
      show maskFlip 12 2 = 8 from rfl, show maskFlip 12 3 = 4 from rfl, hz 13 (by decide),
      hz 14 (by decide), hz 4 (by decide), show (flipSign 2 (cubeMask 12) : ZMod 3) = 1 by decide,
      mul_zero, zero_add, add_zero, one_mul] at h₁₂
    exact h₁₂
  constructor
  · linear_combination he₂ - he₆
  · linear_combination he₈ + he₁₂

open Classical in
/-- The three sources at the exterior mask one select the same free words.
Consequently its opposite count is their common chosen count. -/
theorem chosen_and_receiver_counts {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    (hC : chosenSupport C b = chosenMasks.map cubeMask.toEmbedding) :
    (bank C transverse b (cubeMask 9)).card = (bank C transverse b (cubeMask 0)).card ∧
    (bank C transverse (!b) (cubeMask 1)).card = (bank C transverse b (cubeMask 0)).card := by
  have hzero (x : Q 4 → ZMod 3)
      (hx : ∀ p ∉ chosenSupport C b, x p = 0) (p : Mask) (hp : p ∉ chosenMasks) :
      x (cubeMask p) = 0 := hx _ (by simpa only [hC, mem_map_equiv, cubeMask.symm_apply_apply] using hp)
  have h3 (u : Q 5) := chosen_bank_mem_iff_of_proportional hr hb
    (p := cubeMask 3) (q := cubeMask 0) (by decide) (a := 1) (by decide)
    (fun x hz he => by simpa only [one_mul] using (proportional x (hzero x hz) he).1) u
  have h9 (u : Q 5) := chosen_bank_mem_iff_of_proportional hr hb
    (p := cubeMask 9) (q := cubeMask 0) (by decide) (a := 1) (by decide)
    (fun x hz he => by simpa only [one_mul] using (proportional x (hzero x hz) he).2) u
  constructor
  · rw [bank_card_eq_free_words, bank_card_eq_free_words]
    congr 1
    exact filter_congr (fun u _ => h9 u)
  have hout : cubeMask 1 ∉ chosenSupport C b := by rw [hC]; decide
  have hin : incoming (chosenSupport C b) (cubeMask 1) = {0, 1, 3} := by
    rw [hC]
    decide
  have hthree : (incoming (chosenSupport C b) (cubeMask 1)).card = 3 := by rw [hin]; decide
  rw [bank_card_eq_free_words, bank_card_eq_free_words]
  congr 1
  apply filter_congr
  intro u _
  have flip₀ : flip (cubeMask 1) (0 : Fin 4) = cubeMask 0 := by rw [← decode_flip]; rfl
  have flip₁ : flip (cubeMask 1) (1 : Fin 4) = cubeMask 3 := by rw [← decode_flip]; rfl
  have flip₃ : flip (cubeMask 1) (3 : Fin 4) = cubeMask 9 := by rw [← decode_flip]; rfl
  have hpar : parity (lift u (cubeMask 0)) = !parity (lift u (cubeMask 1)) := by
    rw [← flip₀, ← flip_lift_transverse, parity_flip]
  by_cases htop : parity (lift u (cubeMask 1)) = !b
  · rw [opposite_mem_iff_of_three_incoming hr hb hout hthree u htop, hin]
    constructor
    · intro h
      simpa only [flip₀] using h 0 (by decide)
    · intro h i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simpa only [flip₀] using h
      · simpa only [flip₁] using (h3 u).mpr h
      · simpa only [flip₃] using (h9 u).mpr h
  · have hbottom : parity (lift u (cubeMask 0)) ≠ b := by
      intro he
      apply htop
      rw [hpar] at he
      cases h : parity (lift u (cubeMask 1)) <;> cases b <;> simp_all
    exact ⟨fun h => (htop (mem_bank.mp h).2.1).elim,
      fun h => (hbottom (mem_bank.mp h).2.1).elim⟩

#print axioms chosen_and_receiver_counts

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20Transfer
