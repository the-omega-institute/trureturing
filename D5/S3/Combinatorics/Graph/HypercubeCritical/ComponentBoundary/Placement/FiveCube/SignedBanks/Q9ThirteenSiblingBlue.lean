/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenSiblingBlue
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-sibling-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two exterior Huang rows synchronize the transported blue mixed banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors

/-! The two Case 27 siblings have the same transported red support.
Two exterior rows synchronize each sibling's three mixed blue banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenSiblingBlue

open Finset
open BalancedCriticalSpectrum (Q IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9TransverseEdgeProfile (bank)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeRowCovariance (huangRow)
open Q9ModThreeTransverseCompression (twistBanks)
open Q9ThirteenCase43Factors (chosenField chosenField_ne_zero)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private row compressed_rows from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors

local notation "𝔽₃" => ZMod 3

/-- The transported third mixed bank, in Case 37 and Case 48 respectively. -/
def third (case48 : Bool) : Mask := if case48 then 5 else 6

def mixed (case48 : Bool) : Finset Mask := {0, 3, third case48}

def support (case48 : Bool) : Finset Mask := insert (third case48) {0, 1, 3, 7, 8, 9, 11, 13, 14, 15}

private theorem row2 {a : Q 4 → 𝔽₃}
    (he : ∀ q, huangRow a q = a q) (h2 : a (cubeMask 2) = 0) (h10 : a (cubeMask 10) = 0) :
    a (cubeMask 3) - a (cubeMask 0) - a (cubeMask 6) = 0 := by
  simpa only [show maskFlip 2 0 = 3 from rfl, show maskFlip 2 1 = 0 from rfl,
    show maskFlip 2 2 = 6 from rfl, show maskFlip 2 3 = 10 from rfl,
    show (flipSign 0 (cubeMask 2) : 𝔽₃) = 1 by decide,
    show (flipSign 1 (cubeMask 2) : 𝔽₃) = -1 by decide,
    show (flipSign 2 (cubeMask 2) : 𝔽₃) = -1 by decide,
    h2, h10, mul_zero, one_mul, neg_one_mul, add_zero, sub_eq_add_neg] using row a he 2

private theorem row4 {a : Q 4 → 𝔽₃}
    (he : ∀ q, huangRow a q = a q) (h4 : a (cubeMask 4) = 0) (h12 : a (cubeMask 12) = 0) :
    a (cubeMask 5) - a (cubeMask 6) + a (cubeMask 0) = 0 := by
  simpa only [show maskFlip 4 0 = 5 from rfl, show maskFlip 4 1 = 6 from rfl,
    show maskFlip 4 2 = 0 from rfl, show maskFlip 4 3 = 12 from rfl,
    show (flipSign 0 (cubeMask 4) : 𝔽₃) = 1 by decide,
    show (flipSign 1 (cubeMask 4) : 𝔽₃) = -1 by decide,
    show (flipSign 2 (cubeMask 4) : 𝔽₃) = 1 by decide,
    h4, h12, mul_zero, one_mul, neg_one_mul, add_zero, sub_eq_add_neg] using row a he 4

private theorem scalar_line (b : Bool) {a : Q 4 → 𝔽₃}
    (hz : ∀ p : Mask, p ∉ support b → a (cubeMask p) = 0)
    (he : ∀ q, huangRow a q = a q) :
    ∀ p ∈ mixed b, a (cubeMask p) ≠ 0 ↔ a (cubeMask 0) ≠ 0 := by
  cases b
  · have h6 : a (cubeMask 6) = a (cubeMask 0) := by
      have h := row4 he (hz 4 (by decide)) (hz 12 (by decide))
      rw [hz 5 (by decide), zero_sub] at h
      linear_combination -h
    have h3 : a (cubeMask 3) = -a (cubeMask 0) := by
      have h := row2 he (hz 2 (by decide)) (hz 10 (by decide))
      rw [h6] at h
      have ht : ∀ t : 𝔽₃, t + t = -t := by decide
      calc
        _ = a (cubeMask 0) + a (cubeMask 0) := by linear_combination h
        _ = _ := ht _
    intro p hp
    simp only [mixed, third, Bool.false_eq_true, ite_false, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · rw [h3, neg_ne_zero]
    · rw [h6]
  · have h5 : a (cubeMask 5) = -a (cubeMask 0) := by
      have h := row4 he (hz 4 (by decide)) (hz 12 (by decide))
      rw [hz 6 (by decide), sub_zero] at h
      linear_combination h
    have h3 : a (cubeMask 3) = a (cubeMask 0) := by
      have h := row2 he (hz 2 (by decide)) (hz 10 (by decide))
      rw [hz 6 (by decide), sub_zero] at h
      exact sub_eq_zero.mp h
    intro p hp
    simp only [mixed, third, ite_true, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · rw [h3]
    · rw [h5, neg_ne_zero]

open Classical in
/-- The mixed banks have identical chosen free-word supports, with bank zero
serving as the reference for the common pattern. -/
theorem blue_sibling_sync (b : Bool) {B : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching B σ) (hB : chosenSupport B false = (support b).map cubeMask.toEmbedding) :
    ∀ p ∈ mixed b, ∀ u : Q 5,
      lift u (cubeMask p) ∈ bank B transverse false (cubeMask p) ↔
      lift u (cubeMask 0) ∈ bank B transverse false (cubeMask 0) := by
  intro p hp u
  obtain ⟨hz, he⟩ := compressed_rows hr hs hB u
  have ht : ∀ (b : Bool) (q : Mask), q ∈ mixed b → cubeParity (cubeMask q) = false := by
    decide +kernel
  have h0 : cubeParity (cubeMask 0) = false := by decide
  have hl := scalar_line b hz he p hp
  simp only [twistBanks, ht b p hp, h0, Bool.false_eq_true, ite_false] at hl
  exact (chosenField_ne_zero hs _ _).symm.trans (hl.trans (chosenField_ne_zero hs _ _))

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenSiblingBlue
