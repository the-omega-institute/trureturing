/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPurePrismIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The synchronized leaves of the red prism control the blue receiver budget. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPurePrismBudget

/-! Derive the two prism inequalities from the existing direction-resolved
cubic profile and the checked transverse shape. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePrismIncidence

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9OneEmptyColourProfile (ColourProfile Admissible)
open Q9FourteenPureIncidenceRows (Exterior support incoming)
open Q9FourteenPurePrismBudget (center_leaf_bound red_direction_bound no_prism_budgets)

def pureColours : Bool → Finset Mask
  | false => {1, 4, 5, 7, 9, 13}
  | true => {2, 6, 8, 10, 11, 12, 14, 15}

private abbrev red (K : ColourProfile) := K.side false
private abbrev blue (K : ColourProfile) := K.side true
private abbrev n (K : ColourProfile) (c : Bool) (p : Mask) :=
  (K.side c).chosen p + (K.side c).opposite p

private theorem sum_fin_4 (f : Fin 4 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;>
    congr 1 <;> rfl

private theorem sum_fin_16 (f : Fin 16 → ℕ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;>
    congr 1 <;> rfl

private theorem leaves_sync {K : ColourProfile} (he : Exterior K pureColours ∅) :
    (red K).chosen 0 = (red K).chosen 3 ∧ (red K).chosen 0 = (red K).chosen 9 ∧
    (red K).chosen 4 = (red K).chosen 7 ∧ (red K).chosen 4 = (red K).chosen 13 ∧
    (blue K).chosen 0 = (blue K).chosen 3 := by
  exact ⟨he.transport false 0 3 (by decide +kernel), he.transport false 0 9 (by decide +kernel),
    he.transport false 4 7 (by decide +kernel), he.transport false 4 13 (by decide +kernel),
    he.transport true 0 3 (by decide +kernel)⟩

private theorem capacity {K : ColourProfile} (h : Admissible K pureColours ∅)
    (c : Bool) (p : Mask) : n K c p ≤ 17 := by
  have hc := h.union_profile.occupancy p
  change (red K).chosen p + (blue K).chosen p + ((red K).opposite p + (blue K).opposite p)
    ≤ 17 at hc
  cases c <;> simp only [n, red, blue] at * <;> omega

private theorem red_zero {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) (p : Mask) (hp : p ∉ support pureColours ∅ false) :
    (red K).chosen p = 0 ∧ (red K).opposite p = 0 := by
  have hp' : p ∈ pureColours true ∧ (incoming (support pureColours ∅ false) p).card ≤ 2 := by
    fin_cases p <;> first | exact False.elim (hp (by decide +kernel)) | decide +kernel
  exact ⟨h.chosen_zero_pure false p hp'.1, he.opposite_zero false p hp hp'.2⟩

private theorem blue_chosen_zero {K : ColourProfile} (h : Admissible K pureColours ∅)
    (p : Mask) (hp : p ∉ support pureColours ∅ true) : (blue K).chosen p = 0 := by
  apply h.chosen_zero_pure
  fin_cases p <;> first | exact False.elim (hp (by decide +kernel)) | decide +kernel

private theorem blue_opposite_zero {K : ColourProfile} (he : Exterior K pureColours ∅)
    (p : Mask) (hp : p ∉ insert 4 (insert 7 (support pureColours ∅ true))) :
    (blue K).opposite p = 0 := by
  apply he.opposite_zero true p
  · exact fun h => hp (mem_insert_of_mem (mem_insert_of_mem h))
  · fin_cases p <;> first | exact False.elim (hp (by decide +kernel)) | decide +kernel

private theorem red_edge_zero {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) (p : Mask) (i : Fin 4)
    (hz : p ∉ support pureColours ∅ false ∨ maskFlip p i ∉ support pureColours ∅ false) :
    (red K).edge p i = 0 := by
  rcases hz with hp | hq
  · exact Nat.eq_zero_of_le_zero ((red_zero h he p hp).1 ▸ h.edge_source false p i)
  · exact Nat.eq_zero_of_le_zero ((red_zero h he (maskFlip p i) hq).2 ▸ h.edge_target false p i)


set_option maxHeartbeats 2000000 in
private theorem red_total_population {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) :
    n K false 0 + n K false 1 + n K false 3 + n K false 4 +
      n K false 5 + n K false 7 + n K false 9 + n K false 13 = 6 * K.direction false := by
  have zero2 := red_zero h he 2 (by decide +kernel)
  have zero6 := red_zero h he 6 (by decide +kernel)
  have zero8 := red_zero h he 8 (by decide +kernel)
  have zero10 := red_zero h he 10 (by decide +kernel)
  have zero11 := red_zero h he 11 (by decide +kernel)
  have zero12 := red_zero h he 12 (by decide +kernel)
  have zero14 := red_zero h he 14 (by decide +kernel)
  have zero15 := red_zero h he 15 (by decide +kernel)
  have hredchosen : (red K).chosen 0 + (red K).chosen 1 + (red K).chosen 2 + (red K).chosen 3 + (red K).chosen 4 + (red K).chosen 5 + (red K).chosen 6 + (red K).chosen 7 + (red K).chosen 8 + (red K).chosen 9 + (red K).chosen 10 + (red K).chosen 11 + (red K).chosen 12 + (red K).chosen 13 + (red K).chosen 14 + (red K).chosen 15 =
      3 * K.direction false := by
    have heq := h.chosen_total false
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [zero2.1, zero6.1, zero8.1, zero10.1, zero11.1, zero12.1, zero14.1, zero15.1] at hredchosen
  have hredopposite : (red K).opposite 0 + (red K).opposite 1 + (red K).opposite 2 + (red K).opposite 3 + (red K).opposite 4 + (red K).opposite 5 + (red K).opposite 6 + (red K).opposite 7 + (red K).opposite 8 + (red K).opposite 9 + (red K).opposite 10 + (red K).opposite 11 + (red K).opposite 12 + (red K).opposite 13 + (red K).opposite 14 + (red K).opposite 15 =
      3 * K.direction false := by
    have heq := h.opposite_total false
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [zero2.2, zero6.2, zero8.2, zero10.2, zero11.2, zero12.2, zero14.2, zero15.2] at hredopposite
  simp only [n, red, blue] at *
  omega

set_option maxHeartbeats 2000000 in
private theorem blue_total_population {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) :
    n K true 0 + n K true 2 + n K true 3 + n K true 4 + n K true 6 +
      n K true 7 + n K true 8 + n K true 10 + n K true 11 + n K true 12 +
      n K true 14 + n K true 15 = 6 * K.direction true := by
  have zerochosen1 := blue_chosen_zero h 1 (by decide +kernel)
  have zerochosen4 := blue_chosen_zero h 4 (by decide +kernel)
  have zerochosen5 := blue_chosen_zero h 5 (by decide +kernel)
  have zerochosen7 := blue_chosen_zero h 7 (by decide +kernel)
  have zerochosen9 := blue_chosen_zero h 9 (by decide +kernel)
  have zerochosen13 := blue_chosen_zero h 13 (by decide +kernel)
  have zeroopposite1 := blue_opposite_zero he 1 (by decide +kernel)
  have zeroopposite5 := blue_opposite_zero he 5 (by decide +kernel)
  have zeroopposite9 := blue_opposite_zero he 9 (by decide +kernel)
  have zeroopposite13 := blue_opposite_zero he 13 (by decide +kernel)
  have hbluechosen : (blue K).chosen 0 + (blue K).chosen 1 + (blue K).chosen 2 + (blue K).chosen 3 + (blue K).chosen 4 + (blue K).chosen 5 + (blue K).chosen 6 + (blue K).chosen 7 + (blue K).chosen 8 + (blue K).chosen 9 + (blue K).chosen 10 + (blue K).chosen 11 + (blue K).chosen 12 + (blue K).chosen 13 + (blue K).chosen 14 + (blue K).chosen 15 =
      3 * K.direction true := by
    have heq := h.chosen_total true
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [zerochosen1, zerochosen4, zerochosen5, zerochosen7, zerochosen9, zerochosen13] at hbluechosen
  have hblueopposite : (blue K).opposite 0 + (blue K).opposite 1 + (blue K).opposite 2 + (blue K).opposite 3 + (blue K).opposite 4 + (blue K).opposite 5 + (blue K).opposite 6 + (blue K).opposite 7 + (blue K).opposite 8 + (blue K).opposite 9 + (blue K).opposite 10 + (blue K).opposite 11 + (blue K).opposite 12 + (blue K).opposite 13 + (blue K).opposite 14 + (blue K).opposite 15 =
      3 * K.direction true := by
    have heq := h.opposite_total true
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [zeroopposite1, zeroopposite5, zeroopposite9, zeroopposite13] at hblueopposite
  simp only [n, red, blue] at *
  omega

set_option maxHeartbeats 2000000 in
private theorem red_spokes_and_cut {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) :
    9 * K.direction false ≤ 34 + 12 * ((red K).chosen 0 + (red K).chosen 4) ∧
      K.direction false % 2 = (n K false 9 + n K false 13) % 2 := by
  obtain ⟨h03, h09, h47, h413, _⟩ := leaves_sync he
  have zero2 := red_zero h he 2 (by decide +kernel)
  have zero6 := red_zero h he 6 (by decide +kernel)
  have zero8 := red_zero h he 8 (by decide +kernel)
  have zero10 := red_zero h he 10 (by decide +kernel)
  have zero11 := red_zero h he 11 (by decide +kernel)
  have zero12 := red_zero h he 12 (by decide +kernel)
  have zero14 := red_zero h he 14 (by decide +kernel)
  have zero15 := red_zero h he 15 (by decide +kernel)
  have hredchosen : (red K).chosen 0 + (red K).chosen 1 + (red K).chosen 2 + (red K).chosen 3 + (red K).chosen 4 + (red K).chosen 5 + (red K).chosen 6 + (red K).chosen 7 + (red K).chosen 8 + (red K).chosen 9 + (red K).chosen 10 + (red K).chosen 11 + (red K).chosen 12 + (red K).chosen 13 + (red K).chosen 14 + (red K).chosen 15 =
      3 * K.direction false := by
    have heq := h.chosen_total false
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [zero2.1, zero6.1, zero8.1, zero10.1, zero11.1, zero12.1, zero14.1, zero15.1] at hredchosen
  have hredopposite : (red K).opposite 0 + (red K).opposite 1 + (red K).opposite 2 + (red K).opposite 3 + (red K).opposite 4 + (red K).opposite 5 + (red K).opposite 6 + (red K).opposite 7 + (red K).opposite 8 + (red K).opposite 9 + (red K).opposite 10 + (red K).opposite 11 + (red K).opposite 12 + (red K).opposite 13 + (red K).opposite 14 + (red K).opposite 15 =
      3 * K.direction false := by
    have heq := h.opposite_total false
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [zero2.2, zero6.2, zero8.2, zero10.2, zero11.2, zero12.2, zero14.2, zero15.2] at hredopposite
  have hdir0 : (red K).edge 0 0 + (red K).edge 1 0 + (red K).edge 2 0 + (red K).edge 3 0 + (red K).edge 4 0 + (red K).edge 5 0 + (red K).edge 6 0 + (red K).edge 7 0 + (red K).edge 8 0 + (red K).edge 9 0 + (red K).edge 10 0 + (red K).edge 11 0 + (red K).edge 12 0 + (red K).edge 13 0 + (red K).edge 14 0 + (red K).edge 15 0 =
      K.direction false := by
    have heq := h.direction_total false 0
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [red_edge_zero h he 2 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 3 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 6 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 7 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 8 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 9 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 10 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 11 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 12 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 13 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 14 0 (by decide +kernel)] at hdir0
  rw [red_edge_zero h he 15 0 (by decide +kernel)] at hdir0
  have hdir1 : (red K).edge 0 1 + (red K).edge 1 1 + (red K).edge 2 1 + (red K).edge 3 1 + (red K).edge 4 1 + (red K).edge 5 1 + (red K).edge 6 1 + (red K).edge 7 1 + (red K).edge 8 1 + (red K).edge 9 1 + (red K).edge 10 1 + (red K).edge 11 1 + (red K).edge 12 1 + (red K).edge 13 1 + (red K).edge 14 1 + (red K).edge 15 1 =
      K.direction false := by
    have heq := h.direction_total false 1
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [red_edge_zero h he 0 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 2 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 4 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 6 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 8 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 9 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 10 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 11 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 12 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 13 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 14 1 (by decide +kernel)] at hdir1
  rw [red_edge_zero h he 15 1 (by decide +kernel)] at hdir1
  have hdir3 : (red K).edge 0 3 + (red K).edge 1 3 + (red K).edge 2 3 + (red K).edge 3 3 + (red K).edge 4 3 + (red K).edge 5 3 + (red K).edge 6 3 + (red K).edge 7 3 + (red K).edge 8 3 + (red K).edge 9 3 + (red K).edge 10 3 + (red K).edge 11 3 + (red K).edge 12 3 + (red K).edge 13 3 + (red K).edge 14 3 + (red K).edge 15 3 =
      K.direction false := by
    have heq := h.direction_total false 3
    rw [sum_fin_16] at heq
    simpa only [add_assoc] using heq
  rw [red_edge_zero h he 0 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 2 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 3 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 4 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 6 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 7 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 8 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 10 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 11 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 12 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 14 3 (by decide +kernel)] at hdir3
  rw [red_edge_zero h he 15 3 (by decide +kernel)] at hdir3
  have hredchosen1 : (red K).free 1 + (red K).edge 1 0 + (red K).edge 1 1 + (red K).edge 1 2 + (red K).edge 1 3 = 3 * (red K).chosen 1 := by
    have heq := h.chosen_degree false 1
    rw [sum_fin_4] at heq
    simpa only [add_assoc] using heq
  have hredopposite1 : (red K).free 1 + (red K).edge 0 0 + (red K).edge 3 1 + (red K).edge 5 2 + (red K).edge 9 3 = 3 * (red K).opposite 1 := by
    have heq := h.opposite_degree false 1
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 1 0 = 0 from rfl), (show maskFlip 1 1 = 3 from rfl),
      (show maskFlip 1 2 = 5 from rfl), (show maskFlip 1 3 = 9 from rfl)] using heq
  have hredchosen5 : (red K).free 5 + (red K).edge 5 0 + (red K).edge 5 1 + (red K).edge 5 2 + (red K).edge 5 3 = 3 * (red K).chosen 5 := by
    have heq := h.chosen_degree false 5
    rw [sum_fin_4] at heq
    simpa only [add_assoc] using heq
  have hredopposite5 : (red K).free 5 + (red K).edge 4 0 + (red K).edge 7 1 + (red K).edge 1 2 + (red K).edge 13 3 = 3 * (red K).opposite 5 := by
    have heq := h.opposite_degree false 5
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 5 0 = 4 from rfl), (show maskFlip 5 1 = 7 from rfl),
      (show maskFlip 5 2 = 1 from rfl), (show maskFlip 5 3 = 13 from rfl)] using heq
  have hredchosen9 : (red K).free 9 + (red K).edge 9 0 + (red K).edge 9 1 + (red K).edge 9 2 + (red K).edge 9 3 = 3 * (red K).chosen 9 := by
    have heq := h.chosen_degree false 9
    rw [sum_fin_4] at heq
    simpa only [add_assoc] using heq
  rw [red_edge_zero h he 9 0 (by decide +kernel)] at hredchosen9
  rw [red_edge_zero h he 9 1 (by decide +kernel)] at hredchosen9
  have hredopposite9 : (red K).free 9 + (red K).edge 8 0 + (red K).edge 11 1 + (red K).edge 13 2 + (red K).edge 1 3 = 3 * (red K).opposite 9 := by
    have heq := h.opposite_degree false 9
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 9 0 = 8 from rfl), (show maskFlip 9 1 = 11 from rfl),
      (show maskFlip 9 2 = 13 from rfl), (show maskFlip 9 3 = 1 from rfl)] using heq
  rw [red_edge_zero h he 8 0 (by decide +kernel)] at hredopposite9
  rw [red_edge_zero h he 11 1 (by decide +kernel)] at hredopposite9
  have hredchosen13 : (red K).free 13 + (red K).edge 13 0 + (red K).edge 13 1 + (red K).edge 13 2 + (red K).edge 13 3 = 3 * (red K).chosen 13 := by
    have heq := h.chosen_degree false 13
    rw [sum_fin_4] at heq
    simpa only [add_assoc] using heq
  rw [red_edge_zero h he 13 0 (by decide +kernel)] at hredchosen13
  rw [red_edge_zero h he 13 1 (by decide +kernel)] at hredchosen13
  have hredopposite13 : (red K).free 13 + (red K).edge 12 0 + (red K).edge 15 1 + (red K).edge 9 2 + (red K).edge 5 3 = 3 * (red K).opposite 13 := by
    have heq := h.opposite_degree false 13
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 13 0 = 12 from rfl), (show maskFlip 13 1 = 15 from rfl),
      (show maskFlip 13 2 = 9 from rfl), (show maskFlip 13 3 = 5 from rfl)] using heq
  rw [red_edge_zero h he 12 0 (by decide +kernel)] at hredopposite13
  rw [red_edge_zero h he 15 1 (by decide +kernel)] at hredopposite13
  constructor
  · apply center_leaf_bound
      (H := (red K).chosen 1 + (red K).chosen 5)
      (K := (red K).opposite 1 + (red K).opposite 5)
      (U := (red K).edge 1 0 + (red K).edge 1 1 + (red K).edge 1 3 +
            (red K).edge 5 0 + (red K).edge 5 1 + (red K).edge 5 3)
      (V := (red K).edge 0 0 + (red K).edge 3 1 + (red K).edge 9 3 +
            (red K).edge 4 0 + (red K).edge 7 1 + (red K).edge 13 3)
    · simp only [n, red, blue] at *
      omega
    · have h₁ := capacity h false 1
      have h₅ := capacity h false 5
      dsimp only [n, red, blue] at h₁ h₅
      simp only [n, red, blue] at *
      omega
    · simp only [n, red, blue] at *
      omega
    · simp only [n, red, blue] at *
      omega
    ·
      have ht1_0 := h.edge_target false 1 0
      change (red K).edge 1 0 ≤ (red K).opposite 0 at ht1_0
      have ht1_1 := h.edge_target false 1 1
      change (red K).edge 1 1 ≤ (red K).opposite 3 at ht1_1
      have ht1_3 := h.edge_target false 1 3
      change (red K).edge 1 3 ≤ (red K).opposite 9 at ht1_3
      have ht5_0 := h.edge_target false 5 0
      change (red K).edge 5 0 ≤ (red K).opposite 4 at ht5_0
      have ht5_1 := h.edge_target false 5 1
      change (red K).edge 5 1 ≤ (red K).opposite 7 at ht5_1
      have ht5_3 := h.edge_target false 5 3
      change (red K).edge 5 3 ≤ (red K).opposite 13 at ht5_3
      simp only [n, red, blue] at *
      omega
  · dsimp only [n, red, blue]
    simp only [n, red, blue] at *
    omega

set_option maxHeartbeats 2000000 in
private theorem red_singletons {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) (ha : (red K).chosen 0 = 1) :
    n K false 0 ≤ 4 ∧ n K false 3 ≤ 4 ∧ n K false 9 ≤ 4 := by
  obtain ⟨h03, h09, _, _, _⟩ := leaves_sync he
  refine ⟨?_, ?_, ?_⟩
  · have degree : (red K).free 0 + (red K).edge 1 0 + (red K).edge 2 1 + (red K).edge 4 2 + (red K).edge 8 3 = 3 * (red K).opposite 0 := by
      have heq := h.opposite_degree false 0
      rw [sum_fin_4] at heq
      simpa only [add_assoc, (show maskFlip 0 0 = 1 from rfl), (show maskFlip 0 1 = 2 from rfl),
        (show maskFlip 0 2 = 4 from rfl), (show maskFlip 0 3 = 8 from rfl)] using heq
    have edge0 := h.edge_target false 1 0
    change (red K).edge 1 0 ≤ (red K).opposite 0 at edge0
    have hz1 := (fun p hp => (red_zero h he p hp).1) 2 (by decide +kernel)
    have edge1 := h.edge_source false 2 1
    rw [hz1] at edge1
    have edge2 := h.edge_target false 4 2
    change (red K).edge 4 2 ≤ (red K).opposite 0 at edge2
    have hz3 := (fun p hp => (red_zero h he p hp).1) 8 (by decide +kernel)
    have edge3 := h.edge_source false 8 3
    rw [hz3] at edge3
    have hbudget := h.chosen_degree false 0
    change (red K).chosen 0 + (red K).opposite 0 ≤ 4
    simp only [n, red, blue] at *
    omega
  · have degree : (red K).free 3 + (red K).edge 2 0 + (red K).edge 1 1 + (red K).edge 7 2 + (red K).edge 11 3 = 3 * (red K).opposite 3 := by
      have heq := h.opposite_degree false 3
      rw [sum_fin_4] at heq
      simpa only [add_assoc, (show maskFlip 3 0 = 2 from rfl), (show maskFlip 3 1 = 1 from rfl),
        (show maskFlip 3 2 = 7 from rfl), (show maskFlip 3 3 = 11 from rfl)] using heq
    have hz0 := (fun p hp => (red_zero h he p hp).1) 2 (by decide +kernel)
    have edge0 := h.edge_source false 2 0
    rw [hz0] at edge0
    have edge1 := h.edge_target false 1 1
    change (red K).edge 1 1 ≤ (red K).opposite 3 at edge1
    have edge2 := h.edge_target false 7 2
    change (red K).edge 7 2 ≤ (red K).opposite 3 at edge2
    have hz3 := (fun p hp => (red_zero h he p hp).1) 11 (by decide +kernel)
    have edge3 := h.edge_source false 11 3
    rw [hz3] at edge3
    have hbudget := h.chosen_degree false 3
    change (red K).chosen 3 + (red K).opposite 3 ≤ 4
    simp only [n, red, blue] at *
    omega
  · have degree : (red K).free 9 + (red K).edge 8 0 + (red K).edge 11 1 + (red K).edge 13 2 + (red K).edge 1 3 = 3 * (red K).opposite 9 := by
      have heq := h.opposite_degree false 9
      rw [sum_fin_4] at heq
      simpa only [add_assoc, (show maskFlip 9 0 = 8 from rfl), (show maskFlip 9 1 = 11 from rfl),
        (show maskFlip 9 2 = 13 from rfl), (show maskFlip 9 3 = 1 from rfl)] using heq
    have hz0 := (fun p hp => (red_zero h he p hp).1) 8 (by decide +kernel)
    have edge0 := h.edge_source false 8 0
    rw [hz0] at edge0
    have hz1 := (fun p hp => (red_zero h he p hp).1) 11 (by decide +kernel)
    have edge1 := h.edge_source false 11 1
    rw [hz1] at edge1
    have edge2 := h.edge_target false 13 2
    change (red K).edge 13 2 ≤ (red K).opposite 9 at edge2
    have edge3 := h.edge_target false 1 3
    change (red K).edge 1 3 ≤ (red K).opposite 9 at edge3
    have hbudget := h.chosen_degree false 9
    change (red K).chosen 9 + (red K).opposite 9 ≤ 4
    simp only [n, red, blue] at *
    omega

set_option maxHeartbeats 2000000 in
private theorem blue_receiver_pair_0 {K : ColourProfile} (h : Admissible K pureColours ∅) :
    n K true 0 + n K true 4 ≤ 4 * (blue K).chosen 0 := by
  have degree : (blue K).free 0 + (blue K).edge 1 0 + (blue K).edge 2 1 + (blue K).edge 4 2 + (blue K).edge 8 3 = 3 * (blue K).opposite 0 := by
    have heq := h.opposite_degree true 0
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 0 0 = 1 from rfl), (show maskFlip 0 1 = 2 from rfl),
      (show maskFlip 0 2 = 4 from rfl), (show maskFlip 0 3 = 8 from rfl)] using heq
  have hz0 := blue_chosen_zero h 1 (by decide +kernel)
  have edge0 := h.edge_source true 1 0
  rw [hz0] at edge0
  have edge1 := h.edge_target true 2 1
  change (blue K).edge 2 1 ≤ (blue K).opposite 0 at edge1
  have hz2 := blue_chosen_zero h 4 (by decide +kernel)
  have edge2 := h.edge_source true 4 2
  rw [hz2] at edge2
  have edge3 := h.edge_target true 8 3
  change (blue K).edge 8 3 ≤ (blue K).opposite 0 at edge3
  have hfree := h.chosen_degree true 4
  rw [blue_chosen_zero h 4 (by decide +kernel)] at hfree
  have receiver : (blue K).free 4 + (blue K).edge 5 0 + (blue K).edge 6 1 + (blue K).edge 0 2 + (blue K).edge 12 3 = 3 * (blue K).opposite 4 := by
    have heq := h.opposite_degree true 4
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 4 0 = 5 from rfl), (show maskFlip 4 1 = 6 from rfl),
      (show maskFlip 4 2 = 0 from rfl), (show maskFlip 4 3 = 12 from rfl)] using heq
  have rz0 := blue_chosen_zero h 5 (by decide +kernel)
  have receiverEdge0 := h.edge_source true 5 0
  rw [rz0] at receiverEdge0
  have receiverEdge1 := h.edge_target true 6 1
  change (blue K).edge 6 1 ≤ (blue K).opposite 4 at receiverEdge1
  have receiverEdge2 := h.edge_target true 0 2
  change (blue K).edge 0 2 ≤ (blue K).opposite 4 at receiverEdge2
  have receiverEdge3 := h.edge_target true 12 3
  change (blue K).edge 12 3 ≤ (blue K).opposite 4 at receiverEdge3
  have supply : (blue K).free 0 + (blue K).edge 0 0 + (blue K).edge 0 1 + (blue K).edge 0 2 + (blue K).edge 0 3 = 3 * (blue K).chosen 0 := by
    have heq := h.chosen_degree true 0
    rw [sum_fin_4] at heq
    simpa only [add_assoc] using heq
  have hzero := blue_chosen_zero h 4 (by decide +kernel)
  simp only [n, red, blue] at *
  omega

set_option maxHeartbeats 2000000 in
private theorem blue_receiver_pair_3 {K : ColourProfile} (h : Admissible K pureColours ∅) :
    n K true 3 + n K true 7 ≤ 4 * (blue K).chosen 3 := by
  have degree : (blue K).free 3 + (blue K).edge 2 0 + (blue K).edge 1 1 + (blue K).edge 7 2 + (blue K).edge 11 3 = 3 * (blue K).opposite 3 := by
    have heq := h.opposite_degree true 3
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 3 0 = 2 from rfl), (show maskFlip 3 1 = 1 from rfl),
      (show maskFlip 3 2 = 7 from rfl), (show maskFlip 3 3 = 11 from rfl)] using heq
  have edge0 := h.edge_target true 2 0
  change (blue K).edge 2 0 ≤ (blue K).opposite 3 at edge0
  have hz1 := blue_chosen_zero h 1 (by decide +kernel)
  have edge1 := h.edge_source true 1 1
  rw [hz1] at edge1
  have hz2 := blue_chosen_zero h 7 (by decide +kernel)
  have edge2 := h.edge_source true 7 2
  rw [hz2] at edge2
  have edge3 := h.edge_target true 11 3
  change (blue K).edge 11 3 ≤ (blue K).opposite 3 at edge3
  have hfree := h.chosen_degree true 7
  rw [blue_chosen_zero h 7 (by decide +kernel)] at hfree
  have receiver : (blue K).free 7 + (blue K).edge 6 0 + (blue K).edge 5 1 + (blue K).edge 3 2 + (blue K).edge 15 3 = 3 * (blue K).opposite 7 := by
    have heq := h.opposite_degree true 7
    rw [sum_fin_4] at heq
    simpa only [add_assoc, (show maskFlip 7 0 = 6 from rfl), (show maskFlip 7 1 = 5 from rfl),
      (show maskFlip 7 2 = 3 from rfl), (show maskFlip 7 3 = 15 from rfl)] using heq
  have receiverEdge0 := h.edge_target true 6 0
  change (blue K).edge 6 0 ≤ (blue K).opposite 7 at receiverEdge0
  have rz1 := blue_chosen_zero h 5 (by decide +kernel)
  have receiverEdge1 := h.edge_source true 5 1
  rw [rz1] at receiverEdge1
  have receiverEdge2 := h.edge_target true 3 2
  change (blue K).edge 3 2 ≤ (blue K).opposite 7 at receiverEdge2
  have receiverEdge3 := h.edge_target true 15 3
  change (blue K).edge 15 3 ≤ (blue K).opposite 7 at receiverEdge3
  have supply : (blue K).free 3 + (blue K).edge 3 0 + (blue K).edge 3 1 + (blue K).edge 3 2 + (blue K).edge 3 3 = 3 * (blue K).chosen 3 := by
    have heq := h.chosen_degree true 3
    rw [sum_fin_4] at heq
    simpa only [add_assoc] using heq
  have hzero := blue_chosen_zero h 7 (by decide +kernel)
  simp only [n, red, blue] at *
  omega

set_option maxHeartbeats 2000000 in
/-- The red prism reduces case fourteen to a local capacity in the two mixed
banks and three sharper receiver bounds when the red shell is full. -/
theorem excludes {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅)
    (hR₀ : n K false 0 ≤ 12) (hR₃ : n K false 3 ≤ 12)
    (hB₀ : n K true 0 ≤ 12) (hB₃ : n K true 3 ≤ 12)
    (hx_small : 1 < (red K).chosen 0 → (blue K).chosen 0 ≤ 2)
    (ha_small : 1 < (blue K).chosen 0 → (red K).chosen 0 ≤ 2)
    (hfull : (red K).chosen 0 = 5 → (blue K).chosen 0 = 1 →
      n K true 2 ≤ 15 ∧ n K true 8 ≤ 15 ∧ n K true 11 ≤ 15) : False := by
  have hR := red_total_population h he
  have hB := blue_total_population h he
  have hsum := h.direction_sum
  obtain ⟨hspokes, hcut⟩ := red_spokes_and_cut h he
  obtain ⟨_, _, h47, _, hblue03⟩ := leaves_sync he
  have hr1 := capacity h false 1
  have hr4 := capacity h false 4
  have hr5 := capacity h false 5
  have hr7 := capacity h false 7
  have hr9 := capacity h false 9
  have hr13 := capacity h false 13
  have hb2 := capacity h true 2
  have hb8 := capacity h true 8
  have hb10 := capacity h true 10
  have hb11 := capacity h true 11
  have hb14 := capacity h true 14

  have hd := red_direction_bound (n₉ := n K false 9) (n₁₃ := n K false 13)
    (by omega) hr9 hr13 hcut
  have hx := he.positive true 0 (by decide +kernel)
  have ha := h.mixed_bounds false 0 (by decide +kernel)
  have hamin : 1 ≤ (red K).chosen 0 := ha.1
  have hzB4 := blue_chosen_zero h 4 (by decide +kernel)
  have hzB7 := blue_chosen_zero h 7 (by decide +kernel)
  have hb04 := blue_receiver_pair_0 h
  have hb37 := blue_receiver_pair_3 h
  rw [← hblue03] at hb37
  have hc6 := h.cross_chosen false 4 1
  have ho6 := h.cross_opposite false 4 1
  change (red K).chosen 4 + (blue K).chosen 6 ≤ 16 at hc6
  change (red K).chosen 4 + (blue K).opposite 6 ≤ 16 at ho6
  have hb6 : n K true 6 + 2 * (red K).chosen 4 ≤ 32 := by
    simp only [n, red, blue] at *
    omega
  have hc12 := h.cross_chosen false 4 3
  have ho12 := h.cross_opposite false 4 3
  change (red K).chosen 4 + (blue K).chosen 12 ≤ 16 at hc12
  change (red K).chosen 4 + (blue K).opposite 12 ≤ 16 at ho12
  have hb12 : n K true 12 + 2 * (red K).chosen 4 ≤ 32 := by
    simp only [n, red, blue] at *
    omega
  have hc15 := h.cross_chosen false 7 3
  have ho15 := h.cross_opposite false 7 3
  change (red K).chosen 7 + (blue K).chosen 15 ≤ 16 at hc15
  change (red K).chosen 7 + (blue K).opposite 15 ≤ 16 at ho15
  have hb15 : n K true 15 + 2 * (red K).chosen 4 ≤ 32 := by
    simp only [n, red, blue] at *
    omega

  have ha₂ : 2 ≤ (red K).chosen 0 := by
    by_contra hlo
    have ha₁ : (red K).chosen 0 = 1 := by
      simp only [red] at *
      omega
    obtain ⟨h0, h3, h9⟩ := red_singletons h he ha₁
    have hzero : n K true 9 = 0 := by
      dsimp only [n, red, blue]
      rw [blue_chosen_zero h 9 (by decide +kernel),
        blue_opposite_zero he 9 (by decide +kernel), Nat.zero_add]
    have hcap1 := h.union_profile.occupancy 1
    change (red K).chosen 1 + (blue K).chosen 1 +
      ((red K).opposite 1 + (blue K).opposite 1) ≤ 17 at hcap1
    rw [blue_chosen_zero h 1 (by decide +kernel)] at hcap1
    rw [blue_opposite_zero he 1 (by decide +kernel)] at hcap1
    have hcap2 := h.union_profile.occupancy 2
    change (red K).chosen 2 + (blue K).chosen 2 +
      ((red K).opposite 2 + (blue K).opposite 2) ≤ 17 at hcap2
    have hzR2 := red_zero h he 2 (by decide +kernel)
    rw [hzR2.1, hzR2.2] at hcap2
    have hcap4 := h.union_profile.occupancy 4
    change (red K).chosen 4 + (blue K).chosen 4 +
      ((red K).opposite 4 + (blue K).opposite 4) ≤ 17 at hcap4
    rw [blue_chosen_zero h 4 (by decide +kernel)] at hcap4
    have hcap5 := h.union_profile.occupancy 5
    change (red K).chosen 5 + (blue K).chosen 5 +
      ((red K).opposite 5 + (blue K).opposite 5) ≤ 17 at hcap5
    rw [blue_chosen_zero h 5 (by decide +kernel)] at hcap5
    rw [blue_opposite_zero he 5 (by decide +kernel)] at hcap5
    have hcap6 := h.union_profile.occupancy 6
    change (red K).chosen 6 + (blue K).chosen 6 +
      ((red K).opposite 6 + (blue K).opposite 6) ≤ 17 at hcap6
    have hzR6 := red_zero h he 6 (by decide +kernel)
    rw [hzR6.1, hzR6.2] at hcap6
    have hcap7 := h.union_profile.occupancy 7
    change (red K).chosen 7 + (blue K).chosen 7 +
      ((red K).opposite 7 + (blue K).opposite 7) ≤ 17 at hcap7
    rw [blue_chosen_zero h 7 (by decide +kernel)] at hcap7
    have hcap8 := h.union_profile.occupancy 8
    change (red K).chosen 8 + (blue K).chosen 8 +
      ((red K).opposite 8 + (blue K).opposite 8) ≤ 17 at hcap8
    have hzR8 := red_zero h he 8 (by decide +kernel)
    rw [hzR8.1, hzR8.2] at hcap8
    have hcap10 := h.union_profile.occupancy 10
    change (red K).chosen 10 + (blue K).chosen 10 +
      ((red K).opposite 10 + (blue K).opposite 10) ≤ 17 at hcap10
    have hzR10 := red_zero h he 10 (by decide +kernel)
    rw [hzR10.1, hzR10.2] at hcap10
    have hcap11 := h.union_profile.occupancy 11
    change (red K).chosen 11 + (blue K).chosen 11 +
      ((red K).opposite 11 + (blue K).opposite 11) ≤ 17 at hcap11
    have hzR11 := red_zero h he 11 (by decide +kernel)
    rw [hzR11.1, hzR11.2] at hcap11
    have hcap12 := h.union_profile.occupancy 12
    change (red K).chosen 12 + (blue K).chosen 12 +
      ((red K).opposite 12 + (blue K).opposite 12) ≤ 17 at hcap12
    have hzR12 := red_zero h he 12 (by decide +kernel)
    rw [hzR12.1, hzR12.2] at hcap12
    have hcap13 := h.union_profile.occupancy 13
    change (red K).chosen 13 + (blue K).chosen 13 +
      ((red K).opposite 13 + (blue K).opposite 13) ≤ 17 at hcap13
    rw [blue_chosen_zero h 13 (by decide +kernel)] at hcap13
    rw [blue_opposite_zero he 13 (by decide +kernel)] at hcap13
    have hcap14 := h.union_profile.occupancy 14
    change (red K).chosen 14 + (blue K).chosen 14 +
      ((red K).opposite 14 + (blue K).opposite 14) ≤ 17 at hcap14
    have hzR14 := red_zero h he 14 (by decide +kernel)
    rw [hzR14.1, hzR14.2] at hcap14
    have hcap15 := h.union_profile.occupancy 15
    change (red K).chosen 15 + (blue K).chosen 15 +
      ((red K).opposite 15 + (blue K).opposite 15) ≤ 17 at hcap15
    have hzR15 := red_zero h he 15 (by decide +kernel)
    rw [hzR15.1, hzR15.2] at hcap15

    simp only [n, red, blue] at *
    omega
  apply no_prism_budgets hd hspokes ha₂ ha.2 hx hx_small ha_small
  · simp only [n, red, blue] at *
    omega
  · intro ha₅ hx₁
    obtain ⟨h2, h8, h11⟩ := hfull ha₅ hx₁
    simp only [n, red, blue] at *
    omega

#print axioms excludes

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePrismIncidence
