/- GID: D5/S3/Geometry/Polygons/ThinRings/SectorSeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/SectorSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Erosion and row separation in the lower-left sector. -/

module

import all D5.S3.Geometry.Polygons.ThinRings.FacetProfiles
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Erosion and row separation in the lower-left sector. -/

open scoped BigOperators

namespace MehrdadFacets

def fold (n : ℕ) (y : ℤ) : ℤ := min y ((width n : ℤ) - y)

noncomputable def erosionLeft (n : ℕ) (z : ℤ) : ℤ :=
  row n (diagonalLevel n) (z - n - 1) + n + 1

theorem sector_lowest_corner_nonnegative {n : ℕ} (hn : 7 ≤ n) :
    0 ≤ sectorStart n - 2 * (n : ℤ) - 1 := by
  have hd₁ : steep n ∈ generators n := steep_mem (by omega) le_rfl
  have hd₂ : steep (n-1) ∈ generators n := steep_mem (by omega) (by omega)
  have ha : height n (steep n) = n - 1 := steep_height le_rfl (by omega)
  have hb : height n (steep (n-1)) = n - 2 := by
    rw [steep_height (m := n - 1) (by omega) (by omega)]
    omega
  have hne : steep n ≠ steep (n-1) := by
    intro he
    have hh := congrArg Prod.fst he
    simp only [steep, Int.neg_inj] at hh
    omega
  have hs₁ : southwest (steep n) := steep_sw (by omega)
  have hs₂ : southwest (steep (n-1)) := steep_sw (by omega)
  have hsub : ({steep n, steep (n-1)} : Finset Direction) ⊆ generators n := by
    simp [Finset.insert_subset_iff, hd₁, hd₂]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun d _ _ => Nat.zero_le (base n d))
  simp [base, hs₁, hs₂, hne, ha, hb] at hsum
  change n - 1 + (n - 2) ≤ corner n at hsum
  unfold sectorStart
  omega

theorem maximum_erosion_candidates {n : ℕ} (hn : 7 ≤ n) :
    erosionLeft n (sectorStart n - n) = diagonalFloor n + 3 * (n : ℤ) + 4 ∧
    erosionLeft n (sectorStart n) = diagonalFloor n + 2 * (n : ℤ) + 3 := by
  constructor
  · have he := row_two_edges_below hn (diagonalLevel n) (sectorStart n - n - n - 1)
      (by unfold sectorStart; omega) (by unfold sectorStart; omega)
    unfold erosionLeft diagonalFloor
    omega
  · have he := row_below_diagonal hn (diagonalLevel n) (sectorStart n - n - 1)
      (by unfold sectorStart; omega) (by unfold sectorStart; omega)
    unfold erosionLeft diagonalFloor
    omega

/-- Folding a neighboring row gives the row used in the lower corner test. -/
theorem folded_row_bounds {n : ℕ} {y j : ℤ} (hmid : 2*y ≤ width n)
    (hjl : y - n ≤ j) (hju : j ≤ y + n) :
    y - n ≤ fold n j ∧ fold n j ≤ y + n ∧ 2 * fold n j ≤ width n := by
  unfold fold
  by_cases hh : j ≤ (width n : ℤ) - j
  · rw [min_eq_left hh]
    omega
  · rw [min_eq_right (by omega)]
    omega

/-- Both affine terms needed to avoid truncation, and the nonempty left interval. -/
theorem neighboring_row_bounds {n : ℕ} (hn : 7 ≤ n) {y z : ℤ}
    (hy : sectorStart n ≤ y) (hym : 2 * y ≤ width n)
    (hzl : y - n ≤ z) (hzu : z ≤ y + n) (hzm : 2*z ≤ width n) :
    row n (diagonalLevel n) z ≤ row n (diagonalLevel n) y + n + 1 ∧
    erosionLeft n y ≤ erosionLeft n z + n + 1 ∧
    row n (diagonalLevel n) z + n + 1 ≤ erosionLeft n z := by
  have h0 := sector_lowest_corner_nonnegative hn
  have hfirst : (corner n : ℤ) - (n - 1 : ℕ) ≤ y - n - 1 := by
    unfold sectorStart at hy
    omega
  have hm := row_antitone (n := n) (diagonalLevel n)
    (s := y - n) (t := z) (by omega) hzl hzm
  have hs := row_slope hn (diagonalLevel n) (y-n) y (by omega) (by omega) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · unfold erosionLeft
    by_cases hh : z ≤ y
    · have hh' := row_antitone (n := n) (diagonalLevel n)
        (s := z - n - 1) (t := y - n - 1) (by omega) (by omega) (by omega)
      omega
    · have hh' := row_slope hn (diagonalLevel n) (y-n-1) (z-n-1)
        hfirst (by omega) (by omega)
      omega
  · have hh' := row_antitone (n := n) (diagonalLevel n) (s := z - n - 1) (t := z)
      (by omega) (by omega) hzm
    unfold erosionLeft
    omega

private theorem erosion_antitone {n : ℕ} (hn : 7 ≤ n) {s t : ℤ}
    (hs : sectorStart n - n ≤ s) (hst : s ≤ t) (ht : 2*t ≤ width n) :
    erosionLeft n t ≤ erosionLeft n s := by
  have h0 := sector_lowest_corner_nonnegative hn
  have h := row_antitone (n := n) (diagonalLevel n) (s := s-n-1) (t := t-n-1)
    (by omega) (by omega) (by omega)
  unfold erosionLeft
  omega

private theorem width_gap_int {n : ℕ} (hn : 7 ≤ n) :
    2 * ((corner n : ℤ) + n) + (9 * (n : ℤ) - 4) ≤ width n := by
  have hn' : 4 ≤ 9*n := by omega
  exact_mod_cast midpoint_gap hn

/-- Both corner rows exist, and the neighboring erosion interval has an integer point. -/
theorem erosion_midpoint_bound {n : ℕ} (hn : 7 ≤ n) {y j : ℤ}
    (hy : sectorStart n ≤ y) (hym : 2*y ≤ width n)
    (hjl : y - n ≤ j) (hju : j ≤ y + n) :
    0 ≤ j - n - 1 ∧ j + n + 1 ≤ width n ∧
    2 * erosionLeft n (fold n j) ≤ width n := by
  obtain ⟨hfl, _, hfm⟩ := folded_row_bounds hym hjl hju
  have hC := erosion_antitone hn (s := sectorStart n - n) (t := fold n j)
    le_rfl (by omega) hfm
  have hmax := (maximum_erosion_candidates hn).1
  have h0 := sector_lowest_corner_nonnegative hn
  have hW := width_gap_int hn
  unfold diagonalFloor diagonalLevel at hmax
  have hY : sectorStart n = (corner n : ℤ) + ((n : ℤ) + 1) / 2 := rfl
  omega

/-- Exact universal width threshold for the unclipped separation estimate. -/
theorem full_separation_threshold {n : ℕ} (hn : 7 ≤ n) (w : ℤ) :
    (∀ y j : ℤ, sectorStart n ≤ y → 2*y ≤ width n →
      y - n ≤ j → j ≤ y + n →
      (erosionLeft n y - 1) + n + erosionLeft n (fold n j) ≤ w) ↔
    2 * diagonalFloor n + 6 * (n : ℤ) + 6 ≤ w := by
  have hW := width_gap_int hn
  have hY : 2 * sectorStart n ≤ width n := by unfold sectorStart; omega
  obtain ⟨hmax, hstart⟩ := maximum_erosion_candidates hn
  constructor
  · intro h
    have hh := h (sectorStart n) (sectorStart n - n) le_rfl hY le_rfl (by omega)
    have hf : fold n (sectorStart n - n) = sectorStart n - n :=
      min_eq_left (by omega)
    rw [hf, hmax, hstart] at hh
    omega
  · intro hw y j hy hym hjl hju
    obtain ⟨hfl, _, hfm⟩ := folded_row_bounds hym hjl hju
    have hC := erosion_antitone hn (s := sectorStart n - n) (t := fold n j)
      le_rfl (by omega) hfm
    have hB := erosion_antitone hn (s := sectorStart n) (t := y) (by omega) hy hym
    omega

theorem full_separation {n : ℕ} (hn : 7 ≤ n) {y j : ℤ}
    (hy : sectorStart n ≤ y) (hym : 2*y ≤ width n)
    (hjl : y - n ≤ j) (hju : j ≤ y + n) :
    (erosionLeft n y - 1) + n + erosionLeft n (fold n j) ≤ width n := by
  have hW := width_gap_int hn
  apply (full_separation_threshold hn (width n)).2 _ y j hy hym hjl hju
  unfold diagonalFloor diagonalLevel sectorStart
  omega

private theorem row_at_fold {n : ℕ} (h y : ℤ) (hy : 0 ≤ y) (hy' : y ≤ width n) :
    row n h (fold n y) = row n h y := by
  unfold fold
  by_cases hh : y ≤ (width n : ℤ) - y
  · rw [min_eq_left hh]
  · rw [min_eq_right (by omega)]
    exact row_reflect h y hy hy'

/-- The erosion candidate is the greater left bound of the two corner rows. -/
theorem erosion_candidate_eq_corner_max {n : ℕ} {j : ℤ}
    (hlo : 0 ≤ j - (n : ℤ) - 1) (hhi : j + (n : ℤ) + 1 ≤ width n) :
    erosionLeft n (fold n j) =
      max (row n (diagonalLevel n) (j-n-1)) (row n (diagonalLevel n) (j+n+1)) + n + 1 := by
  have hl : fold n j - (n : ℤ) - 1 ≤ fold n (j-n-1) := by
    unfold fold
    have ha := min_le_left j ((width n : ℤ) - j)
    have hb := min_le_right j ((width n : ℤ) - j)
    exact le_min (by omega) (by omega)
  have hu : fold n j - (n : ℤ) - 1 ≤ fold n (j+n+1) := by
    unfold fold
    have ha := min_le_left j ((width n : ℤ) - j)
    have hb := min_le_right j ((width n : ℤ) - j)
    exact le_min (by omega) (by omega)
  have h₀ : 0 ≤ fold n j - (n : ℤ) - 1 := by
    have hh : (n : ℤ) + 1 ≤ fold n j := le_min (by omega) (by omega)
    omega
  have hh (y : ℤ) : 2 * fold n y ≤ width n := by
    have ha := min_le_left y ((width n : ℤ) - y)
    have hb := min_le_right y ((width n : ℤ) - y)
    unfold fold
    omega
  simp only [erosionLeft]
  congr 2
  rw [← row_at_fold _ (j-n-1) hlo (by omega), ← row_at_fold _ (j+n+1) (by omega) hhi]
  have hl' := row_antitone (diagonalLevel n) h₀ hl (hh _)
  have hu' := row_antitone (diagonalLevel n) h₀ hu (hh _)
  apply le_antisymm _ (max_le hl' hu')
  by_cases hj : j ≤ (width n : ℤ) - j
  · have he : fold n (j-n-1) = fold n j - n - 1 := by
      unfold fold
      rw [min_eq_left hj, min_eq_left (by omega)]
    rw [he]
    exact le_max_left _ _
  · have he : fold n (j+n+1) = fold n j - n - 1 := by
      unfold fold
      rw [min_eq_right (by omega : (width n : ℤ)-j ≤ j), min_eq_right (by omega)]
      omega
    rw [he]
    exact le_max_right _ _

end MehrdadFacets
