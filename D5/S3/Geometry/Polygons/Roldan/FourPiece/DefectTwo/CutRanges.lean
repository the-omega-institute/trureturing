/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutRanges
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Transverse two-cut configurations in the complement of a cap. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CutExclusions

/-! Transverse two-cut configurations in the complement of a cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
open private left_region remainder_y_region remainder_sum_region from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CutExclusions

set_option maxHeartbeats 2000000

private theorem left_mono {n k k' t t' : ℤ} (hk : k ≤ k') (ht : t ≤ t') :
    (left n (n-k) t).area ≤ (left n (n-k') t').area := by
  apply bounds_area_mono <;> dsimp [left,hex] <;> omega

private theorem left_scale {n k t : ℤ} (hk : 0 ≤ k) (ht : -n ≤ t) (hn : 0 ≤ n) :
    (left (6300*n) (6300*n-6300*k) (6300*t)).area =
      39690000*(left n (n-k) t).area := by
  have e : left (6300*n) (6300*n-6300*k) (6300*t) = scaleBounds 6300 (left n (n-k) t) := by
    simp [left,hex,scaleBounds,mul_neg]
  rw [e, bounds_area_scale (by decide) ht (by dsimp [left,hex]; omega)
    (by dsimp [left,hex]; omega)]
  norm_num

theorem left_cut_width {n k t : ℤ} (hn : 10 ≤ n) (hk : -n ≤ t)
    (hk' : 41*n < 100*k ∧ 100*k < 43*n)
    (harea : -3 ≤ 2*(left n (n-k) t).area - 3*n^2 ∧
      2*(left n (n-k) t).area - 3*n^2 ≤ 3) :
    10*n < 9*(n-t) ∧ 7*(n-t) < 8*n := by
  have hN : 100 ≤ n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-10 by omega) (show 0 ≤ n+10 by omega)]
  have hscale := left_scale (show 0 ≤ k by omega) hk (show 0 ≤ n by omega)
  constructor
  · by_contra! h
    have hh := left_mono (n := 6300*n) (k := 2583*n) (k' := 6300*k)
      (t := -700*n) (t' := 6300*t) (by omega) (by omega)
    rw [hscale, left_isolating_area (n := 6300*n) (k := 2583*n) (t := -700*n)
      (by omega) (by omega) (by omega) (by omega)] at hh
    nlinarith only [hh,harea.2,hN]
  · by_contra! h
    have hh := left_mono (n := 6300*n) (k := 6300*k) (k' := 2709*n)
      (t := 6300*t) (t' := -900*n) (by omega) (by omega)
    rw [hscale, left_isolating_area (n := 6300*n) (k := 2709*n) (t := -900*n)
      (by omega) (by omega) (by omega) (by omega)] at hh
    nlinarith only [hh,harea.1,hN]

private theorem remainder_y_range {n t h : ℤ} (hn : 10 ≤ n)
    (hw : 10*n < 9*(n-t) ∧ 7*(n-t) < 8*n)
    (ha : -3 ≤ 2*(⟨t,n,-n,h,-n,n⟩ : Bounds).area - 3*n^2 ∧
      2*(⟨t,n,-n,h,-n,n⟩ : Bounds).area - 3*n^2 ≤ 3) :
    -n-t ≤ h ∧ h ≤ 0 := by
  have hN : 100 ≤ n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-10 by omega) (show 0 ≤ n+10 by omega)]
  have ht2 := mul_nonneg (show 0 ≤ n+7*t by omega) (show 0 ≤ n-7*t by omega)
  have hnt := mul_nonneg (show 0 ≤ n+7*t by omega) (show 0 ≤ n by omega)
  have htn := mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ n by omega)
  have mono {h h' : ℤ} (hle : h ≤ h') :
        (⟨t,n,-n,h,-n,n⟩ : Bounds).area ≤ (⟨t,n,-n,h',-n,n⟩ : Bounds).area := by
    apply bounds_area_mono <;> dsimp <;> omega
  constructor
  · by_contra! ht
    have h := mono ht.le
    rw [remainder_y_lower_area (n := n) (t := t) (h := -n-t)
      (by omega) (by omega) le_rfl (by omega)] at h
    nlinarith only [h,ha.1,hN,ht2,hnt]
  · by_contra! ht
    have h := mono ht.le
    rw [remainder_y_lower_area (n := n) (t := t) (h := 0)
      (by omega) (by omega) (by omega) le_rfl] at h
    nlinarith only [h,ha.2,hN,ht2,htn]

private theorem remainder_sum_range {n k t h : ℤ} (hn : 10 ≤ n)
    (hw : 10*n < 9*(n-t) ∧ 7*(n-t) < 8*n)
    (hk : 41*n < 100*k ∧ 100*k < 43*n)
    (ha : -3 ≤ 2*(⟨t,n,-n,k,-n,h⟩ : Bounds).area - 3*n^2 ∧
      2*(⟨t,n,-n,k,-n,h⟩ : Bounds).area - 3*n^2 ≤ 3) :
    0 ≤ h ∧ h ≤ t+k := by
  have hN : 100 ≤ n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-10 by omega) (show 0 ≤ n+10 by omega)]
  have hnt := mul_nonneg (show 0 ≤ n+7*t by omega) (show 0 ≤ n by omega)
  have hnt' := mul_nonneg (show 0 ≤ -n-9*t by omega) (show 0 ≤ n by omega)
  have hnk := mul_nonneg (show 0 ≤ 100*k-41*n by omega) (show 0 ≤ n by omega)
  have hmul := mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ t+k by omega)
  have mono {h h' : ℤ} (hle : h ≤ h') :
        (⟨t,n,-n,k,-n,h⟩ : Bounds).area ≤ (⟨t,n,-n,k,-n,h'⟩ : Bounds).area := by
    apply bounds_area_mono <;> dsimp <;> omega
  constructor
  · by_contra! ht
    have h := mono ht.le
    rw [remainder_sum_lower_area (n := n) (k := k) (t := t) (h := 0)
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)] at h
    nlinarith only [h,ha.1,hN,hnt]
  · by_contra! ht
    have h := mono ht.le
    rw [remainder_sum_lower_area (n := n) (k := k) (t := t) (h := t+k)
      (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl] at h
    nlinarith only [h,ha.2,hN,hnt',hnk,hmul]

/-- Left transverse isolation followed by a horizontal or diagonal second
cut forces the Pell condition on side at least 1425. The parameter ranges
for the area polynomials follow from the actual near-equal cell counts. -/
theorem Partitions.pell_of_left_isolating_twoCuts {n k t h : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 1425 ≤ n) (hk : 0 < k) (hkn : k < n) (ht : -n ≤ t ∧ t ≤ n)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (σ : Equiv.Perm (Fin 3))
    (hleft : piece p (i.succAbove (σ 0)) = (capComplement n k).region ∩ Axis.lower .x t)
    (hlower :
      (h ≤ k ∧ piece p (i.succAbove (σ 1)) =
        (capComplement n k).region ∩ Axis.upper .x t ∩ Axis.lower .y h) ∨
      (h ≤ n ∧ piece p (i.succAbove (σ 1)) =
        (capComplement n k).region ∩ Axis.upper .x t ∩ Axis.lower .sum h)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hp.cap_discrepancy_cases (by omega) hd hk hkn hcap with hh | hpell
  · have hkb := near_cap_level (by omega) hk.le hkn.le (by rcases hh with h' | h' | h' <;> omega)
    have near {j : Fin 4} {B : Bounds} (hB : piece p j = B.region) :
        -3 ≤ 2*B.area-3*n^2 ∧ 2*B.area-3*n^2 ≤ 3 := by
      have he := abs_le.mp (hp.area_mean_bound j)
      rw [hd,area_of_region hB] at he
      omega
    have hw := left_cut_width (by omega) ht.1 hkb (near (hleft.trans (left_region ht.2)))
    refine hp.pell_of_left_isolating_cut (h := h) (by omega) hk hkn ht.1 ⟨by omega,hw.1,hw.2⟩
      hd hcap σ hleft ?_
    rcases hlower with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have hr := remainder_y_range (by omega) hw (near (h₂.trans (remainder_y_region h₁ ht.1)))
      exact Or.inl ⟨hr.1,hr.2,h₂⟩
    · have hr := remainder_sum_range (by omega) hw hkb (near (h₂.trans (remainder_sum_region h₁ ht.1)))
      exact Or.inr ⟨hr.1,hr.2,h₂⟩
  · exact hpell

end D5.S3.Geometry.Polygons.Roldan.FourPiece
