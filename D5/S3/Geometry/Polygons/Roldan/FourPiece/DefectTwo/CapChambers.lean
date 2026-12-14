/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CapChambers
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Area formulas and bounds for cuts across a truncated hexagon. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.OffCenter
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.BoundsArea

/-! Area formulas and bounds for cuts across a truncated hexagon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces
open D5.S3.Geometry.Polygons.Roldan.Classification
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry)

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def yLeft (n k u v : ℤ) : Bounds := ⟨-n,u,-n,k,-n,u+v⟩
def yRight (n u v : ℤ) : Bounds := ⟨u,n,-n,v,-n,n⟩

theorem yLeft_area {n k u v : ℤ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hv : -n ≤ v) (hv' : v ≤ 0) (hq : -n ≤ u+v-k) (hq' : u+v ≤ 0) :
    (yLeft n k u v).area = n^2+2*u*(n+k)+2*n*k-(v-k)^2 := by
  rw [bounds_area_prefix _ (by dsimp [yLeft]; omega)
    (by dsimp [yLeft]; omega) (by dsimp [yLeft]; omega)]
  dsimp [yLeft, rectanglePrefix, cornerArea]
  simp (discharger := omega) only [max_eq_left, max_eq_right, zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

theorem yRight_area {n u v : ℤ} (hu : 0 ≤ u) (hun : u ≤ n)
    (hv : -n ≤ v) (hv' : v ≤ 0) :
    (yRight n u v).area = 2*(n-u)*(n+v) := by
  rw [bounds_area_prefix _ (by dsimp [yRight]; omega)
    (by dsimp [yRight]; omega) (by dsimp [yRight]; omega)]
  dsimp [yRight, rectanglePrefix, cornerArea]
  simp (discharger := omega) only [max_eq_left, max_eq_right, zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

theorem right_isolating_area {n k t : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (ht : 0 ≤ t) (ht' : t ≤ n-k) :
    (right n (n-k) t).area = 2*n^2+2*n*k-k^2-2*(n+k)*t := by
  rw [bounds_area_prefix _ (by dsimp [right, hex]; omega)
    (by dsimp [right, hex]; omega) (by dsimp [right, hex]; omega)]
  dsimp [right, hex, rectanglePrefix, cornerArea]
  simp (discharger := omega) only [max_eq_left, max_eq_right, zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

theorem left_isolating_area {n k t : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (ht : -n ≤ t) (ht' : t ≤ 0) :
    (left n (n-k) t).area = (n+t)^2+2*k*(n+t) := by
  rw [bounds_area_prefix _ (by dsimp [left, hex]; omega)
    (by dsimp [left, hex]; omega) (by dsimp [left, hex]; omega)]
  dsimp [left, hex, rectanglePrefix, cornerArea]
  simp (discharger := omega) only [max_eq_left, max_eq_right, zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

theorem remainder_y_lower_area {n t h : ℤ} (ht : -n ≤ t) (ht' : t ≤ 0)
    (hh : -n-t ≤ h) (hh' : h ≤ 0) :
    (⟨t,n,-n,h,-n,n⟩ : Bounds).area = 2*(n-t)*(h+n)-t^2 := by
  rw [bounds_area_prefix _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
  dsimp [rectanglePrefix, cornerArea]
  simp (discharger := omega) only [max_eq_left, max_eq_right, zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

theorem remainder_sum_lower_area {n k t h : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (ht : -n ≤ t) (ht' : t ≤ 0) (hh : 0 ≤ h) (hh' : h ≤ t+k) :
    (⟨t,n,-n,k,-n,h⟩ : Bounds).area = 2*(n-t)*(h+n)-n^2 := by
  rw [bounds_area_prefix _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
  dsimp [rectanglePrefix, cornerArea]
  simp (discharger := omega) only [max_eq_left, max_eq_right, zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

theorem bounds_area_mono {B D : Bounds}
    (hx : D.xlo ≤ B.xlo ∧ B.xhi ≤ D.xhi) (hy : D.ylo ≤ B.ylo ∧ B.yhi ≤ D.yhi)
    (hs : D.slo ≤ B.slo ∧ B.shi ≤ D.shi) : B.area ≤ D.area := by
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card
  intro c hc
  rw [Bounds.mem_cells] at hc ⊢
  exact ⟨hx.1.trans hc.1,hc.2.1.trans hx.2,hy.1.trans hc.2.2.1,
    hc.2.2.2.1.trans hy.2,hs.1.trans hc.2.2.2.2.1,hc.2.2.2.2.2.trans hs.2⟩

def scaleBounds (s : ℤ) (B : Bounds) : Bounds :=
  ⟨s*B.xlo,s*B.xhi,s*B.ylo,s*B.yhi,s*B.slo,s*B.shi⟩

theorem bounds_area_scale {B : Bounds} {s : ℤ} (hs : 0 ≤ s)
    (hx : B.xlo ≤ B.xhi) (hy : B.ylo ≤ B.yhi) (hz : B.slo ≤ B.shi) :
    (scaleBounds s B).area = s^2*B.area := by
  rw [bounds_area_prefix _ (mul_le_mul_of_nonneg_left hx hs)
    (mul_le_mul_of_nonneg_left hy hs) (mul_le_mul_of_nonneg_left hz hs),
    bounds_area_prefix _ hx hy hz]
  have square (q : ℤ) : cornerArea (s*q) = s^2*cornerArea q := by
    rcases le_total q 0 with h | h
    · rw [cornerArea, cornerArea, max_eq_left h,
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs h)]
      ring
    · rw [cornerArea, cornerArea, max_eq_right h, max_eq_right (mul_nonneg hs h)]
      ring
  have step (x y z : ℤ) : s*x-s*y-s*z = s*(x-y-z) := by ring
  simp only [rectanglePrefix, scaleBounds, step, square]
  ring

theorem near_cap_level {n k : ℤ} (hn : 8 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hd : -3 ≤ 3*n^2-8*n*k+2*k^2 ∧ 3*n^2-8*n*k+2*k^2 ≤ 3) :
    41*n < 100*k ∧ 100*k < 43*n := by
  have hn2 : 64 ≤ n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ n+8 by omega)]
  constructor
  · by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 359*n-100*k by omega)
    nlinarith only [hd.2, hn2, hmul]
  · by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 357*n-100*k by omega)
    nlinarith only [hd.1, hn2, hmul]

private theorem yLeft_mono {n k k' u u' v v' : ℤ}
    (hk : k ≤ k') (hu : u ≤ u') (hv : v ≤ v') :
    (yLeft n k u v).area ≤ (yLeft n k' u' v').area := by
  apply bounds_area_mono <;> dsimp [yLeft] <;> omega

private theorem yRight_mono {n u u' v v' : ℤ}
    (hu : u' ≤ u) (hv : v ≤ v') :
    (yRight n u v).area ≤ (yRight n u' v').area := by
  apply bounds_area_mono <;> dsimp [yRight] <;> omega

private theorem yLeft_scale {n k u v : ℤ} (hu : -n ≤ u) (hk : -n ≤ k)
    (hq : -n ≤ u+v) :
    (yLeft (200*n) (200*k) (200*u) (200*v)).area =
      40000*(yLeft n k u v).area := by
  have eq : yLeft (200*n) (200*k) (200*u) (200*v) = scaleBounds 200 (yLeft n k u v) := by
    simp only [yLeft,scaleBounds,mul_neg,mul_add]
  rw [eq, bounds_area_scale (by decide) hu hk hq]
  norm_num

private theorem yRight_scale {n u v : ℤ} (hn : 0 ≤ n) (hu : u ≤ n) (hv : -n ≤ v) :
    (yRight (200*n) (200*u) (200*v)).area =
      40000*(yRight n u v).area := by
  have eq : yRight (200*n) (200*u) (200*v) = scaleBounds 200 (yRight n u v) := by
    simp only [yRight,scaleBounds,mul_neg]
  rw [eq, bounds_area_scale (by decide) hu hv (by dsimp [yRight]; omega)]
  norm_num

/-- Exact area comparisons force the class-A Y apex into one chamber. -/
theorem near_balanced_y_apex {n k u v : ℤ} (hn : 8 ≤ n)
    (hk : 41*n < 100*k ∧ 100*k < 43*n)
    (hu : -n ≤ u ∧ u ≤ n) (hv : -n ≤ v) (hq : -n ≤ u+v)
    (hL : -3 ≤ 2*(yLeft n k u v).area-3*n^2 ∧ 2*(yLeft n k u v).area-3*n^2 ≤ 3)
    (hR : -3 ≤ 2*(yRight n u v).area-3*n^2 ∧ 2*(yRight n u v).area-3*n^2 ≤ 3) :
    0 < u ∧ 10*u < n ∧ -3*n < 10*v ∧ 5*v < -n := by
  have hn2 : 64 ≤ n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ n+8 by omega)]
  have sL := yLeft_scale hu.1 (show -n ≤ k by omega) hq
  have sR := yRight_scale (show 0 ≤ n by omega) hu.2 hv
  have hu₀ : 0 < u := by
    by_contra! h
    rcases le_or_gt (200*v) (-45*n) with ht | ht
    · have hh := yLeft_mono (n := 200*n) (k := 200*k) (k' := 86*n)
        (u := 200*u) (u' := 0) (v := 200*v) (v' := -45*n) (by omega) (by omega) ht
      rw [sL, yLeft_area (n := 200*n) (k := 86*n) (u := 0) (v := -45*n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hh
      nlinarith only [hh,hL.1,hn2]
    · have hh := yRight_mono (n := 200*n) (u := 0) (u' := 200*u)
        (v := -45*n) (v' := 200*v) (by omega) ht.le
      rw [sR, yRight_area (n := 200*n) (u := 0) (v := -45*n) (by omega) (by omega) (by omega) (by omega)] at hh
      nlinarith only [hh,hR.2,hn2]
  have hu₁ : 10*u < n := by
    by_contra! h
    rcases le_or_gt (200*v) (-40*n) with ht | ht
    · have hh := yRight_mono (n := 200*n) (u := 200*u) (u' := 20*n)
        (v := 200*v) (v' := -40*n) (by omega) ht
      rw [sR, yRight_area (n := 200*n) (u := 20*n) (v := -40*n) (by omega) (by omega) (by omega) (by omega)] at hh
      nlinarith only [hh,hR.1,hn2]
    · have hh := yLeft_mono (n := 200*n) (k := 82*n) (k' := 200*k)
        (u := 20*n) (u' := 200*u) (v := -40*n) (v' := 200*v) (by omega) (by omega) ht.le
      rw [sL, yLeft_area (n := 200*n) (k := 82*n) (u := 20*n) (v := -40*n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hh
      nlinarith only [hh,hL.2,hn2]
  have hv₀ : -3*n < 10*v := by
    by_contra! h
    have hh := yRight_mono (n := 200*n) (u := 200*u) (u' := 0)
      (v := 200*v) (v' := -60*n) (by omega) (by omega)
    rw [sR, yRight_area (n := 200*n) (u := 0) (v := -60*n) (by omega) (by omega) (by omega) (by omega)] at hh
    nlinarith only [hh,hR.1,hn2]
  have hv₁ : 5*v < -n := by
    by_contra! h
    rcases le_or_gt (200*u) (8*n) with ht | ht
    · have hh := yRight_mono (n := 200*n) (u := 8*n) (u' := 200*u)
        (v := -40*n) (v' := 200*v) ht (by omega)
      rw [sR, yRight_area (n := 200*n) (u := 8*n) (v := -40*n) (by omega) (by omega) (by omega) (by omega)] at hh
      nlinarith only [hh,hR.2,hn2]
    · have hh := yLeft_mono (n := 200*n) (k := 82*n) (k' := 200*k)
        (u := 8*n) (u' := 200*u) (v := -40*n) (v' := 200*v) (by omega) ht.le (by omega)
      rw [sL, yLeft_area (n := 200*n) (k := 82*n) (u := 8*n) (v := -40*n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hh
      nlinarith only [hh,hL.2,hn2]
  exact ⟨hu₀,hu₁,hv₀,hv₁⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece
