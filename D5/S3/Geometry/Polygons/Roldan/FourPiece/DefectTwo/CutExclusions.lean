/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutExclusions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Arithmetic exclusions for cuts in the complement of a cap. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.YExclusion

/-! Arithmetic exclusions for cuts in the complement of a cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry)

open private rest_sum complement_region from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.YExclusion
open private dev_parity from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CapArithmetic

private theorem right_region {n k t : ℤ} (ht : -n ≤ t) :
    (capComplement n k).region ∩ Axis.upper .x t = (right n (n-k) t).region := by
  have ht' : -(n : ℝ) ≤ t := by exact_mod_cast ht
  ext z
  simp only [capComplement, hex, Bounds.region, between, right, Axis.upper, Axis.coord,
    Set.mem_inter_iff, Set.mem_ofPred_eq, sub_sub_cancel, Int.cast_neg]
  constructor
  · rintro ⟨⟨hx,hy,hs⟩,h⟩
    exact ⟨⟨h,hx.2⟩,hy,hs⟩
  · rintro ⟨hx,hy,hs⟩
    exact ⟨⟨⟨ht'.trans hx.1,hx.2⟩,hy,hs⟩,hx.1⟩

private theorem left_region {n k t : ℤ} (ht : t ≤ n) :
    (capComplement n k).region ∩ Axis.lower .x t = (left n (n-k) t).region := by
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
  ext z
  simp only [capComplement, hex, Bounds.region, between, left, Axis.lower, Axis.coord,
    Set.mem_inter_iff, Set.mem_ofPred_eq, sub_sub_cancel, Int.cast_neg]
  constructor
  · rintro ⟨⟨hx,hy,hs⟩,h⟩
    exact ⟨⟨hx.1,h⟩,hy,hs⟩
  · rintro ⟨hx,hy,hs⟩
    exact ⟨⟨⟨hx.1,hx.2.trans ht'⟩,hy,hs⟩,hx.2⟩

/-- Large right-isolating transverse cuts force the positive Pell condition,
with the cut parameter range deduced from the actual area bound. -/
theorem Partitions.pell_of_right_isolating_cut {n k t : ℤ} {p : Pieces4} {i j : Fin 4}
    (hn : 8 ≤ n) (hk : 0 < k) (hkn : k < n) (hlarge : 54 < n+k)
    (ht : -n ≤ t)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (hcut : piece p j = (capComplement n k).region ∩ Axis.upper .x t) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hp.cap_discrepancy_cases (by omega) hd hk hkn hcap with h | hPell
  · exfalso
    have hkn' := near_cap_level hn hk.le hkn.le (by rcases h with hh | hh | hh <;> omega)
    have ha := area_of_region (hcut.trans (right_region ht))
    have he := abs_le.mp (hp.area_mean_bound j)
    rw [hd,ha] at he
    have hm {a b : ℤ} (hab : a ≤ b) :
        (right n (n-k) b).area ≤ (right n (n-k) a).area := by
      apply bounds_area_mono <;> dsimp [right,hex] <;> omega
    have hN : 64 ≤ n^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ n+8 by omega)]
    have h₀ : 0 ≤ t := by
      by_contra! ht0
      have hh := hm ht0.le
      rw [right_isolating_area (n := n) (k := k) (t := 0) hk.le hkn.le le_rfl (by omega)] at hh
      have hmul := mul_nonneg hk.le (show 0 ≤ 2*n-k by omega)
      nlinarith only [hh,he.2,hmul,hN]
    have h₁ : t ≤ n-k := by
      by_contra! htm
      have hh := hm htm.le
      rw [right_isolating_area (n := n) (k := k) (t := n-k) hk.le hkn.le (by omega) le_rfl] at hh
      have hmul := mul_nonneg (show 0 ≤ n-2*k by omega) (show 0 ≤ 3*n+2*k by omega)
      nlinarith only [hh,he.1,hmul,hN]
    have eq := right_isolating_area hk.le hkn.le h₀ h₁
    exact no_right_isolating_areas (t := t) hlarge h
      (by omega : -3 ≤ 2*(right n (n-k) t).area-3*n^2 ∧
        2*(right n (n-k) t).area-3*n^2 ≤ 3) rfl
      (by rw [eq])
  · exact hPell

private theorem remainder_y_region {n k t h : ℤ} (hk : h ≤ k) (ht : -n ≤ t) :
    (capComplement n k).region ∩ Axis.upper .x t ∩ Axis.lower .y h =
      (⟨t,n,-n,h,-n,n⟩ : Bounds).region := by
  have hk' : (h : ℝ) ≤ k := by exact_mod_cast hk
  have ht' : -(n : ℝ) ≤ t := by exact_mod_cast ht
  ext z
  simp only [capComplement, hex, Bounds.region, between, Axis.upper, Axis.lower, Axis.coord,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_neg]
  constructor
  · rintro ⟨⟨⟨hx,hy,hs⟩,hx'⟩,hy'⟩
    exact ⟨⟨hx',hx.2⟩,⟨hy.1,hy'⟩,hs⟩
  · rintro ⟨hx,hy,hs⟩
    exact ⟨⟨⟨⟨ht'.trans hx.1,hx.2⟩,⟨hy.1,hy.2.trans hk'⟩,hs⟩,hx.1⟩,hy.2⟩

private theorem remainder_sum_region {n k t h : ℤ} (hh : h ≤ n) (ht : -n ≤ t) :
    (capComplement n k).region ∩ Axis.upper .x t ∩ Axis.lower .sum h =
      (⟨t,n,-n,k,-n,h⟩ : Bounds).region := by
  have hh' : (h : ℝ) ≤ n := by exact_mod_cast hh
  have ht' : -(n : ℝ) ≤ t := by exact_mod_cast ht
  ext z
  simp only [capComplement, hex, Bounds.region, between, Axis.upper, Axis.lower, Axis.coord,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_neg]
  constructor
  · rintro ⟨⟨⟨hx,hy,hs⟩,hx'⟩,hs'⟩
    exact ⟨⟨hx',hx.2⟩,hy,hs.1,hs'⟩
  · rintro ⟨hx,hy,hs⟩
    exact ⟨⟨⟨⟨ht'.trans hx.1,hx.2⟩,hy,hs.1,hs.2.trans hh'⟩,hx.1⟩,hs.2⟩

/-- Actual left-isolating transverse geometry in the stated area-formula
ranges determines the positive Pell condition. The arithmetic bound
is on the remainder width n−t. -/
theorem Partitions.pell_of_left_isolating_cut {n k t h : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 2 ≤ n) (hk : 0 < k) (hkn : k < n) (ht : -n ≤ t)
    (hwidth : 1424 < n-t ∧ 10*n < 9*(n-t) ∧ 7*(n-t) < 8*n)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (σ : Equiv.Perm (Fin 3))
    (hleft : piece p (i.succAbove (σ 0)) = (capComplement n k).region ∩ Axis.lower .x t)
    (hlower :
      (-n-t ≤ h ∧ h ≤ 0 ∧ piece p (i.succAbove (σ 1)) =
        (capComplement n k).region ∩ Axis.upper .x t ∩ Axis.lower .y h) ∨
      (0 ≤ h ∧ h ≤ t+k ∧ piece p (i.succAbove (σ 1)) =
        (capComplement n k).region ∩ Axis.upper .x t ∩ Axis.lower .sum h)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hp.cap_discrepancy_cases hn hd hk hkn hcap with hh | hPell
  · exfalso
    have ht₀ : t ≤ 0 := by omega
    let d := 3*n^2-8*n*k+2*k^2
    let dev := fun j : Fin 4 => 2*area p j-3*n^2
    let j := i.succAbove (σ 0)
    let r := i.succAbove (σ 1)
    let o := i.succAbove (σ 2)
    have ai := (area_of_region hcap).trans (top_cap_area hk.le hkn.le)
    have hdc : d = dev i := by dsimp [d,dev]; rw [ai]; ring
    have aj := (area_of_region (hleft.trans (left_region (by omega)))).trans
      (left_isolating_area hk.le hkn.le ht ht₀)
    have hR : n-t ∣ dev r + 5*n^2 := by
      rcases hlower with ⟨h₁,h₂,hre⟩ | ⟨h₁,h₂,hre⟩
      · have ae := (area_of_region (hre.trans (remainder_y_region (by omega) ht))).trans
          (remainder_y_lower_area ht ht₀ h₁ h₂)
        change area p r = _ at ae
        refine ⟨4*(h+n)+2*(n+t), ?_⟩
        dsimp [dev]; rw [ae]; ring
      · have ae := (area_of_region (hre.trans (remainder_sum_region (by omega) ht))).trans
          (remainder_sum_lower_area hk.le hkn.le ht ht₀ h₁ h₂)
        change area p r = _ at ae
        refine ⟨4*(h+n), ?_⟩
        dsimp [dev]; rw [ae]; ring
    have hbd (a : Fin 4) : -3 ≤ dev a ∧ dev a ≤ 3 := by
      have h := abs_le.mp (hp.area_mean_bound a)
      rw [hd] at h
      dsimp [dev]
      omega
    have par (a : Fin 4) : dev a % 2 = d % 2 := by
      rw [hdc]
      exact (dev_parity n _).trans (dev_parity n _).symm
    have close (a : Fin 4) : dev a ≤ d+4 ∧ d ≤ dev a+4 := by
      have h₁ := area_le_area_add_defect p a i
      have h₂ := area_le_area_add_defect p i a
      rw [hdc]
      dsimp [dev]
      omega
    have ha := rest_sum (i := i) (show 0 ≤ n by omega) hp σ
    change area p i + area p j + area p r + area p o = _ at ha
    have hsum : d + dev j + dev r + dev o = 0 := by rw [hdc]; dsimp [dev]; omega
    change area p j = _ at aj
    exact no_left_isolating_areas (k := k) (d := d) (l := dev j) (r := dev r)
      (o := dev o) (show 0 < n by omega) hh (hbd j) (hbd r) (hbd o) ⟨par j,par r,par o⟩
      hsum ⟨(close j).1,(close j).2,(close r).1,(close r).2,(close o).1,(close o).2⟩
      rfl (by dsimp [dev]; rw [aj]) hR hwidth.1 hwidth.2.1 hwidth.2.2
  · exact hPell

/-- All remaining non-Pell possibilities on side at least eight occur in
the two-chord subdivision of an actual cap complement. -/
theorem Partitions.pell_or_twoChord_cap_complement {n : ℤ} {p : Pieces4}
    (hn : 8 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2) :
    (∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1) ∨
    ∃ (i : Fin 4) (k : ℤ) (g : List Symmetry), 0 < k ∧ k < n ∧
      let q := oriented p g
      piece q i = (top n (n-k)).region ∧
      (3*n^2-8*n*k+2*k^2 = -3 ∨ 3*n^2-8*n*k+2*k^2 = -2 ∨
        3*n^2-8*n*k+2*k^2 = 3) ∧
      ThreeBounds.TwoChordForm (capComplement n k) (complementPieces q i) := by
  rcases hp.pell_or_classified_cap_complement (by omega) hnc hd with h | ⟨i,k,g,hk,hkn,hcap,hD,hT|hY⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,k,g,hk,hkn,hcap,hD,hT⟩
  · exact Or.inl ((oriented_partitions hp g).pell_of_y_cap_complement hn hk hkn
      ((oriented_defect p g).trans hd) hcap hY)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
