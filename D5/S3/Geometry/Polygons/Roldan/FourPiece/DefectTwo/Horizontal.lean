/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Horizontal
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Pell necessity for horizontal isolation in the cap complement. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LargeReduction
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CentralChord

/-! Pell necessity for horizontal isolation in the cap complement. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
open D5.S3.Geometry.Polygons.Roldan.Classification
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem congruent_symm)
open Set

open private cut_lower_limit cut_upper_limit from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LargeReduction

set_option linter.unusedSimpArgs false

private theorem upper_strip_count {n k t : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n)
    (ht : -n ≤ t) (htk : t ≤ k) :
    (⟨-n,n,t,k,-n,n⟩ : Bounds).area = 4*n*k-k^2-4*n*t+(if 0 ≤ t then t^2 else -t^2) := by
  rw [bounds_area_prefix _ (by dsimp; omega) htk (by dsimp; omega)]
  by_cases h : 0 ≤ t <;>
    dsimp [rectanglePrefix,cornerArea] <;>
    simp (discharger := omega) only [max_eq_left, max_eq_right, h, ite_false, ite_true,
      zero_pow (by decide : (2:ℕ) ≠ 0)] <;> ring

private theorem central_of_strip {n k : ℤ} {p : Pieces4} {j : Fin 4} (hn : 0 < n) (hk : 0 ≤ k)
    (hp : Partitions n p)
    (hj : piece p j = (capComplement n k).region ∩ Axis.upper .y 0) :
    ChordInNetwork n p .y 0 := by
  intro z hz
  have zj : z ∈ piece p j := by
    rw [hj]
    obtain ⟨hx,hy,hs⟩ := hz.1
    have ez : z.2 = ((0 : ℤ) : ℝ) := hz.2
    have hk' : ((0 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact ⟨⟨hx,⟨hy.1,ez.le.trans hk'⟩,hs⟩,ez.ge⟩
  obtain ⟨w,hwh,hws⟩ := sideBounds_nonempty (by omega : -n < 0) hn false
  let V := ⋃ i : {i : Fin 4 // i ≠ j}, piece p i
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun i => closed_real (p i))
  have zV : z ∈ V := by
    apply close_openSegment hV (z := w)
    intro u hu
    have hh := (hex n).convex.openSegment_subset hwh hz.1 hu
    have hb := openSegment_side hws (show z ∈ side .y 0 false from hz.2.le) hu
    rw [← hp.realization_cover hn] at hh
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    refine Set.mem_iUnion.mpr ⟨⟨i,?_⟩,hi⟩
    intro e
    subst i
    rw [hj] at hi
    exact Set.disjoint_left.mp (strictSide_excludes .y 0 false) hb hi.2
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp zV
  exact ⟨j,i,i.property.symm,zj,hi⟩

/-- A horizontal isolating cut in the cap complement gives a central
chord or a congruent second cap. -/
theorem Partitions.pell_of_horizontal_isolating_cut {n k t : ℤ} {p : Pieces4} {i j : Fin 4}
    (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) (ht : -n ≤ t) (htk : t ≤ k)
    (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2) (hij : i ≠ j)
    (hcap : piece p i = (top n (n-k)).region) (u : Bool)
    (hj : piece p j = (capComplement n k).region ∩ (if u then Axis.upper else Axis.lower) .y t) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  have hi := (area_of_region hcap).trans (top_cap_area hk.le hkn.le)
  have di := abs_le.mp (hp.area_mean_bound i)
  have dj := abs_le.mp (hp.area_mean_bound j)
  rw [hd] at di dj
  cases u
  · change piece p j = (capComplement n k).region ∩ Axis.lower .y t at hj
    have re : piece p j = (hex n).region ∩ Axis.lower .y t := by
      rw [hj, capComplement_region hkn.le]
      ext z
      refine ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨⟨hz.1,?_⟩,hz.2⟩⟩
      change z.2 ≤ (k : ℝ)
      exact (show z.2 ≤ (t : ℝ) from hz.2).trans (by exact_mod_cast htk)
    have hneg : t < 0 := by
      by_contra! hc
      have hh := lower_half_area_ge (by omega : 0 < n) hc re
      have hn2 := sq_nonneg (n-3)
      nlinarith only [dj.2,hh,hn2,hn]
    have hm := mapped_piece Symmetry.negate p j
    rw [re, Set.image_inter Symmetry.negate.plane.injective,
      image_eq_of_mem _ (Symmetry.negate.mem_hex n)] at hm
    have hm' : piece (D5.S3.Geometry.Polygons.Roldan.FourPiece.mapped .negate p) j = (top n (n-(-t))).region := by
      rw [hm, show Symmetry.negate.plane '' Axis.lower .y t = Axis.upper .y (-t) from
        image_eq_of_mem _ (Symmetry.negate.mem_half .y t false)]
      exact upper_cap_region (by omega)
    have hj' := (area_of_region hm').trans (top_cap_area (by omega) (by omega))
    rw [mapped_area] at hj'
    have d₁ := area_le_area_add_defect p i j
    have d₂ := area_le_area_add_defect p j i
    rw [hi,hj',hd] at d₁ d₂
    have eq : k = -t := by
      rcases lt_trichotomy k (-t) with h | h | h
      · have hmul := mul_nonneg (show 0 ≤ -t-k-1 by omega) (show 0 ≤ 4*n-k+t by omega)
        nlinarith only [d₁,hmul,ht,hkn,hn]
      · exact h
      · have hmul := mul_nonneg (show 0 ≤ k+t-1 by omega) (show 0 ≤ 4*n-k+t by omega)
        nlinarith only [d₂,hmul,ht,hkn,hn]
    rw [← eq] at hm'
    have he := hcap.trans hm'.symm
    have hg : Congruent (piece p i) (piece p j) := he ▸ congruent_symm (piece_congruent_mapped .negate p j)
    exact (hnc hij hg).elim
  · change piece p j = (capComplement n k).region ∩ Axis.upper .y t at hj
    have hre : piece p j = (⟨-n,n,t,k,-n,n⟩ : Bounds).region := by
      rw [hj]
      ext z
      have ht' : -(n:ℝ) ≤ t := by exact_mod_cast ht
      constructor
      · rintro ⟨⟨hx,hy,hs⟩,hl⟩
        exact ⟨hx,⟨hl,hy.2⟩,hs⟩
      · rintro ⟨hx,hy,hs⟩
        exact ⟨⟨hx,⟨by simpa [capComplement,hex] using ht'.trans hy.1,hy.2⟩,hs⟩,hy.1⟩
    have hJ := (area_of_region hre).trans (upper_strip_count hk.le hkn.le ht htk)
    have hzero : t = 0 := by
      rcases lt_trichotomy t 0 with h | h | h
      · rw [ite_eq_right (by omega)] at hJ
        have hmul := mul_nonneg (show 0 ≤ -t-1 by omega) (show 0 ≤ 4*n+t by omega)
        nlinarith only [hi,hJ,di.1,di.2,dj.1,dj.2,hmul,hn,ht]
      · exact h
      · rw [ite_eq_left h.le] at hJ
        have hmul := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ 4*n-t by omega)
        nlinarith only [hi,hJ,di.1,di.2,dj.1,dj.2,hmul,hn,htk,hkn]
    subst t
    exact hp.pell_of_horizontal_central_chord hn hnc hd (central_of_strip (by omega) hk.le hp hj)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
