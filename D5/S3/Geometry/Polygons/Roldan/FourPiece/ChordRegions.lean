/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ChordRegions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Area and congruence of regions cut out by a full chord. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Partition
import D5.S3.Geometry.Polygons.Roldan.ChordBound
import D5.S3.Geometry.Polygons.Roldan.NoInteriorTriple

/-! Area and congruence of regions cut out by a full chord. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (center_mem_iff cells_eq_of_region_eq)
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open Set

theorem cell_subset_of_region_subset {s t : Finset Cell}
    (h : realization s ⊆ realization t) : s ⊆ t :=
  fun _ hc => center_mem_iff.mp (h (center_mem_iff.mpr hc))

theorem area_of_region {p : Pieces4} {i : Fin 4} {b : Bounds}
    (h : piece p i = b.region) : area p i = b.area := by
  unfold D5.S3.Geometry.Polygons.Roldan.FourPiece.area Bounds.area
  rw [cells_eq_of_region_eq h]

theorem upper_cap_region {n k : ℤ} (hk : -n ≤ k) :
    (hex n).region ∩ Axis.upper .y k = (top n (n-k)).region := by
  have hk' : (-(n:ℝ)) ≤ k := by exact_mod_cast hk
  ext z
  simp only [hex, Bounds.region, between, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Axis.upper, Axis.coord, top, Int.cast_neg, show n-(n-k) = k by omega]
  exact ⟨fun ⟨⟨hx, hy, hs⟩, hz⟩ => ⟨hx, ⟨hz, hy.2⟩, hs⟩,
    fun ⟨hx, hy, hs⟩ => ⟨⟨hx, ⟨hk'.trans hy.1, hy.2⟩, hs⟩, hy.1⟩⟩

theorem top_cap_area {n k : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n) :
    (top n (n-k)).area = (2*n-k)^2-n^2 := by
  rw [top_area_cells (by omega) (by omega),
    D5.S3.Geometry.Polygons.Roldan.Defect.top_area]
  ring

theorem odd_defect_one_no_upper_cap {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 0 < n) (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1)
    (hk : 0 ≤ k) (hkn : k ≤ n)
    (h : piece p i = (hex n).region ∩ Axis.upper .y k) : False := by
  have ha := area_of_region (h.trans (upper_cap_region (show -n ≤ k by omega)))
  rw [top_cap_area hk hkn] at ha
  exact odd_defect_one_no_cap_area hn ho hp hd i (2*n-k) ha

theorem odd_defect_one_area_bounds {n : ℤ} {p : Pieces4} (hn : 2 ≤ n)
    (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1) (i : Fin 4) :
    n^2 < area p i ∧ area p i < 3*n^2 := by
  have hsq : 2 ≤ n^2 := by nlinarith
  rcases odd_defect_one_exact_areas (by omega) ho hp hd i with h | h <;> omega

theorem odd_defect_one_no_area_dvd {n : ℤ} {p : Pieces4} (hn : 2 ≤ n)
    (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1) (i : Fin 4) :
    ¬ n ∣ area p i := by
  rintro ⟨k,hk⟩
  rcases odd_defect_one_exact_areas (by omega) ho hp hd i with h | h
  · have hdvd : n ∣ (1 : ℤ) := ⟨3*n-2*k, by rw [hk] at h; linarith⟩
    have hle := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) hdvd
    omega
  · have hdvd : n ∣ (1 : ℤ) := ⟨2*k-3*n, by rw [hk] at h; linarith⟩
    have hle := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) hdvd
    omega

/-- In axial coordinates the lower transverse piece of the upper half is
a full parallelogram when the cut coordinate is nonpositive. -/
def halfParallelogram (n k : ℤ) : Bounds := ⟨-n,k,0,n,-n,n⟩

theorem upper_half_parallelogram {n k : ℤ} (hk : k ≤ 0) (_hnk : -n ≤ k) :
    (halfParallelogram n k).region =
      (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .x k := by
  have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
  ext z
  simp only [halfParallelogram, hex, Bounds.region, between, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Axis.coord, Axis.lower, Axis.upper, Int.cast_zero, Int.cast_neg]
  constructor
  · rintro ⟨⟨hx, hx'⟩, ⟨hy,hy'⟩, hs⟩
    exact ⟨⟨⟨⟨hx,by linarith⟩, ⟨by linarith,hy'⟩, hs⟩,hy⟩,hx'⟩
  · rintro ⟨⟨⟨hx,hy,hs⟩,hy'⟩,hx'⟩
    exact ⟨⟨hx.1,hx'⟩, ⟨hy',hy.2⟩, hs⟩

theorem upper_half_parallelogram_area {n k : ℤ} (hk : k ≤ 0) (hnk : -n ≤ k) :
    (halfParallelogram n k).area = 2*n*(n+k) := by
  rw [Bounds.area_strips]
  change (∑ x ∈ Finset.Ico (-n) k,
    ((Finset.Ico ((halfParallelogram n k).stripLo x) ((halfParallelogram n k).stripHi x)).card : ℤ)) = _
  calc
    _ = ∑ _ ∈ Finset.Ico (-n) k, (2*n : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_Ico.mp hx
      simp only [halfParallelogram, Bounds.stripLo, Bounds.stripHi]
      rw [max_eq_left (by omega), min_eq_left (by omega), Int.card_Ico_of_le _ _ (by omega)]
      ring
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico_of_le _ _ hnk]
      ring

/-- The upper transverse piece is a triangle when the cut coordinate is positive. -/
def halfTriangle (n k : ℤ) : Bounds := ⟨k,n,0,n,-n,n⟩

theorem upper_half_triangle {n k : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n) :
    (halfTriangle n k).region =
      (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .x k := by
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  ext z
  simp only [halfTriangle, hex, Bounds.region, between, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Axis.coord, Axis.upper, Int.cast_zero, Int.cast_neg]
  constructor
  · rintro ⟨⟨hx,hx'⟩, ⟨hy,hy'⟩, hs⟩
    exact ⟨⟨⟨⟨by linarith,hx'⟩, ⟨by linarith,hy'⟩, hs⟩,hy⟩,hx⟩
  · rintro ⟨⟨⟨hx,hy,hs⟩,hy'⟩,hx'⟩
    exact ⟨⟨hx',hx.2⟩, ⟨hy',hy.2⟩, hs⟩

/-- Each strip next to the sloping side of a lattice triangle has odd size. -/
theorem sum_odd_strips {k n : ℤ} (hkn : k ≤ n) :
    (∑ x ∈ Finset.Ico k n, (2*(n-x)-1 : ℤ)) = (n-k)^2 := by
  have telescope (m : ℕ) :
      (∑ x ∈ Finset.Ico (n-(m:ℤ)) n, (2*(n-x)-1 : ℤ)) = (m:ℤ)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      have hIco : Finset.Ico (n-(m+1 : ℤ)) n =
          insert (n-(m+1 : ℤ)) (Finset.Ico (n-m) n) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp [Finset.mem_Ico]; omega), ih]
      ring
  have hm : ((n-k).toNat : ℤ) = n-k := Int.toNat_of_nonneg (by omega)
  have hs := telescope (n-k).toNat
  rwa [hm, show n-(n-k)=k by omega] at hs

theorem upper_half_triangle_area {n k : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n) :
    (halfTriangle n k).area = (n-k)^2 := by
  rw [Bounds.area_strips]
  change (∑ x ∈ Finset.Ico k n,
    ((Finset.Ico ((halfTriangle n k).stripLo x) ((halfTriangle n k).stripHi x)).card : ℤ)) = _
  rw [← sum_odd_strips hkn]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_Ico.mp hx
  simp only [halfTriangle, Bounds.stripLo, Bounds.stripHi]
  rw [max_eq_left (by omega), min_eq_right (by omega), Int.card_Ico_of_le _ _ (by omega)]
  ring

theorem odd_defect_one_no_transverse_split {n k : ℤ} {p : Pieces4}
    {i j : Fin 4} (hn : 2 ≤ n) (ho : Odd n) (hp : Partitions n p)
    (hd : defect p = 1) (hlo : -n ≤ k) (hhi : k ≤ n)
    (hi : piece p i = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.lower .x k)
    (hj : piece p j = (hex n).region ∩ Axis.upper .y 0 ∩ Axis.upper .x k) : False := by
  by_cases hk : k ≤ 0
  · have hi' := area_of_region (hi.trans (upper_half_parallelogram hk hlo).symm)
    rw [upper_half_parallelogram_area hk hlo] at hi'
    exact odd_defect_one_no_area_dvd hn ho hp hd i ⟨2*(n+k), by linarith⟩
  · have hk' : 0 ≤ k := by omega
    have hj' := area_of_region (hj.trans (upper_half_triangle hk' hhi).symm)
    rw [upper_half_triangle_area hk' hhi] at hj'
    have h := (odd_defect_one_area_bounds hn ho hp hd j).1
    nlinarith [mul_nonneg hk' (show 0 ≤ 2*n-k by omega)]

/-- The diagonal joining the lower left and upper right corners is a
maximum Euclidean span of the normalized transverse parallelogram. -/
theorem upper_half_parallelogram_span {n k : ℤ} (hk : k ≤ 0) (hnk : -n ≤ k) :
    MaxSpan (halfParallelogram n k).region
      (((n : ℝ)+k)^2 + ((n : ℝ)+k)*n + (n : ℝ)^2) := by
  have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
  have hkn' : -(n:ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := by linarith
  have hw : (0 : ℝ) ≤ (n : ℝ)+k := by linarith
  constructor
  · rintro x ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,_⟩ y ⟨⟨jx,jx'⟩,⟨jy,jy'⟩,_⟩
    simp only [halfParallelogram, Int.cast_neg, Int.cast_zero] at hx hx' hy hy' jx jx' jy jy'
    have hd₁ : |x.1-y.1| ≤ (n : ℝ)+k := abs_le.mpr ⟨by linarith,by linarith⟩
    have hd₂ : |x.2-y.2| ≤ (n : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
    have hs₁ : (x.1-y.1)^2 ≤ ((n : ℝ)+k)^2 := by
      rw [← sq_abs (x.1-y.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd₁ 2
    have hs₂ : (x.2-y.2)^2 ≤ (n : ℝ)^2 := by
      rw [← sq_abs (x.2-y.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd₂ 2
    have hc : (x.1-y.1)*(x.2-y.2) ≤ ((n : ℝ)+k)*n := calc
      _ ≤ |(x.1-y.1)*(x.2-y.2)| := le_abs_self _
      _ = |x.1-y.1| * |x.2-y.2| := abs_mul _ _
      _ ≤ _ := mul_le_mul hd₁ hd₂ (abs_nonneg _) hw
    simp only [normSq, Prod.fst_sub, Prod.snd_sub]
    linarith
  · refine ⟨(-(n : ℝ),0),?_,((k : ℝ),(n : ℝ)),?_,?_⟩
    · simp only [halfParallelogram, Bounds.region, between, Set.mem_ofPred_eq,
        Int.cast_neg, Int.cast_zero, add_zero]
      exact ⟨⟨le_rfl,hkn'⟩,⟨le_rfl,hn⟩,le_rfl,by linarith⟩
    · simp only [halfParallelogram, Bounds.region, between, Set.mem_ofPred_eq,
        Int.cast_neg, Int.cast_zero]
      exact ⟨⟨hkn',le_rfl⟩,⟨hn,le_rfl⟩,by linarith,by linarith⟩
    · simp only [normSq, Prod.fst_sub, Prod.snd_sub]
      ring

theorem upper_half_parallelogram_congruent_iff {n k l : ℤ}
    (hn : 0 < n) (hk : -n ≤ k) (hl : -n ≤ l) (hk₀ : k ≤ 0) (hl₀ : l ≤ 0) :
    Congruent (halfParallelogram n k).region (halfParallelogram n l).region ↔ k = l := by
  constructor
  · intro h
    have he := MaxSpan.eq_of_congruent
      (upper_half_parallelogram_span hk₀ hk) (upper_half_parallelogram_span hl₀ hl) h
    have hh : ((k : ℝ)-l)*((3 : ℝ)*n+k+l) = 0 := by
      linear_combination he
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' : -(n:ℝ) ≤ k := by exact_mod_cast hk
    have hl' : -(n:ℝ) ≤ l := by exact_mod_cast hl
    have hpos : (0 : ℝ) < 3*n+k+l := by linarith
    have hk'l : (k : ℝ)-l = 0 := (mul_eq_zero.mp hh).resolve_right hpos.ne'
    exact_mod_cast (sub_eq_zero.mp hk'l)
  · rintro rfl
    exact ⟨Equiv.refl _, by simp, fun _ _ => rfl⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece
