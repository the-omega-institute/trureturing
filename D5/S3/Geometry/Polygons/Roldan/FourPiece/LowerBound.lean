/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound
   generality: I
   mirror-B: D5/B/S3/Geometry/Polygons/Roldan/FourPiece/LowerBound
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The four-piece chord-discrepancy lower bound for hexagon partitions. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Cap

/-! The four-piece chord-discrepancy lower bound for hexagon partitions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry)

private theorem oriented_area (p : Pieces4) (g : List Symmetry) (i : Fin 4) :
    area (oriented p g) i = area p i := by
  induction g generalizing p with
  | nil => rfl
  | cons s g ih =>
    exact (ih (mapped s p)).trans (mapped_area s p i)

/-- The cap is one of the four original labels, in unit triangle area. -/
private theorem Partitions.cap_area_of_small_defect {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p < n) :
    ∃ (i : Fin 4) (x : ℤ), n < x ∧ x < 2*n ∧ area p i = x^2-n^2 := by
  obtain ⟨i,k,g,hk,hkn,hcap⟩ := hp.cap_piece_of_small_defect hn hnc hd
  exact ⟨i,2*n-k,by omega,by omega,
    (oriented_area p g i).symm.trans ((area_of_region hcap).trans (top_cap_area hk.le hkn.le))⟩

private def delta4Candidates (n : ℤ) : Finset ℤ :=
  (Finset.Ioo n (2*n)).image (fun x => |2*x^2 - 5*n^2|)

private theorem delta4Candidates_nonempty (n : ℤ) (hn : 2 ≤ n) :
    (delta4Candidates n).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨n+1, Finset.mem_Ioo.mpr ⟨by omega,by omega⟩, rfl⟩⟩

/-- Minimum discrepancy from the four-piece mean among strictly off-center
cap areas. The discrepancy is twice the absolute area deviation. -/
noncomputable def delta4 (n : ℤ) (hn : 2 ≤ n) : ℤ :=
  (delta4Candidates n).min' (delta4Candidates_nonempty n hn)

theorem delta4_spec (n : ℤ) (hn : 2 ≤ n) :
    (∃ x : ℤ, n < x ∧ x < 2*n ∧ delta4 n hn = |2*x^2 - 5*n^2|) ∧
      ∀ x : ℤ, n < x → x < 2*n → delta4 n hn ≤ |2*x^2 - 5*n^2| := by
  constructor
  · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp
      (Finset.min'_mem (delta4Candidates n) (delta4Candidates_nonempty n hn))
    exact ⟨x,(Finset.mem_Ioo.mp hx).1,(Finset.mem_Ioo.mp hx).2,he.symm⟩
  · intro x hlo hhi
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_Ioo.mpr ⟨hlo,hhi⟩, rfl⟩)

private theorem Partitions.two_delta4_le_three_defect {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p < n) :
    2 * delta4 n hn ≤ 3 * defect p := by
  obtain ⟨i,x,hlo,hhi,ha⟩ := hp.cap_area_of_small_defect hn hnc hd
  have hmean := hp.area_mean_bound (by omega) i
  rw [ha, show 4 * (x^2 - n^2) - 6 * n^2 = 2 * (2*x^2 - 5*n^2) by ring,
    abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at hmean
  have hmin := (delta4_spec n hn).2 x hlo hhi
  omega

/-- The four-piece analogue of Corollary 5.2. For integer discrepancy,
`(2 * delta4 + 2) / 3` is the ceiling of `2 * delta4 / 3`. -/
theorem four_piece_defect_lower_bound {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) :
    min n ((2 * delta4 n hn + 2) / 3) ≤ defect p := by
  by_cases hd : defect p < n
  · have h := hp.two_delta4_le_three_defect hn hnc hd
    exact (min_le_right _ _).trans (by omega)
  · exact (min_le_left _ _).trans (by omega)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
