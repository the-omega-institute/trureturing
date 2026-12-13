/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LowerPell
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The defect-two Pell condition for sides from 3 through 1424. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CapList
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CutDecisions
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LowerGeometry
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LargePell

/-! The defect-two Pell condition for sides from 3 through 1424. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
open D5.S3.Geometry.Polygons.Roldan.Lattice

private theorem reject_5 : RejectCut 5 2 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact smallCutCheck_sound 5 2 .x false check_cut_5_x_false t l b ht hl hA hB hC
    · exact smallCutCheck_sound 5 2 .x true check_cut_5_x_true t l b ht hl hA hB hC
  · exact ha rfl
  · cases u
    · exact smallCutCheck_sound 5 2 .sum false check_cut_5_sum_false t l b ht hl hA hB hC
    · exact smallCutCheck_sound 5 2 .sum true check_cut_5_sum_true t l b ht hl hA hB hC

private theorem cap_case_5 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 5 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 5 (5-2)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 5 2) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 5 2) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (5 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_5 hT
  · exact (no_small_y (by decide) (by decide) hp hd (by
      intro o; cases o; exact check_y_5_false; exact check_y_5_true) hY).elim

private theorem reject_7 : RejectCut 7 3 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact smallCutCheck_sound 7 3 .x false check_cut_7_x_false t l b ht hl hA hB hC
    · exact smallCutCheck_sound 7 3 .x true check_cut_7_x_true t l b ht hl hA hB hC
  · exact ha rfl
  · cases u
    · exact smallCutCheck_sound 7 3 .sum false check_cut_7_sum_false t l b ht hl hA hB hC
    · exact smallCutCheck_sound 7 3 .sum true check_cut_7_sum_true t l b ht hl hA hB hC

private theorem cap_case_7 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 7 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 7 (7-3)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 7 3) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 7 3) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (7 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_7 hT
  · exact (no_small_y (by decide) (by decide) hp hd (by
      intro o; cases o; exact check_y_7_false; exact check_y_7_true) hY).elim

private theorem reject_31 : RejectCut 31 13 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact no_near_31_x_false t hA
    · exact no_near_31_x_true t hA
  · exact ha rfl
  · cases u
    · exact no_near_31_sum_false t hA
    · exact no_near_31_sum_true t hA

private theorem cap_case_31 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 31 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 31 (31-13)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 31 13) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 31 13) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (31 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_31 hT
  · exact hp.pell_of_y_cap_complement (by decide) (by decide) (by decide) hd hcap hY

private theorem reject_43 : RejectCut 43 18 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact no_near_43_x_false t hA
    · exact no_near_43_x_true t hA
  · exact ha rfl
  · cases u
    · exact no_near_43_sum_false t hA
    · exact no_near_43_sum_true t hA

private theorem cap_case_43 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 43 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 43 (43-18)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 43 18) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 43 18) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (43 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_43 hT
  · exact hp.pell_of_y_cap_complement (by decide) (by decide) (by decide) hd hcap hY

private theorem reject_74 : RejectCut 74 31 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact no_near_74_x_false t hA
    · exact no_near_74_x_true t hA
  · exact ha rfl
  · cases u
    · exact no_near_74_sum_false t hA
    · exact no_near_74_sum_true t hA

private theorem cap_case_74 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 74 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 74 (74-31)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 74 31) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 74 31) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (74 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_74 hT
  · exact hp.pell_of_y_cap_complement (by decide) (by decide) (by decide) hd hcap hY

private theorem reject_191 : RejectCut 191 80 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact no_near_191_x_false t hA
    · exact no_near_191_x_true t hA
  · exact ha rfl
  · cases u
    · exact no_near_191_sum_false t hA
    · exact no_near_191_sum_true t hA

private theorem cap_case_191 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 191 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 191 (191-80)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 191 80) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 191 80) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (191 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_191 hT
  · exact hp.pell_of_y_cap_complement (by decide) (by decide) (by decide) hd hcap hY

private theorem reject_265 : RejectCut 265 111 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact no_near_265_x_false t hA
    · exact no_near_265_x_true t hA
  · exact ha rfl
  · cases u
    · exact no_near_265_sum_false t hA
    · exact no_near_265_sum_true t hA

private theorem cap_case_265 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 265 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 265 (265-111)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 265 111) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 265 111) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (265 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_265 hT
  · exact hp.pell_of_y_cap_complement (by decide) (by decide) (by decide) hd hcap hY

private theorem reject_1177 : RejectCut 1177 493 := by
  intro a ha u t l b ht hl hA hB hC
  cases a
  · cases u
    · exact no_near_1177_x_false t hA
    · exact no_near_1177_x_true t hA
  · exact ha rfl
  · cases u
    · exact no_near_1177_sum_false t hA
    · exact no_near_1177_sum_true t hA

private theorem cap_case_1177 {p : Pieces4} {i : Fin 4}
    (hp : Partitions 1177 p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top 1177 (1177-493)).region)
    (hshape : ThreeBounds.TwoChordForm (capComplement 1177 493) (complementPieces p i) ∨
      ThreeBounds.YForm (capComplement 1177 493) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (1177 : ℤ) = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hshape with hT | hY
  · exact pell_of_complement_chord (by decide) (by decide) (by decide) hp hnc hd hcap reject_1177 hT
  · exact hp.pell_of_y_cap_complement (by decide) (by decide) (by decide) hd hcap hY

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece
open Lower

set_option maxHeartbeats 4000000 in
theorem Partitions.pell_of_lower_sides {n : ℤ} {p : Pieces4}
    (hn : 3 ≤ n) (hN : n ≤ 1424) (hp : Partitions n p)
    (hnc : Noncongruent p) (hd : defect p = 2) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hp.pell_or_classified_cap_complement hn hnc hd with h | ⟨i,k,g,hk,hkn,hcap,hD,hshape⟩
  · exact h
  have hc := cap_candidates hn hN hkn hD
  have hq := oriented_partitions hp g
  have hqc := oriented_noncongruent hnc g
  have hdq := (oriented_defect p g).trans hd
  simp only [capTable,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Lower.cap_case_5 hq hqc hdq hcap hshape
  · exact Lower.cap_case_7 hq hqc hdq hcap hshape
  · exact Lower.cap_case_31 hq hqc hdq hcap hshape
  · exact Lower.cap_case_43 hq hqc hdq hcap hshape
  · exact Lower.cap_case_74 hq hqc hdq hcap hshape
  · exact Lower.cap_case_191 hq hqc hdq hcap hshape
  · exact Lower.cap_case_265 hq hqc hdq hcap hshape
  · exact Lower.cap_case_1177 hq hqc hdq hcap hshape

theorem Partitions.pell_of_side_ge_three {n : ℤ} {p : Pieces4}
    (hn : 3 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  by_cases hN : n ≤ 1424
  · exact hp.pell_of_lower_sides hn hN hnc hd
  · exact hp.pell_of_large_side (by omega) hnc hd

end D5.S3.Geometry.Polygons.Roldan.FourPiece
