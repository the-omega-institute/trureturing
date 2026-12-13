/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CutDecisions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact cut exclusions for the bounded cap candidates. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CutCertificates

/-! Exact cut exclusions for the bounded cap candidates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem check_y_5_false : smallYCheck 5 2 false = true := by decide +kernel
theorem check_cut_5_x_false : smallCutCheck 5 2 .x false = true := by decide +kernel
theorem check_cut_5_sum_false : smallCutCheck 5 2 .sum false = true := by decide +kernel
theorem check_y_5_true : smallYCheck 5 2 true = true := by decide +kernel
theorem check_cut_5_x_true : smallCutCheck 5 2 .x true = true := by decide +kernel
theorem check_cut_5_sum_true : smallCutCheck 5 2 .sum true = true := by decide +kernel
theorem check_y_7_false : smallYCheck 7 3 false = true := by decide +kernel
theorem check_cut_7_x_false : smallCutCheck 7 3 .x false = true := by decide +kernel
theorem check_cut_7_sum_false : smallCutCheck 7 3 .sum false = true := by decide +kernel
theorem check_y_7_true : smallYCheck 7 3 true = true := by decide +kernel
theorem check_cut_7_x_true : smallCutCheck 7 3 .x true = true := by decide +kernel
theorem check_cut_7_sum_true : smallCutCheck 7 3 .sum true = true := by decide +kernel
theorem no_near_31_x_false (t : ℤ) :
    ¬nearAt 31 (capComplement 31 13) .x t false :=
  noNear_of_jump 31 (capComplement 31 13) .x false (-3)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_31_sum_false (t : ℤ) :
    ¬nearAt 31 (capComplement 31 13) .sum t false :=
  noNear_of_jump 31 (capComplement 31 13) .sum false (-12)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_31_x_true (t : ℤ) :
    ¬nearAt 31 (capComplement 31 13) .x t true :=
  noNear_of_jump 31 (capComplement 31 13) .x true 12
    (by decide +kernel) (by decide +kernel) t
theorem no_near_31_sum_true (t : ℤ) :
    ¬nearAt 31 (capComplement 31 13) .sum t true :=
  noNear_of_jump 31 (capComplement 31 13) .sum true 3
    (by decide +kernel) (by decide +kernel) t
theorem no_near_43_x_false (t : ℤ) :
    ¬nearAt 43 (capComplement 43 18) .x t false :=
  noNear_of_jump 43 (capComplement 43 18) .x false (-5)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_43_sum_false (t : ℤ) :
    ¬nearAt 43 (capComplement 43 18) .sum t false :=
  noNear_of_jump 43 (capComplement 43 18) .sum false (-17)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_43_x_true (t : ℤ) :
    ¬nearAt 43 (capComplement 43 18) .x t true :=
  noNear_of_jump 43 (capComplement 43 18) .x true 17
    (by decide +kernel) (by decide +kernel) t
theorem no_near_43_sum_true (t : ℤ) :
    ¬nearAt 43 (capComplement 43 18) .sum t true :=
  noNear_of_jump 43 (capComplement 43 18) .sum true 5
    (by decide +kernel) (by decide +kernel) t
theorem no_near_74_x_false (t : ℤ) :
    ¬nearAt 74 (capComplement 74 31) .x t false :=
  noNear_of_jump 74 (capComplement 74 31) .x false (-9)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_74_sum_false (t : ℤ) :
    ¬nearAt 74 (capComplement 74 31) .sum t false :=
  noNear_of_jump 74 (capComplement 74 31) .sum false (-30)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_74_x_true (t : ℤ) :
    ¬nearAt 74 (capComplement 74 31) .x t true :=
  noNear_of_jump 74 (capComplement 74 31) .x true 30
    (by decide +kernel) (by decide +kernel) t
theorem no_near_74_sum_true (t : ℤ) :
    ¬nearAt 74 (capComplement 74 31) .sum t true :=
  noNear_of_jump 74 (capComplement 74 31) .sum true 9
    (by decide +kernel) (by decide +kernel) t
theorem no_near_191_x_false (t : ℤ) :
    ¬nearAt 191 (capComplement 191 80) .x t false :=
  noNear_of_jump 191 (capComplement 191 80) .x false (-23)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_191_sum_false (t : ℤ) :
    ¬nearAt 191 (capComplement 191 80) .sum t false :=
  noNear_of_jump 191 (capComplement 191 80) .sum false (-78)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_191_x_true (t : ℤ) :
    ¬nearAt 191 (capComplement 191 80) .x t true :=
  noNear_of_jump 191 (capComplement 191 80) .x true 78
    (by decide +kernel) (by decide +kernel) t
theorem no_near_191_sum_true (t : ℤ) :
    ¬nearAt 191 (capComplement 191 80) .sum t true :=
  noNear_of_jump 191 (capComplement 191 80) .sum true 23
    (by decide +kernel) (by decide +kernel) t
theorem no_near_265_x_false (t : ℤ) :
    ¬nearAt 265 (capComplement 265 111) .x t false :=
  noNear_of_jump 265 (capComplement 265 111) .x false (-32)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_265_sum_false (t : ℤ) :
    ¬nearAt 265 (capComplement 265 111) .sum t false :=
  noNear_of_jump 265 (capComplement 265 111) .sum false (-108)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_265_x_true (t : ℤ) :
    ¬nearAt 265 (capComplement 265 111) .x t true :=
  noNear_of_jump 265 (capComplement 265 111) .x true 108
    (by decide +kernel) (by decide +kernel) t
theorem no_near_265_sum_true (t : ℤ) :
    ¬nearAt 265 (capComplement 265 111) .sum t true :=
  noNear_of_jump 265 (capComplement 265 111) .sum true 32
    (by decide +kernel) (by decide +kernel) t
theorem no_near_1177_x_false (t : ℤ) :
    ¬nearAt 1177 (capComplement 1177 493) .x t false :=
  noNear_of_jump 1177 (capComplement 1177 493) .x false (-146)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_1177_sum_false (t : ℤ) :
    ¬nearAt 1177 (capComplement 1177 493) .sum t false :=
  noNear_of_jump 1177 (capComplement 1177 493) .sum false (-482)
    (by decide +kernel) (by decide +kernel) t
theorem no_near_1177_x_true (t : ℤ) :
    ¬nearAt 1177 (capComplement 1177 493) .x t true :=
  noNear_of_jump 1177 (capComplement 1177 493) .x true 482
    (by decide +kernel) (by decide +kernel) t
theorem no_near_1177_sum_true (t : ℤ) :
    ¬nearAt 1177 (capComplement 1177 493) .sum t true :=
  noNear_of_jump 1177 (capComplement 1177 493) .sum true 146
    (by decide +kernel) (by decide +kernel) t

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
