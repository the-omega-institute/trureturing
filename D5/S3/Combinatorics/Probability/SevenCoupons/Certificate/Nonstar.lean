/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_three_draw_maximum; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type0.type0_strict
   digest: Strict positivity of the eight non-star cubic tensors. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Classification
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type0
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type1
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type2
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type3
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type5
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type6
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type7
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type8
import Mathlib.Tactic.FinCases

/-! Strict positivity of the eight non-star cubic tensors. -/

namespace SevenCoupon

/-- Every non-star covering type has a cubic tensor positive on nonzero nonnegative vectors. -/
theorem nonstar_tensor_strict (row : Fin 9) (h : row ≠ 4) :
    (coverType row).tensor.StrictlyPositive := by
  fin_cases row
  · exact type0_strict
  · exact type1_strict
  · exact type2_strict
  · exact type3_strict
  · exact (h rfl).elim
  · exact type5_strict
  · exact type6_strict
  · exact type7_strict
  · exact type8_strict

end SevenCoupon
