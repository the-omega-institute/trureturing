/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar.nonstar_tensor_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7.type7_strict
   digest: Exact cone subdivision for covering type 7. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type7.Part1
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type7.Part2
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type7.Part3

/-! Exact subdivision for covering type 7. -/

namespace SevenCoupon
namespace Row7

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private theorem solved52 : input52.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift52 (by decide) (by decide) (by decide)
    (by have h := solved91; rwa [input91, dense_read] at h)
    (by have h := solved92; rwa [input92, dense_read] at h)

private theorem solved2 : input2.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift2 (by decide) (by decide) (by decide)
    (by have h := solved51; rwa [input51, dense_read] at h)
    (by have h := solved52; rwa [input52, dense_read] at h)

private theorem solved0 : input0.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift0 (by decide) (by decide) (by decide)
    (by have h := solved1; rwa [input1, dense_read] at h)
    (by have h := solved2; rwa [input2, dense_read] at h)

end Row7

open Row7 in
theorem type7_strict : (coverType 7).tensor.StrictlyPositive := by
  rw [← dense_read (coverType 7).tensor]
  exact solved0

end SevenCoupon
