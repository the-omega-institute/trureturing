/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type0
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar.nonstar_tensor_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type0.type0_strict
   digest: Exact cone subdivision for covering type 0. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision

/-! Exact cone subdivision for covering type 0. -/

namespace SevenCoupon

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def certificate : Subdivision 3 :=
  .split ⟨0,1,1,1⟩
    (.split ⟨1,2,1,1⟩
      (.split ⟨0,2,1,2⟩
        (.leaf)
        (.leaf))
      (.leaf))
    (.split ⟨0,2,1,1⟩
      (.split ⟨1,2,1,2⟩
        (.leaf)
        (.leaf))
      (.leaf))

theorem type0_strict : (coverType 0).tensor.StrictlyPositive := by
  have checked : certificate.check (dense (coverType 0).tensor) = true := by
    decide +kernel
  rw [← dense_read (coverType 0).tensor]
  exact certificate.strictSound _ checked (by decide +kernel)

end SevenCoupon
