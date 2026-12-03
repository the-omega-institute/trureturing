/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type1
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar.nonstar_tensor_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type1.type1_strict
   digest: Exact cone subdivision for covering type 1. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision

/-! Exact cone subdivision for covering type 1. -/

namespace SevenCoupon

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def certificate : Subdivision 4 :=
  .split ⟨0,1,1,1⟩
    (.split ⟨0,2,1,2⟩
      (.split ⟨0,3,1,4⟩
        (.leaf)
        (.leaf))
      (.split ⟨0,3,1,2⟩
        (.split ⟨2,3,1,4⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,3,1,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,2,1,1⟩
      (.split ⟨2,3,1,1⟩
        (.split ⟨0,3,1,2⟩
          (.split ⟨1,3,1,2⟩
            (.leaf)
            (.split ⟨1,2,1,1⟩
              (.leaf)
              (.split ⟨0,1,1,2⟩
                (.leaf)
                (.leaf))))
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.split ⟨1,3,2,1⟩
              (.leaf)
              (.leaf))))
        (.split ⟨1,2,1,2⟩
          (.leaf)
          (.split ⟨1,3,1,1⟩
            (.leaf)
            (.leaf))))
      (.split ⟨0,3,1,1⟩
        (.split ⟨1,3,1,2⟩
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.split ⟨1,2,1,2⟩
              (.leaf)
              (.leaf)))
          (.split ⟨2,3,2,1⟩
            (.leaf)
            (.split ⟨0,1,1,1⟩
              (.leaf)
              (.leaf))))
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf))))

theorem type1_strict : (coverType 1).tensor.StrictlyPositive := by
  have checked : certificate.check (dense (coverType 1).tensor) = true := by
    decide +kernel
  rw [← dense_read (coverType 1).tensor]
  exact certificate.strictSound _ checked (by decide +kernel)

end SevenCoupon
