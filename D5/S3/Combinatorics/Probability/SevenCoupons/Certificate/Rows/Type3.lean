/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type3
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar.nonstar_tensor_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type3.type3_strict
   digest: Exact cone subdivision for covering type 3. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision

/-! Exact cone subdivision for covering type 3. -/

namespace SevenCoupon

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def certificate : Subdivision 5 :=
  .split ⟨0,1,1,1⟩
    (.split ⟨3,4,1,1⟩
      (.split ⟨2,4,1,1⟩
        (.split ⟨1,4,1,1⟩
          (.leaf)
          (.split ⟨1,3,2,1⟩
            (.leaf)
            (.leaf)))
        (.split ⟨1,2,1,1⟩
          (.split ⟨0,2,1,2⟩
            (.split ⟨2,3,2,1⟩
              (.split ⟨1,3,1,1⟩
                (.split ⟨0,3,1,2⟩
                  (.leaf)
                  (.leaf))
                (.leaf))
              (.leaf))
            (.split ⟨1,3,1,1⟩
              (.split ⟨2,3,1,2⟩
                (.leaf)
                (.leaf))
              (.leaf)))
          (.split ⟨1,3,2,1⟩
            (.split ⟨2,3,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf))))
      (.split ⟨1,3,1,1⟩
        (.split ⟨2,3,1,1⟩
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.split ⟨0,2,1,1⟩
              (.leaf)
              (.leaf)))
          (.split ⟨0,2,1,2⟩
            (.split ⟨2,4,2,1⟩
              (.split ⟨0,4,1,2⟩
                (.leaf)
                (.leaf))
              (.leaf))
            (.split ⟨0,3,1,1⟩
              (.split ⟨2,4,1,2⟩
                (.leaf)
                (.leaf))
              (.split ⟨2,4,1,2⟩
                (.leaf)
                (.leaf)))))
        (.split ⟨1,2,1,1⟩
          (.split ⟨0,2,1,2⟩
            (.split ⟨2,4,2,1⟩
              (.split ⟨1,4,1,1⟩
                (.split ⟨0,4,1,2⟩
                  (.leaf)
                  (.leaf))
                (.leaf))
              (.leaf))
            (.split ⟨1,4,1,1⟩
              (.split ⟨2,4,1,2⟩
                (.leaf)
                (.leaf))
              (.leaf)))
          (.split ⟨1,4,2,1⟩
            (.split ⟨2,4,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))))
    (.split ⟨2,4,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.split ⟨0,4,1,1⟩
          (.leaf)
          (.split ⟨0,2,2,1⟩
            (.leaf)
            (.leaf)))
        (.split ⟨0,3,1,1⟩
          (.split ⟨1,3,1,2⟩
            (.split ⟨2,3,1,2⟩
              (.leaf)
              (.split ⟨0,2,1,1⟩
                (.split ⟨1,2,1,2⟩
                  (.leaf)
                  (.leaf))
                (.leaf)))
            (.split ⟨0,2,1,1⟩
              (.split ⟨2,3,2,1⟩
                (.leaf)
                (.leaf))
              (.leaf)))
          (.split ⟨0,2,2,1⟩
            (.split ⟨2,3,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf))))
      (.split ⟨0,2,1,1⟩
        (.split ⟨2,3,1,1⟩
          (.split ⟨1,3,1,2⟩
            (.split ⟨3,4,2,1⟩
              (.split ⟨1,4,1,2⟩
                (.leaf)
                (.leaf))
              (.leaf))
            (.split ⟨1,2,1,1⟩
              (.split ⟨3,4,1,2⟩
                (.leaf)
                (.leaf))
              (.split ⟨3,4,1,2⟩
                (.leaf)
                (.leaf))))
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.split ⟨1,3,1,1⟩
              (.leaf)
              (.leaf))))
        (.split ⟨0,3,1,1⟩
          (.split ⟨1,3,1,2⟩
            (.split ⟨3,4,2,1⟩
              (.split ⟨0,4,1,1⟩
                (.split ⟨1,4,1,2⟩
                  (.leaf)
                  (.leaf))
                (.leaf))
              (.leaf))
            (.split ⟨0,4,1,1⟩
              (.split ⟨3,4,1,2⟩
                (.leaf)
                (.leaf))
              (.leaf)))
          (.split ⟨0,4,2,1⟩
            (.split ⟨3,4,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))))

theorem type3_strict : (coverType 3).tensor.StrictlyPositive := by
  have checked : certificate.check (dense (coverType 3).tensor) = true := by
    decide +kernel
  rw [← dense_read (coverType 3).tensor]
  exact certificate.strictSound _ checked (by decide +kernel)

end SevenCoupon
