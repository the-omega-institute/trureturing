/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type5
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar.nonstar_tensor_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type5.type5_strict
   digest: Exact cone subdivision for covering type 5. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision

/-! Exact cone subdivision for covering type 5. -/

namespace SevenCoupon
set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def input0 : Dense 5 := dense (coverType 5).tensor

private def shift0 : Shift 5 := ⟨0,1,1,1⟩
private def input1 : Dense 5 := dense (shift0.tensor input0.read)
private def input2 : Dense 5 := dense (shift0.reverse.tensor input0.read)

private def shift1 : Shift 5 := ⟨2,4,1,1⟩
private def input3 : Dense 5 := dense (shift1.tensor input1.read)
private def input4 : Dense 5 := dense (shift1.reverse.tensor input1.read)

private def shift3 : Shift 5 := ⟨1,4,1,1⟩
private def input5 : Dense 5 := dense (shift3.tensor input3.read)
private def input6 : Dense 5 := dense (shift3.reverse.tensor input3.read)

private def subtree5 : Subdivision 5 :=
  .split ⟨3,4,1,1⟩
    (.split ⟨0,4,1,2⟩
      (.leaf)
      (.split ⟨0,2,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,3,1,2⟩
      (.split ⟨2,3,1,2⟩
        (.leaf)
        (.split ⟨0,2,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,2,1,1⟩
        (.split ⟨2,3,2,1⟩
          (.split ⟨0,3,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨0,4,1,1⟩
          (.split ⟨2,3,1,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨2,3,1,1⟩
            (.leaf)
            (.leaf)))))

private theorem solved5 : input5.read.StrictlyPositive := by
  exact subtree5.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree6 : Subdivision 5 :=
  .split ⟨1,3,1,1⟩
    (.split ⟨0,3,1,2⟩
      (.split ⟨2,3,1,2⟩
        (.leaf)
        (.split ⟨1,2,1,1⟩
          (.split ⟨0,2,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨0,2,1,1⟩
        (.split ⟨1,2,1,1⟩
          (.split ⟨2,3,2,1⟩
            (.split ⟨0,3,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.split ⟨0,3,1,1⟩
              (.leaf)
              (.leaf))))
        (.split ⟨1,2,2,1⟩
          (.split ⟨2,3,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨1,2,2,1⟩
      (.split ⟨0,2,1,1⟩
        (.split ⟨2,3,1,1⟩
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨2,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.leaf))

private theorem solved6 : input6.read.StrictlyPositive := by
  exact subtree6.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved3 : input3.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift3 (by decide) (by decide) (by decide)
    (by have h := solved5; rwa [input5, dense_read] at h)
    (by have h := solved6; rwa [input6, dense_read] at h)

private def shift4 : Shift 5 := ⟨1,2,1,1⟩
private def input7 : Dense 5 := dense (shift4.tensor input4.read)
private def input8 : Dense 5 := dense (shift4.reverse.tensor input4.read)

private def subtree7 : Subdivision 5 :=
  .split ⟨2,3,1,1⟩
    (.split ⟨0,3,1,2⟩
      (.split ⟨3,4,2,1⟩
        (.split ⟨0,4,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨0,2,1,1⟩
        (.split ⟨3,4,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,4,1,1⟩
          (.split ⟨3,4,1,2⟩
            (.leaf)
            (.split ⟨1,3,2,1⟩
              (.split ⟨0,3,1,1⟩
                (.leaf)
                (.leaf))
              (.leaf)))
          (.split ⟨1,3,2,1⟩
            (.split ⟨3,4,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))))
    (.split ⟨0,2,1,2⟩
      (.leaf)
      (.split ⟨0,3,1,1⟩
        (.leaf)
        (.split ⟨0,4,1,1⟩
          (.leaf)
          (.leaf))))

private theorem solved7 : input7.read.StrictlyPositive := by
  exact subtree7.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree8 : Subdivision 5 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨1,4,2,1⟩
      (.split ⟨3,4,2,1⟩
        (.split ⟨0,4,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,4,2,1⟩
      (.split ⟨0,4,1,1⟩
        (.split ⟨3,4,1,2⟩
          (.leaf)
          (.split ⟨2,3,2,1⟩
            (.split ⟨0,3,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))
        (.split ⟨2,3,2,1⟩
          (.split ⟨3,4,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨2,3,2,1⟩
        (.leaf)
        (.leaf)))

private theorem solved8 : input8.read.StrictlyPositive := by
  exact subtree8.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved4 : input4.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift4 (by decide) (by decide) (by decide)
    (by have h := solved7; rwa [input7, dense_read] at h)
    (by have h := solved8; rwa [input8, dense_read] at h)

private theorem solved1 : input1.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift1 (by decide) (by decide) (by decide)
    (by have h := solved3; rwa [input3, dense_read] at h)
    (by have h := solved4; rwa [input4, dense_read] at h)

private def shift2 : Shift 5 := ⟨2,3,1,1⟩
private def input9 : Dense 5 := dense (shift2.tensor input2.read)
private def input10 : Dense 5 := dense (shift2.reverse.tensor input2.read)

private def shift9 : Shift 5 := ⟨0,3,1,1⟩
private def input11 : Dense 5 := dense (shift9.tensor input9.read)
private def input12 : Dense 5 := dense (shift9.reverse.tensor input9.read)

private def subtree11 : Subdivision 5 :=
  .split ⟨3,4,1,1⟩
    (.split ⟨1,4,1,2⟩
      (.split ⟨2,4,1,2⟩
        (.leaf)
        (.split ⟨1,2,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,2,1,1⟩
        (.split ⟨2,4,2,1⟩
          (.split ⟨1,4,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,3,1,1⟩
          (.split ⟨2,4,1,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨2,4,1,1⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨1,3,1,2⟩
      (.leaf)
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.split ⟨1,4,1,1⟩
          (.leaf)
          (.leaf))))

private theorem solved11 : input11.read.StrictlyPositive := by
  exact subtree11.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree12 : Subdivision 5 :=
  .split ⟨0,4,1,1⟩
    (.split ⟨1,4,1,2⟩
      (.split ⟨2,4,1,2⟩
        (.leaf)
        (.split ⟨0,2,1,1⟩
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨1,2,1,1⟩
        (.split ⟨0,2,1,1⟩
          (.split ⟨2,4,2,1⟩
            (.split ⟨1,4,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨0,1,2,1⟩
            (.split ⟨1,4,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))
        (.split ⟨0,2,2,1⟩
          (.split ⟨2,4,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨0,2,2,1⟩
      (.split ⟨1,2,1,1⟩
        (.split ⟨2,4,1,1⟩
          (.split ⟨1,4,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨2,4,1,2⟩
          (.leaf)
          (.leaf)))
      (.leaf))

private theorem solved12 : input12.read.StrictlyPositive := by
  exact subtree12.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved9 : input9.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift9 (by decide) (by decide) (by decide)
    (by have h := solved11; rwa [input11, dense_read] at h)
    (by have h := solved12; rwa [input12, dense_read] at h)

private def shift10 : Shift 5 := ⟨0,2,1,1⟩
private def input13 : Dense 5 := dense (shift10.tensor input10.read)
private def input14 : Dense 5 := dense (shift10.reverse.tensor input10.read)

private def subtree13 : Subdivision 5 :=
  .split ⟨2,4,1,1⟩
    (.split ⟨1,4,1,2⟩
      (.split ⟨3,4,1,2⟩
        (.leaf)
        (.split ⟨1,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,2,1,1⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,3,1,1⟩
          (.split ⟨3,4,2,1⟩
            (.split ⟨0,4,2,1⟩
              (.split ⟨1,4,1,1⟩
                (.leaf)
                (.leaf))
              (.leaf))
            (.leaf))
          (.split ⟨0,4,2,1⟩
            (.split ⟨3,4,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))))
    (.split ⟨1,2,1,2⟩
      (.leaf)
      (.split ⟨1,3,1,1⟩
        (.leaf)
        (.split ⟨1,4,1,1⟩
          (.leaf)
          (.leaf))))

private theorem solved13 : input13.read.StrictlyPositive := by
  exact subtree13.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree14 : Subdivision 5 :=
  .split ⟨1,4,1,2⟩
    (.split ⟨0,3,2,1⟩
      (.split ⟨3,4,1,2⟩
        (.leaf)
        (.split ⟨1,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.leaf))
    (.split ⟨0,3,2,1⟩
      (.split ⟨1,3,1,1⟩
        (.split ⟨3,4,2,1⟩
          (.split ⟨2,4,2,1⟩
            (.split ⟨1,4,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.split ⟨2,4,2,1⟩
          (.split ⟨3,4,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨2,4,2,1⟩
        (.leaf)
        (.leaf)))

private theorem solved14 : input14.read.StrictlyPositive := by
  exact subtree14.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved10 : input10.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift10 (by decide) (by decide) (by decide)
    (by have h := solved13; rwa [input13, dense_read] at h)
    (by have h := solved14; rwa [input14, dense_read] at h)

private theorem solved2 : input2.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift2 (by decide) (by decide) (by decide)
    (by have h := solved9; rwa [input9, dense_read] at h)
    (by have h := solved10; rwa [input10, dense_read] at h)

private theorem solved0 : input0.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift0 (by decide) (by decide) (by decide)
    (by have h := solved1; rwa [input1, dense_read] at h)
    (by have h := solved2; rwa [input2, dense_read] at h)

theorem type5_strict : (coverType 5).tensor.StrictlyPositive := by
  rw [← dense_read (coverType 5).tensor]
  exact solved0

end SevenCoupon
