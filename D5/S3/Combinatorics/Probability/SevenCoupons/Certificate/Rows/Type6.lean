/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type6
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar.nonstar_tensor_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type6.type6_strict
   digest: Exact cone subdivision for covering type 6. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision

/-! Exact cone subdivision for covering type 6. -/

namespace SevenCoupon
set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def input0 : Dense 6 := dense (coverType 6).tensor

private def shift0 : Shift 6 := ⟨0,1,1,1⟩
private def input1 : Dense 6 := dense (shift0.tensor input0.read)
private def input2 : Dense 6 := dense (shift0.reverse.tensor input0.read)

private def shift1 : Shift 6 := ⟨4,5,1,1⟩
private def input3 : Dense 6 := dense (shift1.tensor input1.read)
private def input4 : Dense 6 := dense (shift1.reverse.tensor input1.read)

private def shift3 : Shift 6 := ⟨3,5,1,1⟩
private def input5 : Dense 6 := dense (shift3.tensor input3.read)
private def input6 : Dense 6 := dense (shift3.reverse.tensor input3.read)

private def subtree5 : Subdivision 6 :=
  .split ⟨1,2,1,1⟩
    (.split ⟨2,5,1,1⟩
      (.split ⟨1,5,1,2⟩
        (.leaf)
        (.split ⟨1,4,1,1⟩
          (.leaf)
          (.leaf)))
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
          (.leaf))))
    (.split ⟨1,5,1,1⟩
      (.split ⟨2,5,1,2⟩
        (.leaf)
        (.split ⟨2,4,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,4,2,1⟩
        (.split ⟨2,4,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved5 : input5.read.StrictlyPositive := by
  exact subtree5.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree6 : Subdivision 6 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨1,4,2,1⟩
      (.split ⟨2,4,2,1⟩
        (.split ⟨3,4,2,1⟩
          (.split ⟨0,4,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,3,1,4⟩
            (.leaf)
            (.leaf)))
        (.split ⟨0,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,3,1,4⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,3,1,2⟩
      (.split ⟨1,4,2,1⟩
        (.split ⟨3,4,2,1⟩
          (.split ⟨0,4,1,2⟩
            (.split ⟨2,4,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨2,3,1,4⟩
            (.leaf)
            (.leaf)))
        (.split ⟨2,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,4,2,1⟩
        (.split ⟨2,4,1,2⟩
          (.split ⟨3,4,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨2,3,1,1⟩
            (.leaf)
            (.leaf)))
        (.split ⟨2,3,1,1⟩
          (.leaf)
          (.leaf))))

private theorem solved6 : input6.read.StrictlyPositive := by
  exact subtree6.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved3 : input3.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift3 (by decide) (by decide) (by decide)
    (by have h := solved5; rwa [input5, dense_read] at h)
    (by have h := solved6; rwa [input6, dense_read] at h)

private def shift4 : Shift 6 := ⟨1,4,1,1⟩
private def input7 : Dense 6 := dense (shift4.tensor input4.read)
private def input8 : Dense 6 := dense (shift4.reverse.tensor input4.read)

private def shift7 : Shift 6 := ⟨2,4,1,1⟩
private def input9 : Dense 6 := dense (shift7.tensor input7.read)
private def input10 : Dense 6 := dense (shift7.reverse.tensor input7.read)

private def subtree9 : Subdivision 6 :=
  .split ⟨3,4,1,1⟩
    (.split ⟨0,4,1,2⟩
      (.leaf)
      (.split ⟨0,2,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,3,1,2⟩
      (.split ⟨3,5,2,1⟩
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨0,2,1,1⟩
        (.split ⟨3,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,4,1,1⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf)))))

private theorem solved9 : input9.read.StrictlyPositive := by
  exact subtree9.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree10 : Subdivision 6 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨2,5,2,1⟩
      (.split ⟨3,5,2,1⟩
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,3,1,4⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,3,1,2⟩
      (.split ⟨3,5,2,1⟩
        (.split ⟨0,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨2,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,4,1,1⟩
        (.split ⟨2,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨2,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,2,2,1⟩
            (.split ⟨2,3,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))))

private theorem solved10 : input10.read.StrictlyPositive := by
  exact subtree10.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved7 : input7.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift7 (by decide) (by decide) (by decide)
    (by have h := solved9; rwa [input9, dense_read] at h)
    (by have h := solved10; rwa [input10, dense_read] at h)

private def subtree8 : Subdivision 6 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨1,5,2,1⟩
      (.split ⟨2,5,2,1⟩
        (.split ⟨3,5,2,1⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,3,1,4⟩
            (.leaf)
            (.leaf)))
        (.split ⟨0,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,3,1,4⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,3,1,2⟩
      (.split ⟨1,5,2,1⟩
        (.split ⟨3,5,2,1⟩
          (.split ⟨0,5,1,2⟩
            (.split ⟨2,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨2,3,1,4⟩
            (.leaf)
            (.leaf)))
        (.split ⟨2,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,5,2,1⟩
        (.split ⟨2,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨2,4,1,2⟩
            (.leaf)
            (.split ⟨2,3,1,1⟩
              (.leaf)
              (.leaf))))
        (.split ⟨2,4,1,2⟩
          (.leaf)
          (.split ⟨2,3,1,1⟩
            (.leaf)
            (.leaf)))))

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

private def shift2 : Shift 6 := ⟨0,2,1,1⟩
private def input11 : Dense 6 := dense (shift2.tensor input2.read)
private def input12 : Dense 6 := dense (shift2.reverse.tensor input2.read)

private def shift11 : Shift 6 := ⟨4,5,1,1⟩
private def input13 : Dense 6 := dense (shift11.tensor input11.read)
private def input14 : Dense 6 := dense (shift11.reverse.tensor input11.read)

private def shift13 : Shift 6 := ⟨3,5,1,1⟩
private def input15 : Dense 6 := dense (shift13.tensor input13.read)
private def input16 : Dense 6 := dense (shift13.reverse.tensor input13.read)

private def subtree15 : Subdivision 6 :=
  .split ⟨2,5,1,1⟩
    (.leaf)
    (.split ⟨1,2,1,2⟩
      (.split ⟨2,4,2,1⟩
        (.split ⟨1,4,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,4,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved15 : input15.read.StrictlyPositive := by
  exact subtree15.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift16 : Shift 6 := ⟨2,3,1,1⟩
private def input17 : Dense 6 := dense (shift16.tensor input16.read)
private def input18 : Dense 6 := dense (shift16.reverse.tensor input16.read)

private def subtree17 : Subdivision 6 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨1,3,1,2⟩
      (.split ⟨3,4,2,1⟩
        (.split ⟨2,4,1,1⟩
          (.split ⟨0,4,1,2⟩
            (.split ⟨1,4,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,2,1,1⟩
        (.split ⟨2,4,1,1⟩
          (.split ⟨0,4,1,2⟩
            (.split ⟨3,4,1,2⟩
              (.split ⟨1,4,1,2⟩
                (.leaf)
                (.leaf))
              (.leaf))
            (.leaf))
          (.leaf))
        (.split ⟨0,4,1,2⟩
          (.split ⟨3,4,1,2⟩
            (.split ⟨2,4,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨1,2,1,1⟩
      (.split ⟨2,4,1,1⟩
        (.split ⟨3,4,1,2⟩
          (.split ⟨1,4,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨3,4,1,2⟩
        (.split ⟨2,4,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,3,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved17 : input17.read.StrictlyPositive := by
  exact subtree17.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree18 : Subdivision 6 :=
  .split ⟨1,2,1,2⟩
    (.split ⟨2,4,2,1⟩
      (.split ⟨3,4,1,1⟩
        (.split ⟨1,4,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,3,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.split ⟨2,4,1,2⟩
          (.split ⟨1,4,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨2,4,1,2⟩
        (.split ⟨3,4,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved18 : input18.read.StrictlyPositive := by
  exact subtree18.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved16 : input16.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift16 (by decide) (by decide) (by decide)
    (by have h := solved17; rwa [input17, dense_read] at h)
    (by have h := solved18; rwa [input18, dense_read] at h)

private theorem solved13 : input13.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift13 (by decide) (by decide) (by decide)
    (by have h := solved15; rwa [input15, dense_read] at h)
    (by have h := solved16; rwa [input16, dense_read] at h)

private def shift14 : Shift 6 := ⟨2,4,1,1⟩
private def input19 : Dense 6 := dense (shift14.tensor input14.read)
private def input20 : Dense 6 := dense (shift14.reverse.tensor input14.read)

private def shift19 : Shift 6 := ⟨3,4,1,1⟩
private def input21 : Dense 6 := dense (shift19.tensor input19.read)
private def input22 : Dense 6 := dense (shift19.reverse.tensor input19.read)

private def subtree21 : Subdivision 6 :=
  .split ⟨0,4,1,2⟩
    (.split ⟨1,4,1,2⟩
      (.leaf)
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.split ⟨1,3,1,1⟩
          (.leaf)
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨0,3,1,1⟩
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.split ⟨1,3,1,1⟩
          (.leaf)
          (.split ⟨1,4,2,1⟩
            (.leaf)
            (.split ⟨0,1,1,2⟩
              (.leaf)
              (.leaf)))))
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.split ⟨1,4,2,1⟩
          (.leaf)
          (.split ⟨1,3,2,1⟩
            (.leaf)
            (.leaf)))))

private theorem solved21 : input21.read.StrictlyPositive := by
  exact subtree21.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift22 : Shift 6 := ⟨0,3,1,2⟩
private def input23 : Dense 6 := dense (shift22.tensor input22.read)
private def input24 : Dense 6 := dense (shift22.reverse.tensor input22.read)

private def subtree23 : Subdivision 6 :=
  .split ⟨1,3,1,2⟩
    (.split ⟨3,5,2,1⟩
      (.split ⟨0,5,1,2⟩
        (.split ⟨1,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,2,1,1⟩
      (.split ⟨0,5,1,2⟩
        (.split ⟨3,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨1,4,1,1⟩
        (.split ⟨0,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨0,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf)))))

private theorem solved23 : input23.read.StrictlyPositive := by
  exact subtree23.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree24 : Subdivision 6 :=
  .split ⟨0,4,1,1⟩
    (.split ⟨1,2,1,1⟩
      (.split ⟨3,5,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,4,1,1⟩
        (.split ⟨3,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨3,5,1,2⟩
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,3,2,1⟩
            (.leaf)
            (.split ⟨0,1,1,2⟩
              (.leaf)
              (.leaf))))))
    (.split ⟨1,2,1,1⟩
      (.split ⟨3,5,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,5,1,2⟩
        (.split ⟨1,4,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,3,2,1⟩
          (.leaf)
          (.split ⟨1,4,2,1⟩
            (.leaf)
            (.leaf)))))

private theorem solved24 : input24.read.StrictlyPositive := by
  exact subtree24.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved22 : input22.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift22 (by decide) (by decide) (by decide)
    (by have h := solved23; rwa [input23, dense_read] at h)
    (by have h := solved24; rwa [input24, dense_read] at h)

private theorem solved19 : input19.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift19 (by decide) (by decide) (by decide)
    (by have h := solved21; rwa [input21, dense_read] at h)
    (by have h := solved22; rwa [input22, dense_read] at h)

private def shift20 : Shift 6 := ⟨2,3,1,1⟩
private def input25 : Dense 6 := dense (shift20.tensor input20.read)
private def input26 : Dense 6 := dense (shift20.reverse.tensor input20.read)

private def shift25 : Shift 6 := ⟨0,3,1,2⟩
private def input27 : Dense 6 := dense (shift25.tensor input25.read)
private def input28 : Dense 6 := dense (shift25.reverse.tensor input25.read)

private def subtree27 : Subdivision 6 :=
  .split ⟨1,3,1,2⟩
    (.split ⟨3,5,2,1⟩
      (.split ⟨2,5,1,1⟩
        (.split ⟨0,5,1,2⟩
          (.split ⟨1,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,2,1,1⟩
      (.split ⟨2,5,1,1⟩
        (.split ⟨0,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.split ⟨1,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,4,1,1⟩
        (.split ⟨0,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.split ⟨2,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.split ⟨0,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.split ⟨2,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf)))))

private theorem solved27 : input27.read.StrictlyPositive := by
  exact subtree27.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree28 : Subdivision 6 :=
  .split ⟨1,2,1,1⟩
    (.split ⟨2,5,1,1⟩
      (.split ⟨3,5,1,2⟩
        (.split ⟨1,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,4,1,1⟩
      (.split ⟨3,5,1,2⟩
        (.split ⟨2,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨1,3,2,1⟩
        (.split ⟨3,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨2,5,1,2⟩
          (.leaf)
          (.leaf))))

private theorem solved28 : input28.read.StrictlyPositive := by
  exact subtree28.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved25 : input25.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift25 (by decide) (by decide) (by decide)
    (by have h := solved27; rwa [input27, dense_read] at h)
    (by have h := solved28; rwa [input28, dense_read] at h)

private def subtree26 : Subdivision 6 :=
  .split ⟨1,2,1,2⟩
    (.split ⟨2,5,2,1⟩
      (.split ⟨3,5,1,1⟩
        (.split ⟨1,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,3,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.split ⟨2,5,1,2⟩
          (.split ⟨1,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,4,1,1⟩
        (.split ⟨2,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨2,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))

private theorem solved26 : input26.read.StrictlyPositive := by
  exact subtree26.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved20 : input20.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift20 (by decide) (by decide) (by decide)
    (by have h := solved25; rwa [input25, dense_read] at h)
    (by have h := solved26; rwa [input26, dense_read] at h)

private theorem solved14 : input14.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift14 (by decide) (by decide) (by decide)
    (by have h := solved19; rwa [input19, dense_read] at h)
    (by have h := solved20; rwa [input20, dense_read] at h)

private theorem solved11 : input11.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift11 (by decide) (by decide) (by decide)
    (by have h := solved13; rwa [input13, dense_read] at h)
    (by have h := solved14; rwa [input14, dense_read] at h)

private def shift12 : Shift 6 := ⟨3,5,1,1⟩
private def input29 : Dense 6 := dense (shift12.tensor input12.read)
private def input30 : Dense 6 := dense (shift12.reverse.tensor input12.read)

private def subtree29 : Subdivision 6 :=
  .split ⟨4,5,1,1⟩
    (.split ⟨0,5,1,1⟩
      (.leaf)
      (.split ⟨0,3,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,4,1,1⟩
      (.split ⟨1,4,1,2⟩
        (.split ⟨2,4,1,2⟩
          (.split ⟨3,4,1,2⟩
            (.leaf)
            (.split ⟨0,3,1,1⟩
              (.split ⟨1,3,1,2⟩
                (.split ⟨2,3,1,2⟩
                  (.leaf)
                  (.leaf))
                (.leaf))
              (.leaf)))
          (.split ⟨0,3,1,1⟩
            (.split ⟨1,3,1,2⟩
              (.split ⟨3,4,2,1⟩
                (.leaf)
                (.leaf))
              (.split ⟨1,2,1,2⟩
                (.leaf)
                (.leaf)))
            (.split ⟨1,2,1,2⟩
              (.leaf)
              (.leaf))))
        (.split ⟨0,3,1,1⟩
          (.split ⟨3,4,2,1⟩
            (.split ⟨2,4,2,1⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨2,4,2,1⟩
            (.leaf)
            (.split ⟨0,1,1,1⟩
              (.leaf)
              (.leaf)))))
      (.split ⟨0,3,2,1⟩
        (.split ⟨3,4,1,1⟩
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf))))

private theorem solved29 : input29.read.StrictlyPositive := by
  exact subtree29.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift30 : Shift 6 := ⟨0,3,1,1⟩
private def input31 : Dense 6 := dense (shift30.tensor input30.read)
private def input32 : Dense 6 := dense (shift30.reverse.tensor input30.read)

private def shift31 : Shift 6 := ⟨3,4,1,1⟩
private def input33 : Dense 6 := dense (shift31.tensor input31.read)
private def input34 : Dense 6 := dense (shift31.reverse.tensor input31.read)

private def subtree33 : Subdivision 6 :=
  .split ⟨1,4,1,2⟩
    (.split ⟨2,4,1,2⟩
      (.split ⟨4,5,2,1⟩
        (.split ⟨1,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨2,3,1,1⟩
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨1,3,1,1⟩
      (.split ⟨2,3,1,1⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨4,5,1,2⟩
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨2,4,2,1⟩
            (.leaf)
            (.split ⟨1,2,1,2⟩
              (.leaf)
              (.leaf)))))
      (.split ⟨4,5,1,2⟩
        (.split ⟨1,2,1,1⟩
          (.split ⟨2,3,2,1⟩
            (.split ⟨1,3,1,1⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.split ⟨2,3,1,1⟩
            (.leaf)
            (.leaf)))
        (.split ⟨2,4,2,1⟩
          (.leaf)
          (.split ⟨2,3,2,1⟩
            (.leaf)
            (.split ⟨0,1,1,1⟩
              (.leaf)
              (.leaf))))))

private theorem solved33 : input33.read.StrictlyPositive := by
  exact subtree33.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree34 : Subdivision 6 :=
  .split ⟨1,3,1,2⟩
    (.split ⟨2,3,1,2⟩
      (.leaf)
      (.split ⟨2,4,1,1⟩
        (.leaf)
        (.split ⟨1,2,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,4,1,1⟩
      (.split ⟨2,4,1,1⟩
        (.leaf)
        (.split ⟨2,3,2,1⟩
          (.leaf)
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf))))
      (.split ⟨2,3,2,1⟩
        (.leaf)
        (.split ⟨2,4,2,1⟩
          (.leaf)
          (.split ⟨0,1,1,1⟩
            (.leaf)
            (.leaf)))))

private theorem solved34 : input34.read.StrictlyPositive := by
  exact subtree34.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved31 : input31.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift31 (by decide) (by decide) (by decide)
    (by have h := solved33; rwa [input33, dense_read] at h)
    (by have h := solved34; rwa [input34, dense_read] at h)

private def subtree32 : Subdivision 6 :=
  .split ⟨0,4,1,1⟩
    (.split ⟨1,4,1,2⟩
      (.split ⟨2,4,1,2⟩
        (.split ⟨4,5,2,1⟩
          (.split ⟨0,5,1,1⟩
            (.split ⟨1,5,1,2⟩
              (.split ⟨2,5,1,2⟩
                (.leaf)
                (.leaf))
              (.leaf))
            (.leaf))
          (.leaf))
        (.split ⟨0,5,1,1⟩
          (.split ⟨1,5,1,2⟩
            (.split ⟨4,5,1,2⟩
              (.leaf)
              (.leaf))
            (.split ⟨1,2,1,2⟩
              (.leaf)
              (.leaf)))
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf))))
      (.split ⟨0,5,1,1⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨2,4,2,1⟩
            (.leaf)
            (.split ⟨1,2,1,1⟩
              (.leaf)
              (.leaf))))
        (.split ⟨2,4,2,1⟩
          (.leaf)
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨0,5,2,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved32 : input32.read.StrictlyPositive := by
  exact subtree32.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved30 : input30.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift30 (by decide) (by decide) (by decide)
    (by have h := solved31; rwa [input31, dense_read] at h)
    (by have h := solved32; rwa [input32, dense_read] at h)

private theorem solved12 : input12.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift12 (by decide) (by decide) (by decide)
    (by have h := solved29; rwa [input29, dense_read] at h)
    (by have h := solved30; rwa [input30, dense_read] at h)

private theorem solved2 : input2.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift2 (by decide) (by decide) (by decide)
    (by have h := solved11; rwa [input11, dense_read] at h)
    (by have h := solved12; rwa [input12, dense_read] at h)

private theorem solved0 : input0.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift0 (by decide) (by decide) (by decide)
    (by have h := solved1; rwa [input1, dense_read] at h)
    (by have h := solved2; rwa [input2, dense_read] at h)

theorem type6_strict : (coverType 6).tensor.StrictlyPositive := by
  rw [← dense_read (coverType 6).tensor]
  exact solved0

end SevenCoupon
