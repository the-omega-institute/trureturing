/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7/Part1
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7.type7_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7/Part1.solved3
   digest: Checked subdivision branches for covering type 7. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision

/-! Exact subdivision for covering type 7. -/

namespace SevenCoupon
namespace Row7

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def input0 : Dense 7 := dense (coverType 7).tensor

def shift0 : Shift 7 := ⟨0,1,1,1⟩
def input1 : Dense 7 := dense (shift0.tensor input0.read)
def input2 : Dense 7 := dense (shift0.reverse.tensor input0.read)

def shift1 : Shift 7 := ⟨1,4,1,1⟩
def input3 : Dense 7 := dense (shift1.tensor input1.read)
def input4 : Dense 7 := dense (shift1.reverse.tensor input1.read)

private def shift3 : Shift 7 := ⟨2,5,1,1⟩
private def input5 : Dense 7 := dense (shift3.tensor input3.read)
private def input6 : Dense 7 := dense (shift3.reverse.tensor input3.read)

private def shift5 : Shift 7 := ⟨3,6,1,1⟩
private def input7 : Dense 7 := dense (shift5.tensor input5.read)
private def input8 : Dense 7 := dense (shift5.reverse.tensor input5.read)

private def shift7 : Shift 7 := ⟨4,5,1,1⟩
private def input9 : Dense 7 := dense (shift7.tensor input7.read)
private def input10 : Dense 7 := dense (shift7.reverse.tensor input7.read)

private def shift9 : Shift 7 := ⟨5,6,1,1⟩
private def input11 : Dense 7 := dense (shift9.tensor input9.read)
private def input12 : Dense 7 := dense (shift9.reverse.tensor input9.read)

private def subtree11 : Subdivision 7 :=
  .split ⟨1,6,1,2⟩
    (.split ⟨2,6,1,2⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.split ⟨3,4,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,4,1,1⟩
        (.split ⟨1,2,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,2,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,5,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.split ⟨2,6,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,2,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,4,1,1⟩
        (.split ⟨2,6,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved11 : input11.read.StrictlyPositive := by
  exact subtree11.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree12 : Subdivision 7 :=
  .split ⟨1,5,1,2⟩
    (.split ⟨3,5,1,2⟩
      (.leaf)
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨1,3,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,6,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved12 : input12.read.StrictlyPositive := by
  exact subtree12.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved9 : input9.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift9 (by decide) (by decide) (by decide)
    (by have h := solved11; rwa [input11, dense_read] at h)
    (by have h := solved12; rwa [input12, dense_read] at h)

private def shift10 : Shift 7 := ⟨4,6,1,1⟩
private def input13 : Dense 7 := dense (shift10.tensor input10.read)
private def input14 : Dense 7 := dense (shift10.reverse.tensor input10.read)

private def subtree13 : Subdivision 7 :=
  .split ⟨1,6,1,2⟩
    (.split ⟨2,6,1,2⟩
      (.split ⟨5,6,1,2⟩
        (.leaf)
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,4,1,1⟩
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨3,5,1,1⟩
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨2,4,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,5,1,1⟩
        (.split ⟨2,6,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved13 : input13.read.StrictlyPositive := by
  exact subtree13.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift14 : Shift 7 := ⟨0,4,1,2⟩
private def input15 : Dense 7 := dense (shift14.tensor input14.read)
private def input16 : Dense 7 := dense (shift14.reverse.tensor input14.read)

private def subtree15 : Subdivision 7 :=
  .split ⟨2,4,1,2⟩
    (.split ⟨3,4,1,2⟩
      (.leaf)
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨2,6,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.split ⟨3,4,2,1⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨3,5,1,1⟩
        (.split ⟨0,2,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,2,1,2⟩
          (.split ⟨3,4,2,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,3,1,2⟩
            (.split ⟨3,4,2,1⟩
              (.leaf)
              (.leaf))
            (.leaf)))))

private theorem solved15 : input15.read.StrictlyPositive := by
  exact subtree15.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree16 : Subdivision 7 :=
  .split ⟨2,6,1,1⟩
    (.split ⟨3,5,1,1⟩
      (.leaf)
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨3,5,1,1⟩
      (.split ⟨2,4,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨2,4,2,1⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved16 : input16.read.StrictlyPositive := by
  exact subtree16.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved14 : input14.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift14 (by decide) (by decide) (by decide)
    (by have h := solved15; rwa [input15, dense_read] at h)
    (by have h := solved16; rwa [input16, dense_read] at h)

private theorem solved10 : input10.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift10 (by decide) (by decide) (by decide)
    (by have h := solved13; rwa [input13, dense_read] at h)
    (by have h := solved14; rwa [input14, dense_read] at h)

private theorem solved7 : input7.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift7 (by decide) (by decide) (by decide)
    (by have h := solved9; rwa [input9, dense_read] at h)
    (by have h := solved10; rwa [input10, dense_read] at h)

private def shift8 : Shift 7 := ⟨4,5,1,1⟩
private def input17 : Dense 7 := dense (shift8.tensor input8.read)
private def input18 : Dense 7 := dense (shift8.reverse.tensor input8.read)

private def subtree17 : Subdivision 7 :=
  .split ⟨3,5,1,1⟩
    (.split ⟨1,5,1,2⟩
      (.split ⟨5,6,2,1⟩
        (.split ⟨4,6,1,1⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨4,6,1,1⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨0,3,1,2⟩
      (.split ⟨3,4,2,1⟩
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨4,6,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved17 : input17.read.StrictlyPositive := by
  exact subtree17.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift18 : Shift 7 := ⟨3,4,1,1⟩
private def input19 : Dense 7 := dense (shift18.tensor input18.read)
private def input20 : Dense 7 := dense (shift18.reverse.tensor input18.read)

private def shift19 : Shift 7 := ⟨0,4,1,2⟩
private def input21 : Dense 7 := dense (shift19.tensor input19.read)
private def input22 : Dense 7 := dense (shift19.reverse.tensor input19.read)

private def subtree21 : Subdivision 7 :=
  .split ⟨2,4,1,2⟩
    (.split ⟨4,6,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨0,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨5,6,1,1⟩
      (.split ⟨0,2,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨0,2,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved21 : input21.read.StrictlyPositive := by
  exact subtree21.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree22 : Subdivision 7 :=
  .split ⟨0,3,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,4,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨5,6,1,1⟩
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,4,2,1⟩
        (.leaf)
        (.leaf)))

private theorem solved22 : input22.read.StrictlyPositive := by
  exact subtree22.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved19 : input19.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift19 (by decide) (by decide) (by decide)
    (by have h := solved21; rwa [input21, dense_read] at h)
    (by have h := solved22; rwa [input22, dense_read] at h)

private def subtree20 : Subdivision 7 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨3,5,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.leaf))
    (.split ⟨0,4,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved20 : input20.read.StrictlyPositive := by
  exact subtree20.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved18 : input18.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift18 (by decide) (by decide) (by decide)
    (by have h := solved19; rwa [input19, dense_read] at h)
    (by have h := solved20; rwa [input20, dense_read] at h)

private theorem solved8 : input8.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift8 (by decide) (by decide) (by decide)
    (by have h := solved17; rwa [input17, dense_read] at h)
    (by have h := solved18; rwa [input18, dense_read] at h)

private theorem solved5 : input5.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift5 (by decide) (by decide) (by decide)
    (by have h := solved7; rwa [input7, dense_read] at h)
    (by have h := solved8; rwa [input8, dense_read] at h)

private def shift6 : Shift 7 := ⟨3,6,1,1⟩
private def input23 : Dense 7 := dense (shift6.tensor input6.read)
private def input24 : Dense 7 := dense (shift6.reverse.tensor input6.read)

private def shift23 : Shift 7 := ⟨4,6,1,1⟩
private def input25 : Dense 7 := dense (shift23.tensor input23.read)
private def input26 : Dense 7 := dense (shift23.reverse.tensor input23.read)

private def subtree25 : Subdivision 7 :=
  .split ⟨2,6,1,1⟩
    (.split ⟨1,6,1,2⟩
      (.split ⟨5,6,1,2⟩
        (.leaf)
        (.split ⟨4,5,1,1⟩
          (.split ⟨1,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨0,2,1,2⟩
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨4,5,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved25 : input25.read.StrictlyPositive := by
  exact subtree25.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift26 : Shift 7 := ⟨2,4,1,1⟩
private def input27 : Dense 7 := dense (shift26.tensor input26.read)
private def input28 : Dense 7 := dense (shift26.reverse.tensor input26.read)

private def shift27 : Shift 7 := ⟨0,4,1,2⟩
private def input29 : Dense 7 := dense (shift27.tensor input27.read)
private def input30 : Dense 7 := dense (shift27.reverse.tensor input27.read)

private def subtree29 : Subdivision 7 :=
  .split ⟨3,4,1,2⟩
    (.split ⟨4,5,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨0,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.leaf))
    (.split ⟨5,6,1,1⟩
      (.split ⟨0,3,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨0,3,1,2⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))

private theorem solved29 : input29.read.StrictlyPositive := by
  exact subtree29.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree30 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,4,2,1⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨5,6,1,1⟩
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,4,2,1⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved30 : input30.read.StrictlyPositive := by
  exact subtree30.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved27 : input27.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift27 (by decide) (by decide) (by decide)
    (by have h := solved29; rwa [input29, dense_read] at h)
    (by have h := solved30; rwa [input30, dense_read] at h)

private def subtree28 : Subdivision 7 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨2,6,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.leaf))
    (.split ⟨0,4,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved28 : input28.read.StrictlyPositive := by
  exact subtree28.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved26 : input26.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift26 (by decide) (by decide) (by decide)
    (by have h := solved27; rwa [input27, dense_read] at h)
    (by have h := solved28; rwa [input28, dense_read] at h)

private theorem solved23 : input23.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift23 (by decide) (by decide) (by decide)
    (by have h := solved25; rwa [input25, dense_read] at h)
    (by have h := solved26; rwa [input26, dense_read] at h)

private def shift24 : Shift 7 := ⟨2,3,1,1⟩
private def input31 : Dense 7 := dense (shift24.tensor input24.read)
private def input32 : Dense 7 := dense (shift24.reverse.tensor input24.read)

private def shift31 : Shift 7 := ⟨3,4,1,1⟩
private def input33 : Dense 7 := dense (shift31.tensor input31.read)
private def input34 : Dense 7 := dense (shift31.reverse.tensor input31.read)

private def shift33 : Shift 7 := ⟨0,4,1,2⟩
private def input35 : Dense 7 := dense (shift33.tensor input33.read)
private def input36 : Dense 7 := dense (shift33.reverse.tensor input33.read)

private def subtree35 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨0,5,1,2⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨0,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨4,6,2,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved35 : input35.read.StrictlyPositive := by
  exact subtree35.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree36 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨4,5,1,2⟩
      (.leaf)
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,3,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))))

private theorem solved36 : input36.read.StrictlyPositive := by
  exact subtree36.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved33 : input33.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift33 (by decide) (by decide) (by decide)
    (by have h := solved35; rwa [input35, dense_read] at h)
    (by have h := solved36; rwa [input36, dense_read] at h)

private def subtree34 : Subdivision 7 :=
  .split ⟨0,3,1,2⟩
    (.leaf)
    (.split ⟨0,2,1,1⟩
      (.leaf)
      (.split ⟨0,4,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved34 : input34.read.StrictlyPositive := by
  exact subtree34.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved31 : input31.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift31 (by decide) (by decide) (by decide)
    (by have h := solved33; rwa [input33, dense_read] at h)
    (by have h := solved34; rwa [input34, dense_read] at h)

private def shift32 : Shift 7 := ⟨2,4,1,1⟩
private def input37 : Dense 7 := dense (shift32.tensor input32.read)
private def input38 : Dense 7 := dense (shift32.reverse.tensor input32.read)

private def shift37 : Shift 7 := ⟨0,4,1,2⟩
private def input39 : Dense 7 := dense (shift37.tensor input37.read)
private def input40 : Dense 7 := dense (shift37.reverse.tensor input37.read)

private def subtree39 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨0,5,1,2⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨0,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨4,6,2,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved39 : input39.read.StrictlyPositive := by
  exact subtree39.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree40 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨4,5,1,2⟩
      (.leaf)
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,3,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))))

private theorem solved40 : input40.read.StrictlyPositive := by
  exact subtree40.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved37 : input37.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift37 (by decide) (by decide) (by decide)
    (by have h := solved39; rwa [input39, dense_read] at h)
    (by have h := solved40; rwa [input40, dense_read] at h)

private def subtree38 : Subdivision 7 :=
  .split ⟨0,2,1,2⟩
    (.leaf)
    (.split ⟨0,3,1,1⟩
      (.leaf)
      (.split ⟨0,4,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved38 : input38.read.StrictlyPositive := by
  exact subtree38.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved32 : input32.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift32 (by decide) (by decide) (by decide)
    (by have h := solved37; rwa [input37, dense_read] at h)
    (by have h := solved38; rwa [input38, dense_read] at h)

private theorem solved24 : input24.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift24 (by decide) (by decide) (by decide)
    (by have h := solved31; rwa [input31, dense_read] at h)
    (by have h := solved32; rwa [input32, dense_read] at h)

private theorem solved6 : input6.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift6 (by decide) (by decide) (by decide)
    (by have h := solved23; rwa [input23, dense_read] at h)
    (by have h := solved24; rwa [input24, dense_read] at h)

theorem solved3 : input3.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift3 (by decide) (by decide) (by decide)
    (by have h := solved5; rwa [input5, dense_read] at h)
    (by have h := solved6; rwa [input6, dense_read] at h)

def shift4 : Shift 7 := ⟨5,6,1,1⟩
def input41 : Dense 7 := dense (shift4.tensor input4.read)
def input42 : Dense 7 := dense (shift4.reverse.tensor input4.read)

private def shift41 : Shift 7 := ⟨3,6,1,1⟩
private def input43 : Dense 7 := dense (shift41.tensor input41.read)
private def input44 : Dense 7 := dense (shift41.reverse.tensor input41.read)

private def subtree43 : Subdivision 7 :=
  .split ⟨1,2,1,1⟩
    (.split ⟨2,6,1,1⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,2,1,2⟩
        (.split ⟨2,5,2,1⟩
          (.split ⟨4,5,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,6,1,1⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,5,2,1⟩
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved43 : input43.read.StrictlyPositive := by
  exact subtree43.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift44 : Shift 7 := ⟨0,2,1,2⟩
private def input45 : Dense 7 := dense (shift44.tensor input44.read)
private def input46 : Dense 7 := dense (shift44.reverse.tensor input44.read)

private def subtree45 : Subdivision 7 :=
  .split ⟨1,5,2,1⟩
    (.split ⟨2,5,2,1⟩
      (.split ⟨3,5,2,1⟩
        (.split ⟨4,5,1,1⟩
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
      (.leaf))

private theorem solved45 : input45.read.StrictlyPositive := by
  exact subtree45.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree46 : Subdivision 7 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨1,5,2,1⟩
      (.split ⟨3,5,2,1⟩
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,3,1,4⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,5,2,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨2,3,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,3,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,3,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved46 : input46.read.StrictlyPositive := by
  exact subtree46.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved44 : input44.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift44 (by decide) (by decide) (by decide)
    (by have h := solved45; rwa [input45, dense_read] at h)
    (by have h := solved46; rwa [input46, dense_read] at h)

theorem solved41 : input41.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift41 (by decide) (by decide) (by decide)
    (by have h := solved43; rwa [input43, dense_read] at h)
    (by have h := solved44; rwa [input44, dense_read] at h)

def shift42 : Shift 7 := ⟨2,5,1,1⟩
def input47 : Dense 7 := dense (shift42.tensor input42.read)
def input48 : Dense 7 := dense (shift42.reverse.tensor input42.read)

end Row7

end SevenCoupon
