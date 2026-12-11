/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8/Part1
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8.type8_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8/Part1.solved3
   digest: Checked subdivision branches for covering type 8. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision

/-! Exact subdivision for covering type 8. -/

namespace SevenCoupon
namespace Row8

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def input0 : Dense 7 := dense (coverType 8).tensor

def shift0 : Shift 7 := ⟨0,1,1,1⟩
def input1 : Dense 7 := dense (shift0.tensor input0.read)
def input2 : Dense 7 := dense (shift0.reverse.tensor input0.read)

def shift1 : Shift 7 := ⟨3,6,1,1⟩
def input3 : Dense 7 := dense (shift1.tensor input1.read)
def input4 : Dense 7 := dense (shift1.reverse.tensor input1.read)

private def shift3 : Shift 7 := ⟨1,4,1,1⟩
private def input5 : Dense 7 := dense (shift3.tensor input3.read)
private def input6 : Dense 7 := dense (shift3.reverse.tensor input3.read)

private def shift5 : Shift 7 := ⟨2,4,1,1⟩
private def input7 : Dense 7 := dense (shift5.tensor input5.read)
private def input8 : Dense 7 := dense (shift5.reverse.tensor input5.read)

private def shift7 : Shift 7 := ⟨4,5,1,1⟩
private def input9 : Dense 7 := dense (shift7.tensor input7.read)
private def input10 : Dense 7 := dense (shift7.reverse.tensor input7.read)

private def shift9 : Shift 7 := ⟨2,5,1,2⟩
private def input11 : Dense 7 := dense (shift9.tensor input9.read)
private def input12 : Dense 7 := dense (shift9.reverse.tensor input9.read)

private def shift11 : Shift 7 := ⟨5,6,1,1⟩
private def input13 : Dense 7 := dense (shift11.tensor input11.read)
private def input14 : Dense 7 := dense (shift11.reverse.tensor input11.read)

private def subtree13 : Subdivision 7 :=
  .split ⟨1,6,1,2⟩
    (.split ⟨2,6,1,4⟩
      (.leaf)
      (.split ⟨2,3,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,5,1,1⟩
      (.split ⟨2,3,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨2,3,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved13 : input13.read.StrictlyPositive := by
  exact subtree13.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree14 : Subdivision 7 :=
  .split ⟨1,5,1,2⟩
    (.split ⟨3,5,1,2⟩
      (.leaf)
      (.split ⟨1,3,1,2⟩
        (.split ⟨2,3,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨2,3,1,2⟩
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,3,1,2⟩
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved14 : input14.read.StrictlyPositive := by
  exact subtree14.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved11 : input11.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift11 (by decide) (by decide) (by decide)
    (by have h := solved13; rwa [input13, dense_read] at h)
    (by have h := solved14; rwa [input14, dense_read] at h)

private def subtree12 : Subdivision 7 :=
  .split ⟨2,6,1,2⟩
    (.split ⟨1,6,1,2⟩
      (.split ⟨5,6,1,4⟩
        (.leaf)
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,5,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,2,1,1⟩
      (.split ⟨3,5,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,5,2,1⟩
        (.leaf)
        (.leaf)))

private theorem solved12 : input12.read.StrictlyPositive := by
  exact subtree12.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved9 : input9.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift9 (by decide) (by decide) (by decide)
    (by have h := solved11; rwa [input11, dense_read] at h)
    (by have h := solved12; rwa [input12, dense_read] at h)

private def subtree10 : Subdivision 7 :=
  .split ⟨4,6,1,1⟩
    (.split ⟨2,6,1,2⟩
      (.split ⟨1,6,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨0,2,1,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,4,1,2⟩
      (.leaf)
      (.split ⟨0,2,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved10 : input10.read.StrictlyPositive := by
  exact subtree10.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved7 : input7.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift7 (by decide) (by decide) (by decide)
    (by have h := solved9; rwa [input9, dense_read] at h)
    (by have h := solved10; rwa [input10, dense_read] at h)

private def shift8 : Shift 7 := ⟨2,6,1,1⟩
private def input15 : Dense 7 := dense (shift8.tensor input8.read)
private def input16 : Dense 7 := dense (shift8.reverse.tensor input8.read)

private def shift15 : Shift 7 := ⟨4,5,1,2⟩
private def input17 : Dense 7 := dense (shift15.tensor input15.read)
private def input18 : Dense 7 := dense (shift15.reverse.tensor input15.read)

private def shift17 : Shift 7 := ⟨5,6,1,1⟩
private def input19 : Dense 7 := dense (shift17.tensor input17.read)
private def input20 : Dense 7 := dense (shift17.reverse.tensor input17.read)

private def subtree19 : Subdivision 7 :=
  .split ⟨1,6,1,2⟩
    (.split ⟨4,6,1,4⟩
      (.leaf)
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,5,1,1⟩
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.leaf)))

private theorem solved19 : input19.read.StrictlyPositive := by
  exact subtree19.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree20 : Subdivision 7 :=
  .split ⟨1,5,1,2⟩
    (.split ⟨3,5,1,2⟩
      (.leaf)
      (.split ⟨1,3,1,2⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved20 : input20.read.StrictlyPositive := by
  exact subtree20.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved17 : input17.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift17 (by decide) (by decide) (by decide)
    (by have h := solved19; rwa [input19, dense_read] at h)
    (by have h := solved20; rwa [input20, dense_read] at h)

private def subtree18 : Subdivision 7 :=
  .split ⟨4,6,1,2⟩
    (.split ⟨1,6,1,2⟩
      (.split ⟨5,6,1,4⟩
        (.leaf)
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,5,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,4,1,1⟩
      (.split ⟨3,5,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,5,2,1⟩
        (.leaf)
        (.leaf)))

private theorem solved18 : input18.read.StrictlyPositive := by
  exact subtree18.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved15 : input15.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift15 (by decide) (by decide) (by decide)
    (by have h := solved17; rwa [input17, dense_read] at h)
    (by have h := solved18; rwa [input18, dense_read] at h)

private def shift16 : Shift 7 := ⟨2,5,1,1⟩
private def input21 : Dense 7 := dense (shift16.tensor input16.read)
private def input22 : Dense 7 := dense (shift16.reverse.tensor input16.read)

private def subtree21 : Subdivision 7 :=
  .split ⟨4,5,1,2⟩
    (.split ⟨1,5,1,2⟩
      (.split ⟨3,5,1,2⟩
        (.leaf)
        (.split ⟨2,3,1,1⟩
          (.split ⟨1,3,1,2⟩
            (.split ⟨3,4,2,1⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf)))
      (.split ⟨2,3,1,1⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨3,5,2,1⟩
            (.leaf)
            (.leaf)))
        (.leaf)))
    (.split ⟨0,4,1,1⟩
      (.split ⟨2,3,1,1⟩
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,3,1,1⟩
        (.split ⟨3,5,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved21 : input21.read.StrictlyPositive := by
  exact subtree21.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree22 : Subdivision 7 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨2,3,2,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.leaf))
    (.split ⟨0,4,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨2,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨2,3,1,2⟩
          (.leaf)
          (.leaf))))

private theorem solved22 : input22.read.StrictlyPositive := by
  exact subtree22.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved16 : input16.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift16 (by decide) (by decide) (by decide)
    (by have h := solved21; rwa [input21, dense_read] at h)
    (by have h := solved22; rwa [input22, dense_read] at h)

private theorem solved8 : input8.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift8 (by decide) (by decide) (by decide)
    (by have h := solved15; rwa [input15, dense_read] at h)
    (by have h := solved16; rwa [input16, dense_read] at h)

private theorem solved5 : input5.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift5 (by decide) (by decide) (by decide)
    (by have h := solved7; rwa [input7, dense_read] at h)
    (by have h := solved8; rwa [input8, dense_read] at h)

private def shift6 : Shift 7 := ⟨2,6,1,1⟩
private def input23 : Dense 7 := dense (shift6.tensor input6.read)
private def input24 : Dense 7 := dense (shift6.reverse.tensor input6.read)

private def shift23 : Shift 7 := ⟨1,6,1,1⟩
private def input25 : Dense 7 := dense (shift23.tensor input23.read)
private def input26 : Dense 7 := dense (shift23.reverse.tensor input23.read)

private def subtree25 : Subdivision 7 :=
  .split ⟨5,6,1,1⟩
    (.split ⟨4,6,1,2⟩
      (.leaf)
      (.split ⟨4,5,1,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨3,5,1,2⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.split ⟨3,4,1,2⟩
            (.leaf)
            (.leaf))))
      (.split ⟨4,6,1,1⟩
        (.leaf)
        (.split ⟨4,5,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved25 : input25.read.StrictlyPositive := by
  exact subtree25.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree26 : Subdivision 7 :=
  .split ⟨1,5,1,1⟩
    (.split ⟨3,5,1,2⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨3,4,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,3,1,1⟩
        (.split ⟨4,5,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨4,5,2,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,3,2,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.leaf))
      (.leaf))

private theorem solved26 : input26.read.StrictlyPositive := by
  exact subtree26.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved23 : input23.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift23 (by decide) (by decide) (by decide)
    (by have h := solved25; rwa [input25, dense_read] at h)
    (by have h := solved26; rwa [input26, dense_read] at h)

private def shift24 : Shift 7 := ⟨2,5,1,1⟩
private def input27 : Dense 7 := dense (shift24.tensor input24.read)
private def input28 : Dense 7 := dense (shift24.reverse.tensor input24.read)

private def subtree27 : Subdivision 7 :=
  .split ⟨1,5,1,1⟩
    (.split ⟨3,5,1,2⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨3,4,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,3,1,1⟩
        (.split ⟨2,3,1,1⟩
          (.split ⟨4,5,2,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨4,5,2,1⟩
            (.leaf)
            (.leaf)))
        (.split ⟨4,5,2,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,3,2,1⟩
      (.split ⟨2,3,1,1⟩
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved27 : input27.read.StrictlyPositive := by
  exact subtree27.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree28 : Subdivision 7 :=
  .split ⟨1,2,1,1⟩
    (.split ⟨0,2,1,2⟩
      (.split ⟨2,3,2,1⟩
        (.split ⟨1,3,1,1⟩
          (.split ⟨3,5,1,1⟩
            (.leaf)
            (.split ⟨0,3,1,2⟩
              (.leaf)
              (.leaf)))
          (.leaf))
        (.leaf))
      (.split ⟨1,3,1,1⟩
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf)))
        (.leaf)))
    (.split ⟨1,3,2,1⟩
      (.split ⟨2,3,1,1⟩
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved28 : input28.read.StrictlyPositive := by
  exact subtree28.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved24 : input24.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift24 (by decide) (by decide) (by decide)
    (by have h := solved27; rwa [input27, dense_read] at h)
    (by have h := solved28; rwa [input28, dense_read] at h)

private theorem solved6 : input6.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift6 (by decide) (by decide) (by decide)
    (by have h := solved23; rwa [input23, dense_read] at h)
    (by have h := solved24; rwa [input24, dense_read] at h)

theorem solved3 : input3.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift3 (by decide) (by decide) (by decide)
    (by have h := solved5; rwa [input5, dense_read] at h)
    (by have h := solved6; rwa [input6, dense_read] at h)

def shift4 : Shift 7 := ⟨4,5,1,1⟩
def input29 : Dense 7 := dense (shift4.tensor input4.read)
def input30 : Dense 7 := dense (shift4.reverse.tensor input4.read)

def shift29 : Shift 7 := ⟨3,5,1,1⟩
def input31 : Dense 7 := dense (shift29.tensor input29.read)
def input32 : Dense 7 := dense (shift29.reverse.tensor input29.read)

private def shift31 : Shift 7 := ⟨2,5,1,1⟩
private def input33 : Dense 7 := dense (shift31.tensor input31.read)
private def input34 : Dense 7 := dense (shift31.reverse.tensor input31.read)

private def subtree33 : Subdivision 7 :=
  .split ⟨1,5,1,1⟩
    (.split ⟨5,6,2,1⟩
      (.split ⟨1,6,1,1⟩
        (.split ⟨2,6,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,4,2,1⟩
      (.split ⟨2,6,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,6,2,1⟩
        (.split ⟨2,6,1,1⟩
          (.split ⟨5,6,1,1⟩
            (.split ⟨4,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf)))

private theorem solved33 : input33.read.StrictlyPositive := by
  exact subtree33.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift34 : Shift 7 := ⟨1,2,1,1⟩
private def input35 : Dense 7 := dense (shift34.tensor input34.read)
private def input36 : Dense 7 := dense (shift34.reverse.tensor input34.read)

private def shift35 : Shift 7 := ⟨0,2,1,2⟩
private def input37 : Dense 7 := dense (shift35.tensor input35.read)
private def input38 : Dense 7 := dense (shift35.reverse.tensor input35.read)

private def shift37 : Shift 7 := ⟨2,4,2,1⟩
private def input39 : Dense 7 := dense (shift37.tensor input37.read)
private def input40 : Dense 7 := dense (shift37.reverse.tensor input37.read)

private def subtree39 : Subdivision 7 :=
  .split ⟨1,4,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨0,4,1,2⟩
        (.split ⟨2,6,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨0,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.split ⟨1,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf)))
      (.split ⟨0,4,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨0,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.split ⟨4,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved39 : input39.read.StrictlyPositive := by
  exact subtree39.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree40 : Subdivision 7 :=
  .split ⟨2,6,2,1⟩
    (.split ⟨1,6,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨0,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved40 : input40.read.StrictlyPositive := by
  exact subtree40.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved37 : input37.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift37 (by decide) (by decide) (by decide)
    (by have h := solved39; rwa [input39, dense_read] at h)
    (by have h := solved40; rwa [input40, dense_read] at h)

private def subtree38 : Subdivision 7 :=
  .split ⟨1,4,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨2,4,1,2⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨2,4,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨2,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved38 : input38.read.StrictlyPositive := by
  exact subtree38.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved35 : input35.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift35 (by decide) (by decide) (by decide)
    (by have h := solved37; rwa [input37, dense_read] at h)
    (by have h := solved38; rwa [input38, dense_read] at h)

private def subtree36 : Subdivision 7 :=
  .split ⟨1,4,2,1⟩
    (.split ⟨2,4,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨2,6,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.split ⟨1,6,1,2⟩
            (.split ⟨4,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,2,1⟩
      (.split ⟨2,6,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved36 : input36.read.StrictlyPositive := by
  exact subtree36.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved34 : input34.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift34 (by decide) (by decide) (by decide)
    (by have h := solved35; rwa [input35, dense_read] at h)
    (by have h := solved36; rwa [input36, dense_read] at h)

theorem solved31 : input31.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift31 (by decide) (by decide) (by decide)
    (by have h := solved33; rwa [input33, dense_read] at h)
    (by have h := solved34; rwa [input34, dense_read] at h)

def shift32 : Shift 7 := ⟨1,3,1,1⟩
def input41 : Dense 7 := dense (shift32.tensor input32.read)
def input42 : Dense 7 := dense (shift32.reverse.tensor input32.read)

private def shift41 : Shift 7 := ⟨2,3,1,1⟩
private def input43 : Dense 7 := dense (shift41.tensor input41.read)
private def input44 : Dense 7 := dense (shift41.reverse.tensor input41.read)

private def subtree43 : Subdivision 7 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨3,4,2,1⟩
      (.split ⟨1,4,1,1⟩
        (.split ⟨2,4,1,1⟩
          (.split ⟨0,4,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨0,2,1,1⟩
      (.split ⟨1,4,1,1⟩
        (.split ⟨2,4,1,1⟩
          (.split ⟨3,4,1,2⟩
            (.split ⟨0,4,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,4,1,1⟩
        (.split ⟨3,4,1,2⟩
          (.split ⟨2,4,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))

private theorem solved43 : input43.read.StrictlyPositive := by
  exact subtree43.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift44 : Shift 7 := ⟨0,2,1,2⟩
private def input45 : Dense 7 := dense (shift44.tensor input44.read)
private def input46 : Dense 7 := dense (shift44.reverse.tensor input44.read)

private def subtree45 : Subdivision 7 :=
  .split ⟨2,4,2,1⟩
    (.split ⟨1,4,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.split ⟨0,4,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,6,1,2⟩
            (.split ⟨2,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf)))
        (.split ⟨0,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨0,6,1,2⟩
        (.split ⟨2,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨2,6,2,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved45 : input45.read.StrictlyPositive := by
  exact subtree45.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree46 : Subdivision 7 :=
  .split ⟨0,3,1,1⟩
    (.split ⟨1,4,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.split ⟨2,4,1,2⟩
          (.split ⟨0,4,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf)))
        (.split ⟨2,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,6,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,4,1,1⟩
      (.split ⟨2,4,1,2⟩
        (.split ⟨3,4,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,6,1,2⟩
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

def shift42 : Shift 7 := ⟨1,2,1,1⟩
def input47 : Dense 7 := dense (shift42.tensor input42.read)
def input48 : Dense 7 := dense (shift42.reverse.tensor input42.read)

end Row8

end SevenCoupon
