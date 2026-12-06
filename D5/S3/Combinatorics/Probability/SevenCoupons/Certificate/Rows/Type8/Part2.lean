/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8/Part2
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8.type8_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8/Part2.solved1
   digest: Checked subdivision branches for covering type 8. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type8.Part1

/-! Exact subdivision for covering type 8. -/

namespace SevenCoupon
namespace Row8

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def shift47 : Shift 7 := ⟨0,2,1,2⟩
private def input49 : Dense 7 := dense (shift47.tensor input47.read)
private def input50 : Dense 7 := dense (shift47.reverse.tensor input47.read)

private def shift49 : Shift 7 := ⟨2,4,2,1⟩
private def input51 : Dense 7 := dense (shift49.tensor input49.read)
private def input52 : Dense 7 := dense (shift49.reverse.tensor input49.read)

private def subtree51 : Subdivision 7 :=
  .split ⟨1,4,1,1⟩
    (.split ⟨3,4,1,1⟩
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
      (.split ⟨0,6,1,2⟩
        (.split ⟨2,6,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨2,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved51 : input51.read.StrictlyPositive := by
  exact subtree51.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree52 : Subdivision 7 :=
  .split ⟨2,6,2,1⟩
    (.split ⟨1,6,1,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved52 : input52.read.StrictlyPositive := by
  exact subtree52.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved49 : input49.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift49 (by decide) (by decide) (by decide)
    (by have h := solved51; rwa [input51, dense_read] at h)
    (by have h := solved52; rwa [input52, dense_read] at h)

private def subtree50 : Subdivision 7 :=
  .split ⟨1,4,1,1⟩
    (.split ⟨3,4,1,1⟩
      (.split ⟨2,4,1,2⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨2,6,1,2⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨2,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved50 : input50.read.StrictlyPositive := by
  exact subtree50.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved47 : input47.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift47 (by decide) (by decide) (by decide)
    (by have h := solved49; rwa [input49, dense_read] at h)
    (by have h := solved50; rwa [input50, dense_read] at h)

private def subtree48 : Subdivision 7 :=
  .split ⟨1,4,2,1⟩
    (.split ⟨2,4,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨2,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,2,1⟩
      (.split ⟨2,6,1,1⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved48 : input48.read.StrictlyPositive := by
  exact subtree48.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved42 : input42.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift42 (by decide) (by decide) (by decide)
    (by have h := solved47; rwa [input47, dense_read] at h)
    (by have h := solved48; rwa [input48, dense_read] at h)

private theorem solved32 : input32.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift32 (by decide) (by decide) (by decide)
    (by have h := solved41; rwa [input41, dense_read] at h)
    (by have h := solved42; rwa [input42, dense_read] at h)

private theorem solved29 : input29.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift29 (by decide) (by decide) (by decide)
    (by have h := solved31; rwa [input31, dense_read] at h)
    (by have h := solved32; rwa [input32, dense_read] at h)

private def shift30 : Shift 7 := ⟨1,4,1,1⟩
private def input53 : Dense 7 := dense (shift30.tensor input30.read)
private def input54 : Dense 7 := dense (shift30.reverse.tensor input30.read)

private def shift53 : Shift 7 := ⟨2,4,1,1⟩
private def input55 : Dense 7 := dense (shift53.tensor input53.read)
private def input56 : Dense 7 := dense (shift53.reverse.tensor input53.read)

private def subtree55 : Subdivision 7 :=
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

private theorem solved55 : input55.read.StrictlyPositive := by
  exact subtree55.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift56 : Shift 7 := ⟨2,3,1,1⟩
private def input57 : Dense 7 := dense (shift56.tensor input56.read)
private def input58 : Dense 7 := dense (shift56.reverse.tensor input56.read)

private def subtree57 : Subdivision 7 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨3,5,2,1⟩
      (.split ⟨2,5,1,1⟩
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨0,2,1,1⟩
      (.split ⟨2,5,1,1⟩
        (.split ⟨3,5,1,2⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨0,4,1,1⟩
        (.split ⟨3,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨3,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))

private theorem solved57 : input57.read.StrictlyPositive := by
  exact subtree57.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift58 : Shift 7 := ⟨0,2,1,2⟩
private def input59 : Dense 7 := dense (shift58.tensor input58.read)
private def input60 : Dense 7 := dense (shift58.reverse.tensor input58.read)

private def subtree59 : Subdivision 7 :=
  .split ⟨2,5,2,1⟩
    (.split ⟨3,5,1,1⟩
      (.split ⟨0,5,1,2⟩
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
    (.split ⟨2,6,2,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved59 : input59.read.StrictlyPositive := by
  exact subtree59.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree60 : Subdivision 7 :=
  .split ⟨0,3,1,1⟩
    (.split ⟨3,5,1,1⟩
      (.split ⟨2,5,1,2⟩
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,6,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,4,1,1⟩
      (.split ⟨2,5,1,2⟩
        (.split ⟨3,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,5,1,2⟩
        (.split ⟨3,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.leaf)
          (.leaf))))

private theorem solved60 : input60.read.StrictlyPositive := by
  exact subtree60.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved58 : input58.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift58 (by decide) (by decide) (by decide)
    (by have h := solved59; rwa [input59, dense_read] at h)
    (by have h := solved60; rwa [input60, dense_read] at h)

private theorem solved56 : input56.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift56 (by decide) (by decide) (by decide)
    (by have h := solved57; rwa [input57, dense_read] at h)
    (by have h := solved58; rwa [input58, dense_read] at h)

private theorem solved53 : input53.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift53 (by decide) (by decide) (by decide)
    (by have h := solved55; rwa [input55, dense_read] at h)
    (by have h := solved56; rwa [input56, dense_read] at h)

private def shift54 : Shift 7 := ⟨1,3,1,1⟩
private def input61 : Dense 7 := dense (shift54.tensor input54.read)
private def input62 : Dense 7 := dense (shift54.reverse.tensor input54.read)

private def shift61 : Shift 7 := ⟨2,3,1,1⟩
private def input63 : Dense 7 := dense (shift61.tensor input61.read)
private def input64 : Dense 7 := dense (shift61.reverse.tensor input61.read)

private def subtree63 : Subdivision 7 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨3,5,2,1⟩
      (.split ⟨1,5,1,1⟩
        (.split ⟨2,5,1,1⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨0,2,1,1⟩
      (.split ⟨1,5,1,1⟩
        (.split ⟨2,5,1,1⟩
          (.split ⟨3,5,1,2⟩
            (.split ⟨0,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,5,1,1⟩
        (.split ⟨3,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))

private theorem solved63 : input63.read.StrictlyPositive := by
  exact subtree63.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift64 : Shift 7 := ⟨0,2,1,2⟩
private def input65 : Dense 7 := dense (shift64.tensor input64.read)
private def input66 : Dense 7 := dense (shift64.reverse.tensor input64.read)

private def subtree65 : Subdivision 7 :=
  .split ⟨2,5,2,1⟩
    (.split ⟨1,5,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.split ⟨0,5,1,2⟩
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
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved65 : input65.read.StrictlyPositive := by
  exact subtree65.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree66 : Subdivision 7 :=
  .split ⟨0,3,1,1⟩
    (.split ⟨1,5,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.split ⟨2,5,1,2⟩
          (.split ⟨0,5,1,2⟩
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
    (.split ⟨1,5,1,1⟩
      (.split ⟨2,5,1,2⟩
        (.split ⟨3,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,6,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved66 : input66.read.StrictlyPositive := by
  exact subtree66.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved64 : input64.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift64 (by decide) (by decide) (by decide)
    (by have h := solved65; rwa [input65, dense_read] at h)
    (by have h := solved66; rwa [input66, dense_read] at h)

private theorem solved61 : input61.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift61 (by decide) (by decide) (by decide)
    (by have h := solved63; rwa [input63, dense_read] at h)
    (by have h := solved64; rwa [input64, dense_read] at h)

private def shift62 : Shift 7 := ⟨1,2,1,1⟩
private def input67 : Dense 7 := dense (shift62.tensor input62.read)
private def input68 : Dense 7 := dense (shift62.reverse.tensor input62.read)

private def shift67 : Shift 7 := ⟨0,2,1,2⟩
private def input69 : Dense 7 := dense (shift67.tensor input67.read)
private def input70 : Dense 7 := dense (shift67.reverse.tensor input67.read)

private def shift69 : Shift 7 := ⟨2,5,2,1⟩
private def input71 : Dense 7 := dense (shift69.tensor input69.read)
private def input72 : Dense 7 := dense (shift69.reverse.tensor input69.read)

private def subtree71 : Subdivision 7 :=
  .split ⟨1,5,1,1⟩
    (.split ⟨3,5,1,1⟩
      (.split ⟨0,5,1,2⟩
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
      (.split ⟨0,6,1,2⟩
        (.split ⟨2,6,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨2,6,1,2⟩
          (.split ⟨5,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved71 : input71.read.StrictlyPositive := by
  exact subtree71.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree72 : Subdivision 7 :=
  .split ⟨2,6,2,1⟩
    (.split ⟨1,6,1,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved72 : input72.read.StrictlyPositive := by
  exact subtree72.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved69 : input69.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift69 (by decide) (by decide) (by decide)
    (by have h := solved71; rwa [input71, dense_read] at h)
    (by have h := solved72; rwa [input72, dense_read] at h)

private def subtree70 : Subdivision 7 :=
  .split ⟨1,5,1,1⟩
    (.split ⟨3,5,1,1⟩
      (.split ⟨2,5,1,2⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,6,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨2,6,1,2⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,1,1⟩
      (.split ⟨2,6,1,2⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved70 : input70.read.StrictlyPositive := by
  exact subtree70.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved67 : input67.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift67 (by decide) (by decide) (by decide)
    (by have h := solved69; rwa [input69, dense_read] at h)
    (by have h := solved70; rwa [input70, dense_read] at h)

private def subtree68 : Subdivision 7 :=
  .split ⟨1,5,2,1⟩
    (.split ⟨2,5,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨2,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨5,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))
    (.split ⟨1,6,2,1⟩
      (.split ⟨2,6,1,1⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved68 : input68.read.StrictlyPositive := by
  exact subtree68.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved62 : input62.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift62 (by decide) (by decide) (by decide)
    (by have h := solved67; rwa [input67, dense_read] at h)
    (by have h := solved68; rwa [input68, dense_read] at h)

private theorem solved54 : input54.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift54 (by decide) (by decide) (by decide)
    (by have h := solved61; rwa [input61, dense_read] at h)
    (by have h := solved62; rwa [input62, dense_read] at h)

private theorem solved30 : input30.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift30 (by decide) (by decide) (by decide)
    (by have h := solved53; rwa [input53, dense_read] at h)
    (by have h := solved54; rwa [input54, dense_read] at h)

private theorem solved4 : input4.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift4 (by decide) (by decide) (by decide)
    (by have h := solved29; rwa [input29, dense_read] at h)
    (by have h := solved30; rwa [input30, dense_read] at h)

theorem solved1 : input1.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift1 (by decide) (by decide) (by decide)
    (by have h := solved3; rwa [input3, dense_read] at h)
    (by have h := solved4; rwa [input4, dense_read] at h)

def shift2 : Shift 7 := ⟨2,6,1,1⟩
def input73 : Dense 7 := dense (shift2.tensor input2.read)
def input74 : Dense 7 := dense (shift2.reverse.tensor input2.read)

def shift73 : Shift 7 := ⟨3,5,1,1⟩
def input75 : Dense 7 := dense (shift73.tensor input73.read)
def input76 : Dense 7 := dense (shift73.reverse.tensor input73.read)

def shift75 : Shift 7 := ⟨4,5,1,1⟩
def input77 : Dense 7 := dense (shift75.tensor input75.read)
def input78 : Dense 7 := dense (shift75.reverse.tensor input75.read)

private def subtree77 : Subdivision 7 :=
  .split ⟨0,5,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨3,6,1,2⟩
        (.leaf)
        (.leaf))
      (.leaf))
    (.split ⟨0,6,1,1⟩
      (.split ⟨3,6,1,2⟩
        (.leaf)
        (.split ⟨0,3,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,2,2,1⟩
        (.split ⟨3,6,1,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf)))
        (.split ⟨0,3,2,1⟩
          (.split ⟨3,6,1,1⟩
            (.leaf)
            (.split ⟨2,3,1,2⟩
              (.leaf)
              (.leaf)))
          (.leaf))))

theorem solved77 : input77.read.StrictlyPositive := by
  exact subtree77.strictSound _ (by decide +kernel) (by decide +kernel)

def shift78 : Shift 7 := ⟨4,6,1,1⟩
def input79 : Dense 7 := dense (shift78.tensor input78.read)
def input80 : Dense 7 := dense (shift78.reverse.tensor input78.read)

private def subtree79 : Subdivision 7 :=
  .split ⟨0,6,1,1⟩
    (.split ⟨3,6,1,2⟩
      (.leaf)
      (.split ⟨0,3,1,1⟩
        (.split ⟨3,4,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨0,2,2,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨3,6,1,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf))))
      (.split ⟨0,3,2,1⟩
        (.split ⟨3,4,1,1⟩
          (.leaf)
          (.split ⟨3,6,1,1⟩
            (.leaf)
            (.split ⟨2,3,1,2⟩
              (.leaf)
              (.leaf))))
        (.leaf)))

theorem solved79 : input79.read.StrictlyPositive := by
  exact subtree79.strictSound _ (by decide +kernel) (by decide +kernel)

def shift80 : Shift 7 := ⟨0,4,1,1⟩
def input81 : Dense 7 := dense (shift80.tensor input80.read)
def input82 : Dense 7 := dense (shift80.reverse.tensor input80.read)

def shift81 : Shift 7 := ⟨1,4,1,2⟩
def input83 : Dense 7 := dense (shift81.tensor input81.read)
def input84 : Dense 7 := dense (shift81.reverse.tensor input81.read)

private def shift83 : Shift 7 := ⟨2,4,1,2⟩
private def input85 : Dense 7 := dense (shift83.tensor input83.read)
private def input86 : Dense 7 := dense (shift83.reverse.tensor input83.read)

private def subtree85 : Subdivision 7 :=
  .split ⟨3,4,1,2⟩
    (.leaf)
    (.split ⟨0,3,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.leaf)
        (.split ⟨1,3,1,2⟩
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.leaf))

private theorem solved85 : input85.read.StrictlyPositive := by
  exact subtree85.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree86 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨1,2,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,2,1,2⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf)))
        (.split ⟨1,3,1,2⟩
          (.split ⟨3,4,2,1⟩
            (.leaf)
            (.split ⟨0,3,1,2⟩
              (.leaf)
              (.leaf)))
          (.leaf))))
    (.split ⟨0,3,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.leaf)
        (.split ⟨1,3,1,2⟩
          (.split ⟨3,4,2,1⟩
            (.leaf)
            (.split ⟨2,3,1,2⟩
              (.leaf)
              (.leaf)))
          (.leaf)))
      (.leaf))

private theorem solved86 : input86.read.StrictlyPositive := by
  exact subtree86.strictSound _ (by decide +kernel) (by decide +kernel)

theorem solved83 : input83.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift83 (by decide) (by decide) (by decide)
    (by have h := solved85; rwa [input85, dense_read] at h)
    (by have h := solved86; rwa [input86, dense_read] at h)

def subtree84 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨2,4,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨2,4,2,1⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf)))
        (.split ⟨0,3,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,3,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.leaf)
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf))))
      (.leaf))

end Row8

end SevenCoupon
