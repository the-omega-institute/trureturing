/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8/Part3
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8.type8_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8/Part3.solved111
   digest: Checked subdivision branches for covering type 8. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type8.Part1
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type8.Part2

/-! Exact subdivision for covering type 8. -/

namespace SevenCoupon
namespace Row8

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private theorem solved84 : input84.read.StrictlyPositive := by
  exact subtree84.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved81 : input81.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift81 (by decide) (by decide) (by decide)
    (by have h := solved83; rwa [input83, dense_read] at h)
    (by have h := solved84; rwa [input84, dense_read] at h)

private def subtree82 : Subdivision 7 :=
  .split ⟨0,2,2,1⟩
    (.split ⟨2,4,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨3,6,1,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.split ⟨2,3,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))))
      (.split ⟨3,6,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.split ⟨3,4,2,1⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨0,3,2,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨3,6,1,1⟩
          (.leaf)
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf))))
      (.leaf))

private theorem solved82 : input82.read.StrictlyPositive := by
  exact subtree82.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved80 : input80.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift80 (by decide) (by decide) (by decide)
    (by have h := solved81; rwa [input81, dense_read] at h)
    (by have h := solved82; rwa [input82, dense_read] at h)

private theorem solved78 : input78.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift78 (by decide) (by decide) (by decide)
    (by have h := solved79; rwa [input79, dense_read] at h)
    (by have h := solved80; rwa [input80, dense_read] at h)

private theorem solved75 : input75.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift75 (by decide) (by decide) (by decide)
    (by have h := solved77; rwa [input77, dense_read] at h)
    (by have h := solved78; rwa [input78, dense_read] at h)

private def shift76 : Shift 7 := ⟨3,6,1,1⟩
private def input87 : Dense 7 := dense (shift76.tensor input76.read)
private def input88 : Dense 7 := dense (shift76.reverse.tensor input76.read)

private def shift87 : Shift 7 := ⟨4,6,1,1⟩
private def input89 : Dense 7 := dense (shift87.tensor input87.read)
private def input90 : Dense 7 := dense (shift87.reverse.tensor input87.read)

private def subtree89 : Subdivision 7 :=
  .split ⟨0,6,1,1⟩
    (.split ⟨5,6,1,2⟩
      (.leaf)
      (.split ⟨0,5,1,1⟩
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨0,2,2,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.leaf)
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf)))
        (.leaf))
      (.split ⟨0,5,2,1⟩
        (.split ⟨4,5,1,1⟩
          (.split ⟨5,6,1,1⟩
            (.leaf)
            (.split ⟨2,5,1,2⟩
              (.leaf)
              (.leaf)))
          (.leaf))
        (.leaf)))

private theorem solved89 : input89.read.StrictlyPositive := by
  exact subtree89.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift90 : Shift 7 := ⟨0,4,1,1⟩
private def input91 : Dense 7 := dense (shift90.tensor input90.read)
private def input92 : Dense 7 := dense (shift90.reverse.tensor input90.read)

private def shift91 : Shift 7 := ⟨1,4,1,2⟩
private def input93 : Dense 7 := dense (shift91.tensor input91.read)
private def input94 : Dense 7 := dense (shift91.reverse.tensor input91.read)

private def shift93 : Shift 7 := ⟨2,4,1,2⟩
private def input95 : Dense 7 := dense (shift93.tensor input93.read)
private def input96 : Dense 7 := dense (shift93.reverse.tensor input93.read)

private def subtree95 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨0,5,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨1,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.leaf))
    (.leaf)

private theorem solved95 : input95.read.StrictlyPositive := by
  exact subtree95.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree96 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨1,2,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,2,1,2⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.split ⟨0,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))))
    (.split ⟨0,5,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.split ⟨2,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf)))
      (.leaf))

private theorem solved96 : input96.read.StrictlyPositive := by
  exact subtree96.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved93 : input93.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift93 (by decide) (by decide) (by decide)
    (by have h := solved95; rwa [input95, dense_read] at h)
    (by have h := solved96; rwa [input96, dense_read] at h)

private def subtree94 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨2,4,2,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,5,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨4,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.leaf))

private theorem solved94 : input94.read.StrictlyPositive := by
  exact subtree94.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved91 : input91.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift91 (by decide) (by decide) (by decide)
    (by have h := solved93; rwa [input93, dense_read] at h)
    (by have h := solved94; rwa [input94, dense_read] at h)

private def subtree92 : Subdivision 7 :=
  .split ⟨0,2,2,1⟩
    (.split ⟨2,4,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.leaf)
          (.split ⟨0,5,1,2⟩
            (.split ⟨2,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf)))
        (.leaf))
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨0,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨0,5,2,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.leaf)
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf)))
        (.leaf))
      (.leaf))

private theorem solved92 : input92.read.StrictlyPositive := by
  exact subtree92.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved90 : input90.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift90 (by decide) (by decide) (by decide)
    (by have h := solved91; rwa [input91, dense_read] at h)
    (by have h := solved92; rwa [input92, dense_read] at h)

private theorem solved87 : input87.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift87 (by decide) (by decide) (by decide)
    (by have h := solved89; rwa [input89, dense_read] at h)
    (by have h := solved90; rwa [input90, dense_read] at h)

private def shift88 : Shift 7 := ⟨0,3,1,1⟩
private def input97 : Dense 7 := dense (shift88.tensor input88.read)
private def input98 : Dense 7 := dense (shift88.reverse.tensor input88.read)

private def shift97 : Shift 7 := ⟨3,4,1,1⟩
private def input99 : Dense 7 := dense (shift97.tensor input97.read)
private def input100 : Dense 7 := dense (shift97.reverse.tensor input97.read)

private def shift99 : Shift 7 := ⟨1,4,1,2⟩
private def input101 : Dense 7 := dense (shift99.tensor input99.read)
private def input102 : Dense 7 := dense (shift99.reverse.tensor input99.read)

private def subtree101 : Subdivision 7 :=
  .split ⟨2,4,1,2⟩
    (.split ⟨4,5,2,1⟩
      (.split ⟨1,5,1,2⟩
        (.split ⟨2,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨0,2,1,1⟩
      (.split ⟨2,3,1,1⟩
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,2,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,5,1,2⟩
            (.split ⟨4,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))))
      (.split ⟨1,5,1,2⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved101 : input101.read.StrictlyPositive := by
  exact subtree101.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree102 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨1,3,1,1⟩
      (.split ⟨2,3,1,1⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,4,2,1⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf))))
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,3,2,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,3,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved102 : input102.read.StrictlyPositive := by
  exact subtree102.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved99 : input99.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift99 (by decide) (by decide) (by decide)
    (by have h := solved101; rwa [input101, dense_read] at h)
    (by have h := solved102; rwa [input102, dense_read] at h)

private def subtree100 : Subdivision 7 :=
  .split ⟨1,3,1,2⟩
    (.split ⟨2,3,1,2⟩
      (.leaf)
      (.split ⟨0,2,1,1⟩
        (.split ⟨2,4,1,1⟩
          (.leaf)
          (.split ⟨1,2,1,2⟩
            (.leaf)
            (.leaf)))
        (.leaf)))
    (.split ⟨0,2,1,1⟩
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
            (.leaf))))
      (.split ⟨1,4,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved100 : input100.read.StrictlyPositive := by
  exact subtree100.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved97 : input97.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift97 (by decide) (by decide) (by decide)
    (by have h := solved99; rwa [input99, dense_read] at h)
    (by have h := solved100; rwa [input100, dense_read] at h)

private def shift98 : Shift 7 := ⟨0,4,1,1⟩
private def input103 : Dense 7 := dense (shift98.tensor input98.read)
private def input104 : Dense 7 := dense (shift98.reverse.tensor input98.read)

private def shift103 : Shift 7 := ⟨1,4,1,2⟩
private def input105 : Dense 7 := dense (shift103.tensor input103.read)
private def input106 : Dense 7 := dense (shift103.reverse.tensor input103.read)

private def shift105 : Shift 7 := ⟨2,4,1,2⟩
private def input107 : Dense 7 := dense (shift105.tensor input105.read)
private def input108 : Dense 7 := dense (shift105.reverse.tensor input105.read)

private def subtree107 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨0,5,1,1⟩
      (.split ⟨1,5,1,2⟩
        (.split ⟨2,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved107 : input107.read.StrictlyPositive := by
  exact subtree107.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree108 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨2,3,1,1⟩
      (.split ⟨1,5,1,2⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,2,1,2⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.split ⟨0,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))))
    (.split ⟨0,5,1,1⟩
      (.split ⟨1,5,1,2⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨2,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved108 : input108.read.StrictlyPositive := by
  exact subtree108.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved105 : input105.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift105 (by decide) (by decide) (by decide)
    (by have h := solved107; rwa [input107, dense_read] at h)
    (by have h := solved108; rwa [input108, dense_read] at h)

private def subtree106 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨2,3,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨0,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,5,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.split ⟨2,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved106 : input106.read.StrictlyPositive := by
  exact subtree106.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved103 : input103.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift103 (by decide) (by decide) (by decide)
    (by have h := solved105; rwa [input105, dense_read] at h)
    (by have h := solved106; rwa [input106, dense_read] at h)

private def subtree104 : Subdivision 7 :=
  .split ⟨0,2,2,1⟩
    (.split ⟨2,3,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,4,1,1⟩
        (.split ⟨4,5,1,1⟩
          (.split ⟨0,5,1,2⟩
            (.split ⟨2,5,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.split ⟨0,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨0,5,2,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨2,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved104 : input104.read.StrictlyPositive := by
  exact subtree104.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved98 : input98.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift98 (by decide) (by decide) (by decide)
    (by have h := solved103; rwa [input103, dense_read] at h)
    (by have h := solved104; rwa [input104, dense_read] at h)

private theorem solved88 : input88.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift88 (by decide) (by decide) (by decide)
    (by have h := solved97; rwa [input97, dense_read] at h)
    (by have h := solved98; rwa [input98, dense_read] at h)

private theorem solved76 : input76.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift76 (by decide) (by decide) (by decide)
    (by have h := solved87; rwa [input87, dense_read] at h)
    (by have h := solved88; rwa [input88, dense_read] at h)

theorem solved73 : input73.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift73 (by decide) (by decide) (by decide)
    (by have h := solved75; rwa [input75, dense_read] at h)
    (by have h := solved76; rwa [input76, dense_read] at h)

def shift74 : Shift 7 := ⟨3,5,1,1⟩
def input109 : Dense 7 := dense (shift74.tensor input74.read)
def input110 : Dense 7 := dense (shift74.reverse.tensor input74.read)

def shift109 : Shift 7 := ⟨2,5,1,1⟩
def input111 : Dense 7 := dense (shift109.tensor input109.read)
def input112 : Dense 7 := dense (shift109.reverse.tensor input109.read)

private def shift111 : Shift 7 := ⟨4,5,1,1⟩
private def input113 : Dense 7 := dense (shift111.tensor input111.read)
private def input114 : Dense 7 := dense (shift111.reverse.tensor input111.read)

private def subtree113 : Subdivision 7 :=
  .split ⟨0,5,1,1⟩
    (.leaf)
    (.split ⟨0,2,2,1⟩
      (.leaf)
      (.split ⟨0,3,2,1⟩
        (.split ⟨0,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,6,2,1⟩
          (.split ⟨3,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))

private theorem solved113 : input113.read.StrictlyPositive := by
  exact subtree113.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift114 : Shift 7 := ⟨0,2,2,1⟩
private def input115 : Dense 7 := dense (shift114.tensor input114.read)
private def input116 : Dense 7 := dense (shift114.reverse.tensor input114.read)

private def shift115 : Shift 7 := ⟨2,4,1,2⟩
private def input117 : Dense 7 := dense (shift115.tensor input115.read)
private def input118 : Dense 7 := dense (shift115.reverse.tensor input115.read)

private def subtree117 : Subdivision 7 :=
  .split ⟨1,4,1,2⟩
    (.split ⟨3,4,1,2⟩
      (.split ⟨4,6,2,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨3,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨1,3,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨1,2,2,1⟩
      (.split ⟨3,4,2,1⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨3,4,2,1⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved117 : input117.read.StrictlyPositive := by
  exact subtree117.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree118 : Subdivision 7 :=
  .split ⟨1,4,2,1⟩
    (.leaf)
    (.leaf)

private theorem solved118 : input118.read.StrictlyPositive := by
  exact subtree118.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved115 : input115.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift115 (by decide) (by decide) (by decide)
    (by have h := solved117; rwa [input117, dense_read] at h)
    (by have h := solved118; rwa [input118, dense_read] at h)

private def shift116 : Shift 7 := ⟨1,4,1,2⟩
private def input119 : Dense 7 := dense (shift116.tensor input116.read)
private def input120 : Dense 7 := dense (shift116.reverse.tensor input116.read)

private def shift119 : Shift 7 := ⟨0,3,2,1⟩
private def input121 : Dense 7 := dense (shift119.tensor input119.read)
private def input122 : Dense 7 := dense (shift119.reverse.tensor input119.read)

private def subtree121 : Subdivision 7 :=
  .split ⟨3,4,1,2⟩
    (.split ⟨4,6,2,1⟩
      (.split ⟨0,6,1,2⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨3,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨0,6,1,2⟩
      (.split ⟨1,3,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨1,3,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved121 : input121.read.StrictlyPositive := by
  exact subtree121.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree122 : Subdivision 7 :=
  .split ⟨0,6,2,1⟩
    (.split ⟨4,6,2,1⟩
      (.split ⟨1,6,1,2⟩
        (.split ⟨3,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved122 : input122.read.StrictlyPositive := by
  exact subtree122.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved119 : input119.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift119 (by decide) (by decide) (by decide)
    (by have h := solved121; rwa [input121, dense_read] at h)
    (by have h := solved122; rwa [input122, dense_read] at h)

private def subtree120 : Subdivision 7 :=
  .split ⟨0,3,2,1⟩
    (.split ⟨0,6,1,2⟩
      (.split ⟨3,4,2,1⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨3,4,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,6,2,1⟩
      (.split ⟨3,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved120 : input120.read.StrictlyPositive := by
  exact subtree120.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved116 : input116.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift116 (by decide) (by decide) (by decide)
    (by have h := solved119; rwa [input119, dense_read] at h)
    (by have h := solved120; rwa [input120, dense_read] at h)

private theorem solved114 : input114.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift114 (by decide) (by decide) (by decide)
    (by have h := solved115; rwa [input115, dense_read] at h)
    (by have h := solved116; rwa [input116, dense_read] at h)

theorem solved111 : input111.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift111 (by decide) (by decide) (by decide)
    (by have h := solved113; rwa [input113, dense_read] at h)
    (by have h := solved114; rwa [input114, dense_read] at h)

def shift112 : Shift 7 := ⟨0,2,1,1⟩
def input123 : Dense 7 := dense (shift112.tensor input112.read)
def input124 : Dense 7 := dense (shift112.reverse.tensor input112.read)

def shift123 : Shift 7 := ⟨2,4,1,1⟩
def input125 : Dense 7 := dense (shift123.tensor input123.read)
def input126 : Dense 7 := dense (shift123.reverse.tensor input123.read)

def shift125 : Shift 7 := ⟨4,5,2,1⟩
def input127 : Dense 7 := dense (shift125.tensor input125.read)
def input128 : Dense 7 := dense (shift125.reverse.tensor input125.read)

private def subtree127 : Subdivision 7 :=
  .split ⟨1,2,1,1⟩
    (.leaf)
    (.split ⟨1,4,2,1⟩
      (.leaf)
      (.leaf))

theorem solved127 : input127.read.StrictlyPositive := by
  exact subtree127.strictSound _ (by decide +kernel) (by decide +kernel)

def shift128 : Shift 7 := ⟨1,4,1,2⟩
def input129 : Dense 7 := dense (shift128.tensor input128.read)
def input130 : Dense 7 := dense (shift128.reverse.tensor input128.read)

private def subtree129 : Subdivision 7 :=
  .split ⟨3,4,1,2⟩
    (.split ⟨4,6,2,1⟩
      (.split ⟨1,6,1,2⟩
        (.split ⟨3,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,3,1,2⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))

theorem solved129 : input129.read.StrictlyPositive := by
  exact subtree129.strictSound _ (by decide +kernel) (by decide +kernel)

end Row8

end SevenCoupon
