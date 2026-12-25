/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7/Part3
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7.type7_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7/Part3.solved51
   digest: Checked subdivision branches for covering type 7. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type7.Part1
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type7.Part2

/-! Exact subdivision for covering type 7. -/

namespace SevenCoupon
namespace Row7

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def subtree86 : Subdivision 7 :=
  .split ⟨0,2,2,1⟩
    (.split ⟨2,4,1,1⟩
      (.split ⟨4,6,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.split ⟨0,6,1,2⟩
            (.split ⟨2,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨5,6,1,1⟩
        (.split ⟨0,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))
    (.split ⟨0,6,2,1⟩
      (.split ⟨4,6,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved86 : input86.read.StrictlyPositive := by
  exact subtree86.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved84 : input84.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift84 (by decide) (by decide) (by decide)
    (by have h := solved85; rwa [input85, dense_read] at h)
    (by have h := solved86; rwa [input86, dense_read] at h)

private theorem solved76 : input76.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift76 (by decide) (by decide) (by decide)
    (by have h := solved83; rwa [input83, dense_read] at h)
    (by have h := solved84; rwa [input84, dense_read] at h)

private theorem solved54 : input54.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift54 (by decide) (by decide) (by decide)
    (by have h := solved75; rwa [input75, dense_read] at h)
    (by have h := solved76; rwa [input76, dense_read] at h)

theorem solved51 : input51.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift51 (by decide) (by decide) (by decide)
    (by have h := solved53; rwa [input53, dense_read] at h)
    (by have h := solved54; rwa [input54, dense_read] at h)

def shift52 : Shift 7 := ⟨0,3,1,1⟩
def input91 : Dense 7 := dense (shift52.tensor input52.read)
def input92 : Dense 7 := dense (shift52.reverse.tensor input52.read)

private def shift91 : Shift 7 := ⟨3,6,1,1⟩
private def input93 : Dense 7 := dense (shift91.tensor input91.read)
private def input94 : Dense 7 := dense (shift91.reverse.tensor input91.read)

private def shift93 : Shift 7 := ⟨4,6,1,1⟩
private def input95 : Dense 7 := dense (shift93.tensor input93.read)
private def input96 : Dense 7 := dense (shift93.reverse.tensor input93.read)

private def shift95 : Shift 7 := ⟨2,6,1,1⟩
private def input97 : Dense 7 := dense (shift95.tensor input95.read)
private def input98 : Dense 7 := dense (shift95.reverse.tensor input95.read)

private def subtree97 : Subdivision 7 :=
  .split ⟨0,6,1,2⟩
    (.split ⟨5,6,1,2⟩
      (.leaf)
      (.split ⟨4,5,1,1⟩
        (.split ⟨0,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨0,2,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved97 : input97.read.StrictlyPositive := by
  exact subtree97.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree98 : Subdivision 7 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨1,2,1,2⟩
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,5,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨4,5,1,1⟩
        (.split ⟨0,1,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨0,1,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,6,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨1,2,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,2,2,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨4,5,1,1⟩
        (.split ⟨1,2,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,2,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved98 : input98.read.StrictlyPositive := by
  exact subtree98.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved95 : input95.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift95 (by decide) (by decide) (by decide)
    (by have h := solved97; rwa [input97, dense_read] at h)
    (by have h := solved98; rwa [input98, dense_read] at h)

private def shift96 : Shift 7 := ⟨2,4,1,1⟩
private def input99 : Dense 7 := dense (shift96.tensor input96.read)
private def input100 : Dense 7 := dense (shift96.reverse.tensor input96.read)

private def shift99 : Shift 7 := ⟨1,4,1,2⟩
private def input101 : Dense 7 := dense (shift99.tensor input99.read)
private def input102 : Dense 7 := dense (shift99.reverse.tensor input99.read)

private def subtree101 : Subdivision 7 :=
  .split ⟨3,4,1,2⟩
    (.split ⟨4,5,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨1,5,1,2⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.leaf))
    (.split ⟨5,6,1,1⟩
      (.split ⟨1,3,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,3,1,2⟩
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))

private theorem solved101 : input101.read.StrictlyPositive := by
  exact subtree101.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree102 : Subdivision 7 :=
  .split ⟨1,2,1,1⟩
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

private theorem solved102 : input102.read.StrictlyPositive := by
  exact subtree102.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved99 : input99.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift99 (by decide) (by decide) (by decide)
    (by have h := solved101; rwa [input101, dense_read] at h)
    (by have h := solved102; rwa [input102, dense_read] at h)

private def subtree100 : Subdivision 7 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨1,2,1,2⟩
      (.split ⟨2,6,2,1⟩
        (.split ⟨5,6,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨1,4,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨5,6,1,1⟩
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨1,4,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,2,2,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,2,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved100 : input100.read.StrictlyPositive := by
  exact subtree100.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved96 : input96.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift96 (by decide) (by decide) (by decide)
    (by have h := solved99; rwa [input99, dense_read] at h)
    (by have h := solved100; rwa [input100, dense_read] at h)

private theorem solved93 : input93.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift93 (by decide) (by decide) (by decide)
    (by have h := solved95; rwa [input95, dense_read] at h)
    (by have h := solved96; rwa [input96, dense_read] at h)

private def shift94 : Shift 7 := ⟨2,3,1,1⟩
private def input103 : Dense 7 := dense (shift94.tensor input94.read)
private def input104 : Dense 7 := dense (shift94.reverse.tensor input94.read)

private def shift103 : Shift 7 := ⟨3,4,1,1⟩
private def input105 : Dense 7 := dense (shift103.tensor input103.read)
private def input106 : Dense 7 := dense (shift103.reverse.tensor input103.read)

private def shift105 : Shift 7 := ⟨1,4,1,2⟩
private def input107 : Dense 7 := dense (shift105.tensor input105.read)
private def input108 : Dense 7 := dense (shift105.reverse.tensor input105.read)

private def subtree107 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨1,5,1,2⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨4,6,2,1⟩
      (.split ⟨1,6,1,2⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved107 : input107.read.StrictlyPositive := by
  exact subtree107.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree108 : Subdivision 7 :=
  .split ⟨1,2,1,1⟩
    (.split ⟨4,5,1,2⟩
      (.leaf)
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,3,1,1⟩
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

private theorem solved108 : input108.read.StrictlyPositive := by
  exact subtree108.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved105 : input105.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift105 (by decide) (by decide) (by decide)
    (by have h := solved107; rwa [input107, dense_read] at h)
    (by have h := solved108; rwa [input108, dense_read] at h)

private def subtree106 : Subdivision 7 :=
  .split ⟨1,3,1,2⟩
    (.leaf)
    (.split ⟨1,2,1,1⟩
      (.leaf)
      (.split ⟨1,4,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved106 : input106.read.StrictlyPositive := by
  exact subtree106.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved103 : input103.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift103 (by decide) (by decide) (by decide)
    (by have h := solved105; rwa [input105, dense_read] at h)
    (by have h := solved106; rwa [input106, dense_read] at h)

private def shift104 : Shift 7 := ⟨2,4,1,1⟩
private def input109 : Dense 7 := dense (shift104.tensor input104.read)
private def input110 : Dense 7 := dense (shift104.reverse.tensor input104.read)

private def shift109 : Shift 7 := ⟨1,4,1,2⟩
private def input111 : Dense 7 := dense (shift109.tensor input109.read)
private def input112 : Dense 7 := dense (shift109.reverse.tensor input109.read)

private def subtree111 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨1,5,1,2⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,6,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨4,6,2,1⟩
      (.split ⟨1,6,1,2⟩
        (.split ⟨5,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved111 : input111.read.StrictlyPositive := by
  exact subtree111.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree112 : Subdivision 7 :=
  .split ⟨1,2,1,1⟩
    (.split ⟨4,5,1,2⟩
      (.leaf)
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,3,1,1⟩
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

private theorem solved112 : input112.read.StrictlyPositive := by
  exact subtree112.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved109 : input109.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift109 (by decide) (by decide) (by decide)
    (by have h := solved111; rwa [input111, dense_read] at h)
    (by have h := solved112; rwa [input112, dense_read] at h)

private def subtree110 : Subdivision 7 :=
  .split ⟨0,2,1,2⟩
    (.split ⟨1,2,1,2⟩
      (.leaf)
      (.split ⟨1,3,1,1⟩
        (.leaf)
        (.split ⟨1,4,1,1⟩
          (.leaf)
          (.split ⟨0,1,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨1,3,1,1⟩
      (.leaf)
      (.split ⟨1,4,1,1⟩
        (.leaf)
        (.split ⟨1,2,2,1⟩
          (.leaf)
          (.leaf))))

private theorem solved110 : input110.read.StrictlyPositive := by
  exact subtree110.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved104 : input104.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift104 (by decide) (by decide) (by decide)
    (by have h := solved109; rwa [input109, dense_read] at h)
    (by have h := solved110; rwa [input110, dense_read] at h)

private theorem solved94 : input94.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift94 (by decide) (by decide) (by decide)
    (by have h := solved103; rwa [input103, dense_read] at h)
    (by have h := solved104; rwa [input104, dense_read] at h)

theorem solved91 : input91.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift91 (by decide) (by decide) (by decide)
    (by have h := solved93; rwa [input93, dense_read] at h)
    (by have h := solved94; rwa [input94, dense_read] at h)

private def shift92 : Shift 7 := ⟨0,2,1,1⟩
private def input113 : Dense 7 := dense (shift92.tensor input92.read)
private def input114 : Dense 7 := dense (shift92.reverse.tensor input92.read)

private def shift113 : Shift 7 := ⟨4,6,1,1⟩
private def input115 : Dense 7 := dense (shift113.tensor input113.read)
private def input116 : Dense 7 := dense (shift113.reverse.tensor input113.read)

private def shift115 : Shift 7 := ⟨2,6,1,1⟩
private def input117 : Dense 7 := dense (shift115.tensor input115.read)
private def input118 : Dense 7 := dense (shift115.reverse.tensor input115.read)

private def subtree117 : Subdivision 7 :=
  .split ⟨3,6,1,2⟩
    (.split ⟨5,6,1,2⟩
      (.leaf)
      (.split ⟨4,5,1,1⟩
        (.split ⟨3,5,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨2,3,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,2,1⟩
          (.split ⟨0,1,1,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,1,1,1⟩
            (.leaf)
            (.leaf)))
        (.split ⟨0,1,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,2,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved117 : input117.read.StrictlyPositive := by
  exact subtree117.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift118 : Shift 7 := ⟨1,2,1,2⟩
private def input119 : Dense 7 := dense (shift118.tensor input118.read)
private def input120 : Dense 7 := dense (shift118.reverse.tensor input118.read)

private def subtree119 : Subdivision 7 :=
  .split ⟨2,3,2,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨4,5,1,1⟩
        (.split ⟨1,3,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,3,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨2,4,2,1⟩
      (.split ⟨4,5,1,1⟩
        (.leaf)
        (.leaf))
      (.leaf))

private theorem solved119 : input119.read.StrictlyPositive := by
  exact subtree119.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree120 : Subdivision 7 :=
  .split ⟨3,6,1,1⟩
    (.split ⟨4,5,1,1⟩
      (.leaf)
      (.leaf))
    (.split ⟨4,5,1,1⟩
      (.split ⟨2,3,1,2⟩
        (.split ⟨0,1,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,3,1,2⟩
        (.split ⟨0,1,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved120 : input120.read.StrictlyPositive := by
  exact subtree120.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved118 : input118.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift118 (by decide) (by decide) (by decide)
    (by have h := solved119; rwa [input119, dense_read] at h)
    (by have h := solved120; rwa [input120, dense_read] at h)

private theorem solved115 : input115.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift115 (by decide) (by decide) (by decide)
    (by have h := solved117; rwa [input117, dense_read] at h)
    (by have h := solved118; rwa [input118, dense_read] at h)

private def shift116 : Shift 7 := ⟨2,4,1,1⟩
private def input121 : Dense 7 := dense (shift116.tensor input116.read)
private def input122 : Dense 7 := dense (shift116.reverse.tensor input116.read)

private def subtree121 : Subdivision 7 :=
  .split ⟨1,4,1,2⟩
    (.split ⟨4,5,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨1,5,1,2⟩
          (.leaf)
          (.leaf)))
      (.leaf))
    (.split ⟨1,2,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨5,6,1,1⟩
        (.split ⟨0,1,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨4,5,1,2⟩
          (.split ⟨0,1,1,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨0,1,1,1⟩
            (.leaf)
            (.leaf)))))

private theorem solved121 : input121.read.StrictlyPositive := by
  exact subtree121.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift122 : Shift 7 := ⟨1,2,1,2⟩
private def input123 : Dense 7 := dense (shift122.tensor input122.read)
private def input124 : Dense 7 := dense (shift122.reverse.tensor input122.read)

private def subtree123 : Subdivision 7 :=
  .split ⟨2,3,2,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨1,3,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨1,3,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨2,6,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.leaf))

private theorem solved123 : input123.read.StrictlyPositive := by
  exact subtree123.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree124 : Subdivision 7 :=
  .split ⟨1,4,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨2,3,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨2,3,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨5,6,1,1⟩
      (.split ⟨2,3,1,2⟩
        (.split ⟨0,1,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨2,3,1,2⟩
        (.split ⟨0,1,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved124 : input124.read.StrictlyPositive := by
  exact subtree124.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved122 : input122.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift122 (by decide) (by decide) (by decide)
    (by have h := solved123; rwa [input123, dense_read] at h)
    (by have h := solved124; rwa [input124, dense_read] at h)

private theorem solved116 : input116.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift116 (by decide) (by decide) (by decide)
    (by have h := solved121; rwa [input121, dense_read] at h)
    (by have h := solved122; rwa [input122, dense_read] at h)

private theorem solved113 : input113.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift113 (by decide) (by decide) (by decide)
    (by have h := solved115; rwa [input115, dense_read] at h)
    (by have h := solved116; rwa [input116, dense_read] at h)

private def shift114 : Shift 7 := ⟨4,6,1,1⟩
private def input125 : Dense 7 := dense (shift114.tensor input114.read)
private def input126 : Dense 7 := dense (shift114.reverse.tensor input114.read)

private def shift125 : Shift 7 := ⟨0,6,1,1⟩
private def input127 : Dense 7 := dense (shift125.tensor input125.read)
private def input128 : Dense 7 := dense (shift125.reverse.tensor input125.read)

private def subtree127 : Subdivision 7 :=
  .split ⟨3,6,1,2⟩
    (.split ⟨5,6,1,2⟩
      (.leaf)
      (.split ⟨0,5,1,1⟩
        (.split ⟨4,5,1,1⟩
          (.split ⟨3,5,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf)))
    (.split ⟨0,5,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨5,6,2,1⟩
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.leaf)))
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved127 : input127.read.StrictlyPositive := by
  exact subtree127.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree128 : Subdivision 7 :=
  .split ⟨0,5,2,1⟩
    (.split ⟨4,5,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,2,1,1⟩
      (.leaf)
      (.leaf))

private theorem solved128 : input128.read.StrictlyPositive := by
  exact subtree128.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved125 : input125.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift125 (by decide) (by decide) (by decide)
    (by have h := solved127; rwa [input127, dense_read] at h)
    (by have h := solved128; rwa [input128, dense_read] at h)

private def shift126 : Shift 7 := ⟨0,4,1,1⟩
private def input129 : Dense 7 := dense (shift126.tensor input126.read)
private def input130 : Dense 7 := dense (shift126.reverse.tensor input126.read)

private def subtree129 : Subdivision 7 :=
  .split ⟨1,4,1,2⟩
    (.split ⟨4,5,2,1⟩
      (.split ⟨0,5,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.leaf)
          (.split ⟨1,5,1,2⟩
            (.leaf)
            (.leaf)))
        (.leaf))
      (.leaf))
    (.split ⟨0,5,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨4,5,1,2⟩
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,2,1,1⟩
            (.leaf)
            (.leaf))))
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved129 : input129.read.StrictlyPositive := by
  exact subtree129.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree130 : Subdivision 7 :=
  .split ⟨0,5,2,1⟩
    (.split ⟨4,5,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,2,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,2,1,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,2,1,1⟩
      (.leaf)
      (.leaf))

private theorem solved130 : input130.read.StrictlyPositive := by
  exact subtree130.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved126 : input126.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift126 (by decide) (by decide) (by decide)
    (by have h := solved129; rwa [input129, dense_read] at h)
    (by have h := solved130; rwa [input130, dense_read] at h)

private theorem solved114 : input114.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift114 (by decide) (by decide) (by decide)
    (by have h := solved125; rwa [input125, dense_read] at h)
    (by have h := solved126; rwa [input126, dense_read] at h)

theorem solved92 : input92.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift92 (by decide) (by decide) (by decide)
    (by have h := solved113; rwa [input113, dense_read] at h)
    (by have h := solved114; rwa [input114, dense_read] at h)

end Row7

end SevenCoupon
