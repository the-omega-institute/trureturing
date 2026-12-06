/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Nonstar.nonstar_tensor_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type8.type8_strict
   digest: Exact cone subdivision for covering type 8. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type8.Part1
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type8.Part2
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type8.Part3

/-! Exact subdivision for covering type 8. -/

namespace SevenCoupon
namespace Row8

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def subtree130 : Subdivision 7 :=
  .split ⟨1,2,1,1⟩
    (.split ⟨3,4,2,1⟩
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf))
      (.leaf))
    (.split ⟨1,5,2,1⟩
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

private theorem solved130 : input130.read.StrictlyPositive := by
  exact subtree130.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved128 : input128.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift128 (by decide) (by decide) (by decide)
    (by have h := solved129; rwa [input129, dense_read] at h)
    (by have h := solved130; rwa [input130, dense_read] at h)

private theorem solved125 : input125.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift125 (by decide) (by decide) (by decide)
    (by have h := solved127; rwa [input127, dense_read] at h)
    (by have h := solved128; rwa [input128, dense_read] at h)

private def subtree126 : Subdivision 7 :=
  .split ⟨1,2,1,2⟩
    (.leaf)
    (.split ⟨1,4,1,1⟩
      (.leaf)
      (.leaf))

private theorem solved126 : input126.read.StrictlyPositive := by
  exact subtree126.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved123 : input123.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift123 (by decide) (by decide) (by decide)
    (by have h := solved125; rwa [input125, dense_read] at h)
    (by have h := solved126; rwa [input126, dense_read] at h)

private def shift124 : Shift 7 := ⟨0,5,2,1⟩
private def input131 : Dense 7 := dense (shift124.tensor input124.read)
private def input132 : Dense 7 := dense (shift124.reverse.tensor input124.read)

private def shift131 : Shift 7 := ⟨4,5,2,1⟩
private def input133 : Dense 7 := dense (shift131.tensor input131.read)
private def input134 : Dense 7 := dense (shift131.reverse.tensor input131.read)

private def subtree133 : Subdivision 7 :=
  .split ⟨1,4,2,1⟩
    (.leaf)
    (.leaf)

private theorem solved133 : input133.read.StrictlyPositive := by
  exact subtree133.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree134 : Subdivision 7 :=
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
    (.split ⟨1,5,2,1⟩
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

private theorem solved134 : input134.read.StrictlyPositive := by
  exact subtree134.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved131 : input131.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift131 (by decide) (by decide) (by decide)
    (by have h := solved133; rwa [input133, dense_read] at h)
    (by have h := solved134; rwa [input134, dense_read] at h)

private def shift132 : Shift 7 := ⟨1,4,1,2⟩
private def input135 : Dense 7 := dense (shift132.tensor input132.read)
private def input136 : Dense 7 := dense (shift132.reverse.tensor input132.read)

private def shift135 : Shift 7 := ⟨0,3,2,1⟩
private def input137 : Dense 7 := dense (shift135.tensor input135.read)
private def input138 : Dense 7 := dense (shift135.reverse.tensor input135.read)

private def subtree137 : Subdivision 7 :=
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

private theorem solved137 : input137.read.StrictlyPositive := by
  exact subtree137.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree138 : Subdivision 7 :=
  .split ⟨0,6,2,1⟩
    (.split ⟨4,6,2,1⟩
      (.split ⟨1,6,1,2⟩
        (.split ⟨3,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved138 : input138.read.StrictlyPositive := by
  exact subtree138.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved135 : input135.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift135 (by decide) (by decide) (by decide)
    (by have h := solved137; rwa [input137, dense_read] at h)
    (by have h := solved138; rwa [input138, dense_read] at h)

private def subtree136 : Subdivision 7 :=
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

private theorem solved136 : input136.read.StrictlyPositive := by
  exact subtree136.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved132 : input132.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift132 (by decide) (by decide) (by decide)
    (by have h := solved135; rwa [input135, dense_read] at h)
    (by have h := solved136; rwa [input136, dense_read] at h)

private theorem solved124 : input124.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift124 (by decide) (by decide) (by decide)
    (by have h := solved131; rwa [input131, dense_read] at h)
    (by have h := solved132; rwa [input132, dense_read] at h)

private theorem solved112 : input112.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift112 (by decide) (by decide) (by decide)
    (by have h := solved123; rwa [input123, dense_read] at h)
    (by have h := solved124; rwa [input124, dense_read] at h)

private theorem solved109 : input109.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift109 (by decide) (by decide) (by decide)
    (by have h := solved111; rwa [input111, dense_read] at h)
    (by have h := solved112; rwa [input112, dense_read] at h)

private def shift110 : Shift 7 := ⟨0,2,1,1⟩
private def input139 : Dense 7 := dense (shift110.tensor input110.read)
private def input140 : Dense 7 := dense (shift110.reverse.tensor input110.read)

private def shift139 : Shift 7 := ⟨2,4,1,1⟩
private def input141 : Dense 7 := dense (shift139.tensor input139.read)
private def input142 : Dense 7 := dense (shift139.reverse.tensor input139.read)

private def shift141 : Shift 7 := ⟨3,4,1,1⟩
private def input143 : Dense 7 := dense (shift141.tensor input141.read)
private def input144 : Dense 7 := dense (shift141.reverse.tensor input141.read)

private def shift143 : Shift 7 := ⟨1,4,1,2⟩
private def input145 : Dense 7 := dense (shift143.tensor input143.read)
private def input146 : Dense 7 := dense (shift143.reverse.tensor input143.read)

private def subtree145 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨1,5,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨1,5,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨4,6,2,1⟩
      (.split ⟨3,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨5,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved145 : input145.read.StrictlyPositive := by
  exact subtree145.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift146 : Shift 7 := ⟨1,2,1,1⟩
private def input147 : Dense 7 := dense (shift146.tensor input146.read)
private def input148 : Dense 7 := dense (shift146.reverse.tensor input146.read)

private def subtree147 : Subdivision 7 :=
  .split ⟨3,6,1,1⟩
    (.split ⟨4,5,1,2⟩
      (.leaf)
      (.split ⟨4,6,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨4,5,1,2⟩
      (.leaf)
      (.leaf))

private theorem solved147 : input147.read.StrictlyPositive := by
  exact subtree147.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree148 : Subdivision 7 :=
  .split ⟨1,3,1,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨4,6,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨4,5,1,2⟩
      (.split ⟨3,6,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨4,6,1,2⟩
        (.split ⟨3,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved148 : input148.read.StrictlyPositive := by
  exact subtree148.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved146 : input146.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift146 (by decide) (by decide) (by decide)
    (by have h := solved147; rwa [input147, dense_read] at h)
    (by have h := solved148; rwa [input148, dense_read] at h)

private theorem solved143 : input143.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift143 (by decide) (by decide) (by decide)
    (by have h := solved145; rwa [input145, dense_read] at h)
    (by have h := solved146; rwa [input146, dense_read] at h)

private def subtree144 : Subdivision 7 :=
  .split ⟨1,3,1,2⟩
    (.split ⟨3,6,2,1⟩
      (.split ⟨4,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨1,2,1,1⟩
      (.split ⟨4,6,1,1⟩
        (.split ⟨3,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨1,4,1,1⟩
        (.split ⟨4,6,1,1⟩
          (.split ⟨3,6,1,2⟩
            (.split ⟨1,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.split ⟨3,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))

private theorem solved144 : input144.read.StrictlyPositive := by
  exact subtree144.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved141 : input141.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift141 (by decide) (by decide) (by decide)
    (by have h := solved143; rwa [input143, dense_read] at h)
    (by have h := solved144; rwa [input144, dense_read] at h)

private def subtree142 : Subdivision 7 :=
  .split ⟨2,3,1,1⟩
    (.split ⟨1,3,1,2⟩
      (.split ⟨3,6,2,1⟩
        (.split ⟨1,6,1,2⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨1,2,1,1⟩
        (.split ⟨3,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,4,1,1⟩
          (.split ⟨3,6,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨3,6,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨1,2,1,2⟩
      (.leaf)
      (.split ⟨1,3,1,1⟩
        (.leaf)
        (.split ⟨1,4,1,1⟩
          (.leaf)
          (.leaf))))

private theorem solved142 : input142.read.StrictlyPositive := by
  exact subtree142.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved139 : input139.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift139 (by decide) (by decide) (by decide)
    (by have h := solved141; rwa [input141, dense_read] at h)
    (by have h := solved142; rwa [input142, dense_read] at h)

private def shift140 : Shift 7 := ⟨0,3,1,1⟩
private def input149 : Dense 7 := dense (shift140.tensor input140.read)
private def input150 : Dense 7 := dense (shift140.reverse.tensor input140.read)

private def shift149 : Shift 7 := ⟨3,4,1,1⟩
private def input151 : Dense 7 := dense (shift149.tensor input149.read)
private def input152 : Dense 7 := dense (shift149.reverse.tensor input149.read)

private def shift151 : Shift 7 := ⟨1,4,1,2⟩
private def input153 : Dense 7 := dense (shift151.tensor input151.read)
private def input154 : Dense 7 := dense (shift151.reverse.tensor input151.read)

private def subtree153 : Subdivision 7 :=
  .split ⟨4,5,2,1⟩
    (.split ⟨0,6,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.split ⟨1,5,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨1,6,1,2⟩
            (.split ⟨4,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf)))
        (.split ⟨1,5,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,5,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨4,6,2,1⟩
      (.split ⟨0,6,1,1⟩
        (.split ⟨3,6,1,1⟩
          (.split ⟨1,6,1,2⟩
            (.split ⟨5,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved153 : input153.read.StrictlyPositive := by
  exact subtree153.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree154 : Subdivision 7 :=
  .split ⟨0,6,1,1⟩
    (.split ⟨1,3,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.split ⟨4,5,1,2⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.split ⟨4,6,1,2⟩
            (.split ⟨1,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf)))
        (.split ⟨4,5,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨4,5,1,2⟩
        (.split ⟨3,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨4,6,1,2⟩
          (.split ⟨3,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))))
    (.split ⟨1,3,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.leaf))
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved154 : input154.read.StrictlyPositive := by
  exact subtree154.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved151 : input151.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift151 (by decide) (by decide) (by decide)
    (by have h := solved153; rwa [input153, dense_read] at h)
    (by have h := solved154; rwa [input154, dense_read] at h)

private def subtree152 : Subdivision 7 :=
  .split ⟨1,3,1,2⟩
    (.split ⟨3,6,2,1⟩
      (.split ⟨0,6,1,1⟩
        (.split ⟨4,6,1,1⟩
          (.split ⟨1,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨0,6,1,1⟩
      (.split ⟨1,4,1,1⟩
        (.split ⟨4,6,1,1⟩
          (.split ⟨3,6,1,2⟩
            (.split ⟨1,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.split ⟨3,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨1,4,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved152 : input152.read.StrictlyPositive := by
  exact subtree152.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved149 : input149.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift149 (by decide) (by decide) (by decide)
    (by have h := solved151; rwa [input151, dense_read] at h)
    (by have h := solved152; rwa [input152, dense_read] at h)

private def shift150 : Shift 7 := ⟨0,4,1,1⟩
private def input155 : Dense 7 := dense (shift150.tensor input150.read)
private def input156 : Dense 7 := dense (shift150.reverse.tensor input150.read)

private def shift155 : Shift 7 := ⟨1,4,1,2⟩
private def input157 : Dense 7 := dense (shift155.tensor input155.read)
private def input158 : Dense 7 := dense (shift155.reverse.tensor input155.read)

private def shift157 : Shift 7 := ⟨4,5,2,1⟩
private def input159 : Dense 7 := dense (shift157.tensor input157.read)
private def input160 : Dense 7 := dense (shift157.reverse.tensor input157.read)

private def subtree159 : Subdivision 7 :=
  .split ⟨0,5,1,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨1,5,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.split ⟨0,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.split ⟨0,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf)))
      (.split ⟨1,5,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,6,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.split ⟨5,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved159 : input159.read.StrictlyPositive := by
  exact subtree159.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree160 : Subdivision 7 :=
  .split ⟨4,6,2,1⟩
    (.split ⟨0,6,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨5,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved160 : input160.read.StrictlyPositive := by
  exact subtree160.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved157 : input157.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift157 (by decide) (by decide) (by decide)
    (by have h := solved159; rwa [input159, dense_read] at h)
    (by have h := solved160; rwa [input160, dense_read] at h)

private def subtree158 : Subdivision 7 :=
  .split ⟨0,5,1,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.split ⟨0,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨4,6,1,2⟩
          (.split ⟨0,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,6,1,1⟩
      (.split ⟨3,6,1,1⟩
        (.split ⟨4,6,1,2⟩
          (.split ⟨5,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved158 : input158.read.StrictlyPositive := by
  exact subtree158.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved155 : input155.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift155 (by decide) (by decide) (by decide)
    (by have h := solved157; rwa [input157, dense_read] at h)
    (by have h := solved158; rwa [input158, dense_read] at h)

private def subtree156 : Subdivision 7 :=
  .split ⟨0,5,2,1⟩
    (.split ⟨3,6,1,1⟩
      (.split ⟨4,5,1,1⟩
        (.split ⟨0,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨4,6,1,1⟩
          (.split ⟨0,6,1,2⟩
            (.split ⟨5,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf)))
      (.split ⟨4,5,1,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,6,2,1⟩
      (.split ⟨3,6,1,1⟩
        (.split ⟨4,6,1,1⟩
          (.split ⟨5,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved156 : input156.read.StrictlyPositive := by
  exact subtree156.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved150 : input150.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift150 (by decide) (by decide) (by decide)
    (by have h := solved155; rwa [input155, dense_read] at h)
    (by have h := solved156; rwa [input156, dense_read] at h)

private theorem solved140 : input140.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift140 (by decide) (by decide) (by decide)
    (by have h := solved149; rwa [input149, dense_read] at h)
    (by have h := solved150; rwa [input150, dense_read] at h)

private theorem solved110 : input110.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift110 (by decide) (by decide) (by decide)
    (by have h := solved139; rwa [input139, dense_read] at h)
    (by have h := solved140; rwa [input140, dense_read] at h)

private theorem solved74 : input74.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift74 (by decide) (by decide) (by decide)
    (by have h := solved109; rwa [input109, dense_read] at h)
    (by have h := solved110; rwa [input110, dense_read] at h)

private theorem solved2 : input2.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift2 (by decide) (by decide) (by decide)
    (by have h := solved73; rwa [input73, dense_read] at h)
    (by have h := solved74; rwa [input74, dense_read] at h)

private theorem solved0 : input0.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift0 (by decide) (by decide) (by decide)
    (by have h := solved1; rwa [input1, dense_read] at h)
    (by have h := solved2; rwa [input2, dense_read] at h)

end Row8

open Row8 in
theorem type8_strict : (coverType 8).tensor.StrictlyPositive := by
  rw [← dense_read (coverType 8).tensor]
  exact solved0

end SevenCoupon
