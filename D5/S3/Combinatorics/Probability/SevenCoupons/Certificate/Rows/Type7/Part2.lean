/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7/Part2
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7.type7_strict; instance=D5/S3/Combinatorics/Probability/SevenCoupons/Certificate/Rows/Type7/Part2.solved1
   digest: Checked subdivision branches for covering type 7. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Rows.Type7.Part1

/-! Exact subdivision for covering type 7. -/

namespace SevenCoupon
namespace Row7

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def subtree47 : Subdivision 7 :=
  .split ⟨1,3,1,1⟩
    (.split ⟨3,5,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨0,3,1,2⟩
        (.split ⟨3,6,2,1⟩
          (.split ⟨4,6,1,1⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf))))
    (.split ⟨1,5,1,1⟩
      (.split ⟨4,5,1,2⟩
        (.leaf)
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨1,6,2,1⟩
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))

private theorem solved47 : input47.read.StrictlyPositive := by
  exact subtree47.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift48 : Shift 7 := ⟨0,2,1,2⟩
private def input49 : Dense 7 := dense (shift48.tensor input48.read)
private def input50 : Dense 7 := dense (shift48.reverse.tensor input48.read)

private def subtree49 : Subdivision 7 :=
  .split ⟨1,6,2,1⟩
    (.split ⟨2,6,2,1⟩
      (.split ⟨3,6,2,1⟩
        (.split ⟨4,6,1,1⟩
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

private theorem solved49 : input49.read.StrictlyPositive := by
  exact subtree49.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree50 : Subdivision 7 :=
  .split ⟨0,3,1,2⟩
    (.split ⟨1,6,2,1⟩
      (.split ⟨3,6,2,1⟩
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,3,1,4⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,3,1,4⟩
        (.leaf)
        (.leaf)))
    (.split ⟨1,6,2,1⟩
      (.split ⟨4,6,1,1⟩
        (.split ⟨2,3,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨2,3,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,3,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved50 : input50.read.StrictlyPositive := by
  exact subtree50.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved48 : input48.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift48 (by decide) (by decide) (by decide)
    (by have h := solved49; rwa [input49, dense_read] at h)
    (by have h := solved50; rwa [input50, dense_read] at h)

private theorem solved42 : input42.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift42 (by decide) (by decide) (by decide)
    (by have h := solved47; rwa [input47, dense_read] at h)
    (by have h := solved48; rwa [input48, dense_read] at h)

private theorem solved4 : input4.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift4 (by decide) (by decide) (by decide)
    (by have h := solved41; rwa [input41, dense_read] at h)
    (by have h := solved42; rwa [input42, dense_read] at h)

theorem solved1 : input1.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift1 (by decide) (by decide) (by decide)
    (by have h := solved3; rwa [input3, dense_read] at h)
    (by have h := solved4; rwa [input4, dense_read] at h)

def shift2 : Shift 7 := ⟨2,5,1,1⟩
def input51 : Dense 7 := dense (shift2.tensor input2.read)
def input52 : Dense 7 := dense (shift2.reverse.tensor input2.read)

def shift51 : Shift 7 := ⟨3,6,1,1⟩
def input53 : Dense 7 := dense (shift51.tensor input51.read)
def input54 : Dense 7 := dense (shift51.reverse.tensor input51.read)

private def shift53 : Shift 7 := ⟨4,5,1,1⟩
private def input55 : Dense 7 := dense (shift53.tensor input53.read)
private def input56 : Dense 7 := dense (shift53.reverse.tensor input53.read)

private def shift55 : Shift 7 := ⟨5,6,1,1⟩
private def input57 : Dense 7 := dense (shift55.tensor input55.read)
private def input58 : Dense 7 := dense (shift55.reverse.tensor input55.read)

private def shift57 : Shift 7 := ⟨0,6,1,1⟩
private def input59 : Dense 7 := dense (shift57.tensor input57.read)
private def input60 : Dense 7 := dense (shift57.reverse.tensor input57.read)

private def subtree59 : Subdivision 7 :=
  .split ⟨2,6,1,2⟩
    (.split ⟨4,6,1,2⟩
      (.leaf)
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,2,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved59 : input59.read.StrictlyPositive := by
  exact subtree59.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree60 : Subdivision 7 :=
  .split ⟨0,2,2,1⟩
    (.split ⟨2,6,1,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.leaf)
          (.leaf))))
    (.split ⟨0,3,2,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨2,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.leaf))

private theorem solved60 : input60.read.StrictlyPositive := by
  exact subtree60.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved57 : input57.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift57 (by decide) (by decide) (by decide)
    (by have h := solved59; rwa [input59, dense_read] at h)
    (by have h := solved60; rwa [input60, dense_read] at h)

private def subtree58 : Subdivision 7 :=
  .split ⟨0,5,1,1⟩
    (.split ⟨3,5,1,2⟩
      (.leaf)
      (.split ⟨0,3,1,1⟩
        (.split ⟨3,4,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf)))
    (.split ⟨0,2,2,1⟩
      (.split ⟨3,4,1,1⟩
        (.leaf)
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf))))
      (.split ⟨0,3,2,1⟩
        (.split ⟨3,4,1,1⟩
          (.leaf)
          (.split ⟨3,5,1,1⟩
            (.leaf)
            (.split ⟨2,3,1,2⟩
              (.leaf)
              (.leaf))))
        (.leaf)))

private theorem solved58 : input58.read.StrictlyPositive := by
  exact subtree58.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved55 : input55.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift55 (by decide) (by decide) (by decide)
    (by have h := solved57; rwa [input57, dense_read] at h)
    (by have h := solved58; rwa [input58, dense_read] at h)

private def shift56 : Shift 7 := ⟨4,6,1,1⟩
private def input61 : Dense 7 := dense (shift56.tensor input56.read)
private def input62 : Dense 7 := dense (shift56.reverse.tensor input56.read)

private def shift61 : Shift 7 := ⟨0,6,1,1⟩
private def input63 : Dense 7 := dense (shift61.tensor input61.read)
private def input64 : Dense 7 := dense (shift61.reverse.tensor input61.read)

private def subtree63 : Subdivision 7 :=
  .split ⟨2,6,1,2⟩
    (.split ⟨5,6,1,2⟩
      (.leaf)
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,2,1,1⟩
      (.split ⟨2,4,1,1⟩
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.leaf))
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.leaf)))
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved63 : input63.read.StrictlyPositive := by
  exact subtree63.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree64 : Subdivision 7 :=
  .split ⟨0,2,2,1⟩
    (.split ⟨2,4,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,6,1,1⟩
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf)))
        (.split ⟨3,5,1,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf)))))
    (.split ⟨0,3,2,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨2,3,1,2⟩
          (.leaf)
          (.leaf)))
      (.leaf))

private theorem solved64 : input64.read.StrictlyPositive := by
  exact subtree64.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved61 : input61.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift61 (by decide) (by decide) (by decide)
    (by have h := solved63; rwa [input63, dense_read] at h)
    (by have h := solved64; rwa [input64, dense_read] at h)

private def shift62 : Shift 7 := ⟨0,4,1,1⟩
private def input65 : Dense 7 := dense (shift62.tensor input62.read)
private def input66 : Dense 7 := dense (shift62.reverse.tensor input62.read)

private def shift65 : Shift 7 := ⟨1,4,1,2⟩
private def input67 : Dense 7 := dense (shift65.tensor input65.read)
private def input68 : Dense 7 := dense (shift65.reverse.tensor input65.read)

private def shift67 : Shift 7 := ⟨2,4,1,2⟩
private def input69 : Dense 7 := dense (shift67.tensor input67.read)
private def input70 : Dense 7 := dense (shift67.reverse.tensor input67.read)

private def subtree69 : Subdivision 7 :=
  .split ⟨3,4,1,2⟩
    (.leaf)
    (.split ⟨0,3,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨1,3,1,2⟩
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.leaf))

private theorem solved69 : input69.read.StrictlyPositive := by
  exact subtree69.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift70 : Shift 7 := ⟨0,2,1,1⟩
private def input71 : Dense 7 := dense (shift70.tensor input70.read)
private def input72 : Dense 7 := dense (shift70.reverse.tensor input70.read)

private def subtree71 : Subdivision 7 :=
  .split ⟨2,6,1,1⟩
    (.split ⟨3,5,1,1⟩
      (.leaf)
      (.split ⟨1,3,1,2⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf)))
        (.leaf)))
    (.split ⟨3,5,1,1⟩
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

private theorem solved71 : input71.read.StrictlyPositive := by
  exact subtree71.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree72 : Subdivision 7 :=
  .split ⟨0,3,1,1⟩
    (.split ⟨3,5,1,1⟩
      (.leaf)
      (.split ⟨1,3,1,2⟩
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf)))
        (.leaf)))
    (.leaf)

private theorem solved72 : input72.read.StrictlyPositive := by
  exact subtree72.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved70 : input70.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift70 (by decide) (by decide) (by decide)
    (by have h := solved71; rwa [input71, dense_read] at h)
    (by have h := solved72; rwa [input72, dense_read] at h)

private theorem solved67 : input67.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift67 (by decide) (by decide) (by decide)
    (by have h := solved69; rwa [input69, dense_read] at h)
    (by have h := solved70; rwa [input70, dense_read] at h)

private def subtree68 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨2,6,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨0,3,1,2⟩
            (.leaf)
            (.leaf))))
      (.split ⟨3,5,1,1⟩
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
            (.leaf)))))
    (.split ⟨0,3,1,1⟩
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨3,4,2,1⟩
          (.leaf)
          (.split ⟨2,3,1,2⟩
            (.leaf)
            (.leaf))))
      (.leaf))

private theorem solved68 : input68.read.StrictlyPositive := by
  exact subtree68.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved65 : input65.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift65 (by decide) (by decide) (by decide)
    (by have h := solved67; rwa [input67, dense_read] at h)
    (by have h := solved68; rwa [input68, dense_read] at h)

private def shift66 : Shift 7 := ⟨0,2,2,1⟩
private def input73 : Dense 7 := dense (shift66.tensor input66.read)
private def input74 : Dense 7 := dense (shift66.reverse.tensor input66.read)

private def subtree73 : Subdivision 7 :=
  .split ⟨2,4,1,1⟩
    (.split ⟨3,4,1,1⟩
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
        (.leaf)
        (.split ⟨0,3,1,2⟩
          (.split ⟨3,4,2,1⟩
            (.leaf)
            (.leaf))
          (.leaf))))

private theorem solved73 : input73.read.StrictlyPositive := by
  exact subtree73.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree74 : Subdivision 7 :=
  .split ⟨0,3,2,1⟩
    (.split ⟨3,4,1,1⟩
      (.leaf)
      (.split ⟨3,5,1,1⟩
        (.leaf)
        (.split ⟨2,3,1,2⟩
          (.leaf)
          (.leaf))))
    (.leaf)

private theorem solved74 : input74.read.StrictlyPositive := by
  exact subtree74.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved66 : input66.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift66 (by decide) (by decide) (by decide)
    (by have h := solved73; rwa [input73, dense_read] at h)
    (by have h := solved74; rwa [input74, dense_read] at h)

private theorem solved62 : input62.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift62 (by decide) (by decide) (by decide)
    (by have h := solved65; rwa [input65, dense_read] at h)
    (by have h := solved66; rwa [input66, dense_read] at h)

private theorem solved56 : input56.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift56 (by decide) (by decide) (by decide)
    (by have h := solved61; rwa [input61, dense_read] at h)
    (by have h := solved62; rwa [input62, dense_read] at h)

theorem solved53 : input53.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift53 (by decide) (by decide) (by decide)
    (by have h := solved55; rwa [input55, dense_read] at h)
    (by have h := solved56; rwa [input56, dense_read] at h)

def shift54 : Shift 7 := ⟨0,3,1,1⟩
def input75 : Dense 7 := dense (shift54.tensor input54.read)
def input76 : Dense 7 := dense (shift54.reverse.tensor input54.read)

private def shift75 : Shift 7 := ⟨4,5,1,1⟩
private def input77 : Dense 7 := dense (shift75.tensor input75.read)
private def input78 : Dense 7 := dense (shift75.reverse.tensor input75.read)

private def subtree77 : Subdivision 7 :=
  .split ⟨3,5,1,1⟩
    (.split ⟨5,6,2,1⟩
      (.split ⟨4,6,1,1⟩
        (.leaf)
        (.leaf))
      (.leaf))
    (.split ⟨1,3,1,2⟩
      (.split ⟨3,4,2,1⟩
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.split ⟨4,6,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved77 : input77.read.StrictlyPositive := by
  exact subtree77.strictSound _ (by decide +kernel) (by decide +kernel)

private def shift78 : Shift 7 := ⟨3,4,1,1⟩
private def input79 : Dense 7 := dense (shift78.tensor input78.read)
private def input80 : Dense 7 := dense (shift78.reverse.tensor input78.read)

private def shift79 : Shift 7 := ⟨1,4,1,2⟩
private def input81 : Dense 7 := dense (shift79.tensor input79.read)
private def input82 : Dense 7 := dense (shift79.reverse.tensor input79.read)

private def subtree81 : Subdivision 7 :=
  .split ⟨2,4,1,2⟩
    (.split ⟨4,6,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨5,6,1,1⟩
      (.split ⟨1,2,1,2⟩
        (.split ⟨4,6,1,2⟩
          (.leaf)
          (.leaf))
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf)))
      (.split ⟨1,2,1,2⟩
        (.leaf)
        (.leaf)))

private theorem solved81 : input81.read.StrictlyPositive := by
  exact subtree81.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree82 : Subdivision 7 :=
  .split ⟨1,3,1,1⟩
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

private theorem solved82 : input82.read.StrictlyPositive := by
  exact subtree82.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved79 : input79.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift79 (by decide) (by decide) (by decide)
    (by have h := solved81; rwa [input81, dense_read] at h)
    (by have h := solved82; rwa [input82, dense_read] at h)

private def subtree80 : Subdivision 7 :=
  .split ⟨1,3,1,2⟩
    (.split ⟨3,5,2,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.leaf))
    (.split ⟨1,4,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf))
      (.split ⟨5,6,1,1⟩
        (.leaf)
        (.leaf)))

private theorem solved80 : input80.read.StrictlyPositive := by
  exact subtree80.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved78 : input78.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift78 (by decide) (by decide) (by decide)
    (by have h := solved79; rwa [input79, dense_read] at h)
    (by have h := solved80; rwa [input80, dense_read] at h)

theorem solved75 : input75.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift75 (by decide) (by decide) (by decide)
    (by have h := solved77; rwa [input77, dense_read] at h)
    (by have h := solved78; rwa [input78, dense_read] at h)

def shift76 : Shift 7 := ⟨4,5,1,1⟩
def input83 : Dense 7 := dense (shift76.tensor input76.read)
def input84 : Dense 7 := dense (shift76.reverse.tensor input76.read)

private def subtree83 : Subdivision 7 :=
  .split ⟨0,5,1,1⟩
    (.split ⟨5,6,2,1⟩
      (.split ⟨0,6,1,1⟩
        (.split ⟨4,6,1,1⟩
          (.leaf)
          (.leaf))
        (.leaf))
      (.leaf))
    (.split ⟨0,2,2,1⟩
      (.split ⟨4,6,1,1⟩
        (.split ⟨5,6,1,1⟩
          (.split ⟨0,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.split ⟨0,6,2,1⟩
        (.split ⟨4,6,1,1⟩
          (.split ⟨5,6,1,1⟩
            (.split ⟨2,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf)))

theorem solved83 : input83.read.StrictlyPositive := by
  exact subtree83.strictSound _ (by decide +kernel) (by decide +kernel)

def shift84 : Shift 7 := ⟨0,4,1,1⟩
def input85 : Dense 7 := dense (shift84.tensor input84.read)
def input86 : Dense 7 := dense (shift84.reverse.tensor input84.read)

private def shift85 : Shift 7 := ⟨1,4,1,2⟩
private def input87 : Dense 7 := dense (shift85.tensor input85.read)
private def input88 : Dense 7 := dense (shift85.reverse.tensor input85.read)

private def shift87 : Shift 7 := ⟨2,4,1,2⟩
private def input89 : Dense 7 := dense (shift87.tensor input87.read)
private def input90 : Dense 7 := dense (shift87.reverse.tensor input87.read)

private def subtree89 : Subdivision 7 :=
  .split ⟨4,6,2,1⟩
    (.split ⟨0,6,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))
    (.leaf)

private theorem solved89 : input89.read.StrictlyPositive := by
  exact subtree89.strictSound _ (by decide +kernel) (by decide +kernel)

private def subtree90 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨1,2,1,2⟩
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
      (.split ⟨1,2,1,2⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,6,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨1,6,1,2⟩
          (.split ⟨4,6,1,2⟩
            (.split ⟨2,6,1,2⟩
              (.leaf)
              (.leaf))
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved90 : input90.read.StrictlyPositive := by
  exact subtree90.strictSound _ (by decide +kernel) (by decide +kernel)

private theorem solved87 : input87.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift87 (by decide) (by decide) (by decide)
    (by have h := solved89; rwa [input89, dense_read] at h)
    (by have h := solved90; rwa [input90, dense_read] at h)

private def subtree88 : Subdivision 7 :=
  .split ⟨0,2,1,1⟩
    (.split ⟨5,6,1,1⟩
      (.split ⟨2,4,2,1⟩
        (.split ⟨4,6,1,2⟩
          (.split ⟨0,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.split ⟨0,6,1,2⟩
          (.leaf)
          (.leaf)))
      (.split ⟨2,4,2,1⟩
        (.leaf)
        (.leaf)))
    (.split ⟨0,6,1,1⟩
      (.split ⟨5,6,1,1⟩
        (.split ⟨4,6,1,2⟩
          (.split ⟨2,6,1,2⟩
            (.leaf)
            (.leaf))
          (.leaf))
        (.leaf))
      (.leaf))

private theorem solved88 : input88.read.StrictlyPositive := by
  exact subtree88.strictSound _ (by decide +kernel) (by decide +kernel)

theorem solved85 : input85.read.StrictlyPositive :=
  Tensor.StrictlyPositive.split shift85 (by decide) (by decide) (by decide)
    (by have h := solved87; rwa [input87, dense_read] at h)
    (by have h := solved88; rwa [input88, dense_read] at h)

end Row7

end SevenCoupon
