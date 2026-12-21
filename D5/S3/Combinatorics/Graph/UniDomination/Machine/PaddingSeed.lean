/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingSeed
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Seed for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingSeedCost

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram

def paddingSeed (d : Nat) :=
  seq (prepareFieldScan d) <|
    StackControl.choose selectFieldSize
      (StackControl.widenLeft (B := _) (stop 14 false))
      (StackControl.widenRight (A := Unit) installCrossingFrame)

def paddingSeedEncoding (d : Nat) :=
  (prepareFieldScanEncoding d).sum <|
    StackControl.chooseEncoding selectFieldSizeEncoding
      (Encoding.unit.sum installCrossingFrameEncoding)

theorem exec_paddingSeed (d m : Nat) (data : Word) :
    ∃ t ≤ paddingSeedCost d m,
      Exec (paddingSeed d) (paddingSeed d).start (cutoffOutput m data) t
        (true, crossingInput d m data) := by
  let b := paddingPrimeBound d m
  let q := paddingPrime d m
  let fuel := b-(q-(b+1)+1)
  obtain ⟨t, ht, hstart⟩ := exec_prepareFieldScan d m data
  obtain ⟨u, hu, hfind⟩ := exec_selectFieldSize d m data
  have hframe := exec_installCrossingFrame m (sourceCutoffNat m) q fuel data
  have hfinish := StackControl.exec_widenRight (A := Unit) installCrossingFrame hframe
  have h := exec_seq _ _ hstart (StackControl.exec_choose selectFieldSize
    (StackControl.widenLeft (B := _) (stop 14 false))
    (StackControl.widenRight (A := Unit) installCrossingFrame) hfind hfinish)
  have hfuel : fuel ≤ b := Nat.sub_le _ _
  have hb := installCrossingFrameTime_mono (paddingPrime_spec d m).2.2 hfuel
  refine ⟨_, ?_, h⟩
  change _ ≤ prepareFieldScanBound d m + selectFieldSizeBound b + installCrossingFrameTime (2*b) b
  change installCrossingFrameTime q fuel ≤ installCrossingFrameTime (2*b) b at hb
  change u ≤ selectFieldSizeBound b at hu
  omega

/-- The matrix-indexed premise of the existing padding theorem. -/
theorem hseed45946 (d : Nat) (m : Nat) (A : AdjacencyMatrix m) :
    ∃ u ≤ paddingSeedCost d m,
      Exec (paddingSeed d) (paddingSeed d).start (cutoffOutput m (List.ofFn A.bits)) u
        (true, crossingInput d m (List.ofFn A.bits)) :=
  exec_paddingSeed d m (List.ofFn A.bits)

end GraphDomination45946.MachinePadding
