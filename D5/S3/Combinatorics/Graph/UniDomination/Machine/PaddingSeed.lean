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

theorem padWord_polyTime_of_countedSeed_and_cell (a d : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    {Cell : Type} (cell : Program 14 Cell) (ec : Encoding Cell)
    (cellCost : Nat → Nat) (hcPoly : PolynomialBound cellCost)
    (hcell : ∀ m (A : AdjacencyMatrix m),
      let q := paddingPrime d m
      let t := paddingIsolates a d m hd h₁ h₄
      let n := paddedOrder m q t
      let data := List.ofFn A.bits
      let frame := emissionFrame a d m hd h₁ h₄ data
      ∀ i f acc, i < n*n →
        ∃ u ≤ cellCost m, Exec cell cell.start (cellState frame i f acc) u
          (flatCellFromCounters m q t data i, cellState frame i f acc)) :
    PolyTime (padWord a d hd h₁ h₄) :=
  padWord_polyTime_of_remaining_programs a d hd h₁ h₄ (paddingSeed d) cell
    (paddingSeedEncoding d) ec (paddingSeedCost d) cellCost
    (paddingSeedCost_polynomial d) hcPoly (hseed45946 d) hcell

#check hseed45946
#check paddingSeedCost_polynomial
#check padWord_polyTime_of_countedSeed_and_cell
#print axioms hseed45946
#print axioms paddingSeedCost_polynomial
#print axioms padWord_polyTime_of_countedSeed_and_cell

end GraphDomination45946.MachinePadding
