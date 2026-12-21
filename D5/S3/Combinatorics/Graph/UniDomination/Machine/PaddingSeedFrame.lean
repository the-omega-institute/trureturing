/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingSeedFrame
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Seed Frame for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingRemaining

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

/-- Registers at the boundary of the bounded field-size scan. -/
def fieldScanRegisters (m cutoff q fuel : Nat) (data : Word) : Registers 14 :=
  fun j => if j = 7 then Unary m else if j = 8 then Unary cutoff
    else if j = 10 then Unary fuel else if j = 11 then data
    else if j = 13 then Unary m else if j = 14 then Unary q else []

private theorem exec_transferUnary (i j : Fin 15) (hne : i ≠ j) (r : Registers 14)
    (n m : Nat) (hi : r i = Unary n) (hj : r j = Unary m) :
    Exec (StackWords.transfer i j) 0 r (2*n+2)
      (true, set (set r i []) j (Unary (n+m))) := by
  have h := StackWords.exec_transfer i j hne r
  simpa only [hi, hj, List.length_replicate, List.reverse_replicate, List.replicate_add] using h

private theorem exec_copyUnary (i j : Fin 15) (hij : i ≠ j) (hi6 : i ≠ 6)
    (hj6 : j ≠ 6) (r : Registers 14) (n m : Nat)
    (hi : r i = Unary n) (hj : r j = Unary m) (h6 : r 6 = []) :
    Exec (StackWords.copy i j 6) (.inl false) r (m+5*n+6)
      (true, set r j (Unary n)) := by
  simpa only [hi, hj, List.length_replicate] using
    StackWords.exec_copy i j 6 hij hi6 hj6 r h6

def installCrossingFrame :=
  seq (StackWords.clear (k := 14) 10) <|
  seq (StackWords.copy 14 2 6) <|
  seq (StackWords.copy 14 0 6) <|
  seq (StackWords.transfer 0 8) <|
  seq (StackWords.increment 8) <|
  seq (StackWords.increment 8) <|
  seq (StackFrame.lift arithmeticRegister (StackPower.power 1 2)) <|
  seq (StackWords.transfer 3 7) <|
  seq (StackFrame.lift arithmeticRegister (StackPower.power 8 1)) <|
  seq (StackWords.transfer 3 10) <|
  seq (StackWords.increment 10) <|
  seq (StackWords.transfer 2 7) (StackWords.increment 7)

def installCrossingFrameEncoding :=
  let copy := StackWords.copyMapEncoding
  let transfer := Encoding.fin 3
  let bit := Encoding.bool
  bit.sum <| copy.sum <| copy.sum <| transfer.sum <| bit.sum <| bit.sum <|
  (StackPower.encoding 1 2).sum <| transfer.sum <|
  (StackPower.encoding 8 1).sum <| transfer.sum <| bit.sum <| transfer.sum bit

def installCrossingFrameTime (q fuel : Nat) :=
  StackPower.time 1 2 q + StackPower.time 8 1 q + 2*q^2 + 30*q + fuel + 30

theorem exec_installCrossingFrame (m cutoff q fuel : Nat) (data : Word) :
    Exec installCrossingFrame installCrossingFrame.start
      (fieldScanRegisters m cutoff q fuel data) (installCrossingFrameTime q fuel)
      (true, scanRegisters (paddingFrame m q data) (paddedOrder m q 0) (cutoff+q+2) 0 (8*q+1)) := by
  let r := fieldScanRegisters m cutoff q fuel data
  let r₁ := set r 10 []
  let r₂ := set r₁ 2 (Unary q)
  let r₃ := set r₂ 0 (Unary q)
  let r₄ := set (set r₃ 0 []) 8 (Unary (q+cutoff))
  let r₅ := set r₄ 8 (Unary (q+cutoff+1))
  let r₆ := set r₅ 8 (Unary (q+cutoff+1+1))
  let r₇ := set r₆ 3 (Unary (q^2))
  let r₈ := set (set r₇ 3 []) 7 (Unary (q^2+m))
  let r₉ := set r₈ 3 (Unary (8*q))
  let r₁₀ := set (set r₉ 3 []) 10 (Unary (8*q+0))
  let r₁₁ := set r₁₀ 10 (Unary (8*q+0+1))
  let r₁₂ := set (set r₁₁ 2 []) 7 (Unary (q+(q^2+m)))
  have h₁ := StackWords.exec_clear 10 r
  have hf : (r 10).length = fuel := List.length_replicate
  rw [hf] at h₁
  have h₂ := exec_copyUnary 14 2 (by decide) (by decide) (by decide) r₁ q 0 rfl rfl rfl
  have h₃ := exec_copyUnary 14 0 (by decide) (by decide) (by decide) r₂ q 0 rfl rfl rfl
  have h₄ := exec_transferUnary 0 8 (by decide) r₃ q cutoff rfl rfl
  have h₅ := StackWords.exec_increment 8 r₄ (q+cutoff) rfl
  have h₆ := StackWords.exec_increment 8 r₅ (q+cutoff+1) rfl
  have h₇ : Exec (StackFrame.lift arithmeticRegister (StackPower.power 1 2)) (StackPower.power 1 2).start r₆
      (StackPower.time 1 2 q) (true, r₇) := by
    simpa only [Nat.one_mul] using exec_power_lift 1 2 q r₆ rfl rfl rfl rfl rfl
  have h₈ := exec_transferUnary 3 7 (by decide) r₇ (q^2) m rfl rfl
  have h₉ : Exec (StackFrame.lift arithmeticRegister (StackPower.power 8 1)) (StackPower.power 8 1).start r₈
      (StackPower.time 8 1 q) (true, r₉) := by
    simpa only [pow_one] using exec_power_lift 8 1 q r₈ rfl rfl rfl rfl rfl
  have h₁₀ := exec_transferUnary 3 10 (by decide) r₉ (8*q) 0 rfl rfl
  have h₁₁ := StackWords.exec_increment 10 r₁₀ (8*q+0) rfl
  have h₁₂ := exec_transferUnary 2 7 (by decide) r₁₁ q (q^2+m) rfl rfl
  have h₁₃ := StackWords.exec_increment 7 r₁₂ (q+(q^2+m)) rfl
  have hout : set r₁₂ 7 (Unary (q+(q^2+m)+1)) =
      scanRegisters (paddingFrame m q data) (paddedOrder m q 0) (cutoff+q+2) 0 (8*q+1) := by
    have hw : q+cutoff+1+1 = cutoff+q+2 := by omega
    have hn : q+(q^2+m)+1 = paddedOrder m q 0 := by unfold paddedOrder polarityOrder; omega
    funext j
    fin_cases j <;> simp [r₁₂,r₁₁,r₁₀,r₉,r₈,r₇,r₆,r₅,r₄,r₃,r₂,r₁,r,
      fieldScanRegisters,scanRegisters,paddingFrame,hw,hn]
  rw [hout] at h₁₃
  have h := exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃ (exec_seq _ _ h₄
    (exec_seq _ _ h₅ (exec_seq _ _ h₆ (exec_seq _ _ h₇ (exec_seq _ _ h₈
    (exec_seq _ _ h₉ (exec_seq _ _ h₁₀ (exec_seq _ _ h₁₁ (exec_seq _ _ h₁₂ h₁₃)))))))))))
  have ht : fuel+2+(0+5*q+6+(0+5*q+6+(2*q+2+(2+(2+(StackPower.time 1 2 q+
      (2*q^2+2+(StackPower.time 8 1 q+(2*(8*q)+2+(2+(2*q+2+2))))))))))) =
      installCrossingFrameTime q fuel := by
    unfold installCrossingFrameTime
    omega
  rw [ht] at h
  exact h

end GraphDomination45946.MachinePadding
