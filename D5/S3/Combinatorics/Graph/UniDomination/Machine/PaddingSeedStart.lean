/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingSeedStart
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Seed Start for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingSeedFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

/-- Match one of the sixteen lower-bound cells or extend the bound by one. -/
private def floorStep : Program 14 (Fin 3) where
  start := 0
  code := fun l => if l = 0 then .pop 0 1 2 2
    else if l = 1 then .push 10 true 2 else .halt true

private def floorRegisters (r : Registers 14) (left fuel bound : Nat) : Registers 14 :=
  set (set (set r 0 (Unary left)) 1 (Unary fuel)) 10 (Unary bound)

private theorem exec_floorStep (r : Registers 14) (left fuel bound : Nat) :
    ∃ t ≤ 3, Exec floorStep floorStep.start (floorRegisters r left fuel bound) t
      (true, floorRegisters r (left-1) fuel (bound+(if left = 0 then 1 else 0))) := by
  cases left with
  | zero =>
    refine ⟨3, le_rfl, ?_⟩
    have hzero : set (floorRegisters r 0 fuel bound) 0 [] = floorRegisters r 0 fuel bound := by
      funext j
      fin_cases j <;> rfl
    apply Exec.next (q' := 1) (r' := floorRegisters r 0 fuel bound)
    · change Sum.inr (1, set (floorRegisters r 0 fuel bound) 0 []) = _
      rw [hzero]
    · exact .next (q' := 2) (r' := floorRegisters r 0 fuel (bound+1)) (by
        change Sum.inr (2, set (floorRegisters r 0 fuel bound) 10 (Unary (bound+1))) = _
        rw [show set (floorRegisters r 0 fuel bound) 10 (Unary (bound+1)) =
          floorRegisters r 0 fuel (bound+1) from StackWords.set_overwrite _ _ _ _]) (.halt rfl)
  | succ left =>
    refine ⟨2, by decide, ?_⟩
    simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, Nat.reduceEqDiff, and_false, ite_false,
      Nat.add_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    apply Exec.next (q' := 2) (r' := floorRegisters r left fuel bound)
    · change Sum.inr (2, set (floorRegisters r (left+1) fuel bound) 0 (Unary left)) = _
      congr 2
      funext j
      fin_cases j <;> rfl
    · exact .halt rfl

private theorem exec_floor (r : Registers 14) (left fuel bound : Nat) :
    ∃ t ≤ 4*fuel+2, Exec (whileCounter 1 floorStep) (.inl false)
      (floorRegisters r left fuel bound) t
      (true, floorRegisters r (left-fuel) 0 (bound+(fuel-left))) := by
  induction fuel generalizing left bound with
  | zero =>
    exact ⟨2, le_rfl, by simpa using
      exec_whileCounter_done 1 floorStep (floorRegisters r left 0 bound) (by rfl)⟩
  | succ fuel ih =>
    let bump := if left = 0 then 1 else 0
    obtain ⟨t, ht, he⟩ := exec_floorStep r left fuel bound
    obtain ⟨u, hu, hr⟩ := ih (left-1) (bound+bump)
    have hpop : set (floorRegisters r left (fuel+1) bound) 1 (Unary fuel) =
        floorRegisters r left fuel bound := by
      funext j
      fin_cases j <;> rfl
    rw [← hpop] at he
    have h := exec_whileCounter_next 1 floorStep
      (r := floorRegisters r left (fuel+1) bound)
      (by rfl : floorRegisters r left (fuel+1) bound 1 = true :: Unary fuel) he hr
    have hl : left-1-fuel = left-(fuel+1) := by omega
    have hb : bound+bump+(fuel-(left-1)) = bound+(fuel+1-left) := by
      dsimp [bump]
      split <;> omega
    rw [hl,hb] at h
    exact ⟨t+u+1, by omega, h⟩

def prepareFieldScan (d : Nat) :=
  seq (StackWords.clear (k := 14) 9) <|
  seq (StackWords.clear 10) <|
  seq (StackWords.copy 8 2 6) <|
  seq (StackWords.increment 2) <|
  seq (StackWords.increment 2) <|
  seq (StackFrame.lift arithmeticRegister (StackPower.power d 1)) <|
  seq (StackWords.clear 2) <|
  seq (StackWords.transfer 3 10) <|
  seq (StackWords.copy 10 0 6) <|
  seq (StackControl.write 1 (Unary 16)) <|
  seq (whileCounter 1 floorStep) <|
  seq (StackWords.clear 0) <|
  seq (StackWords.copy 10 14 6) (StackWords.increment 14)

def prepareFieldScanEncoding (d : Nat) :=
  let bit := Encoding.bool
  let copy := StackWords.copyMapEncoding
  bit.sum <| bit.sum <| copy.sum <| bit.sum <| bit.sum <| (StackPower.encoding d 1).sum <|
  bit.sum <| (Encoding.fin 3).sum <| copy.sum <|
  (StackControl.writeEncoding (Unary 16)).sum <| (bit.sum (Encoding.fin 2)).sum <|
  bit.sum <| copy.sum bit

def prepareFieldScanBound (d m : Nat) :=
  let cap := 16*m+3
  let b := paddingPrimeBound d m
  StackPower.time d 1 cap + 6*cap + 13*b + 16*m + 135

private theorem linearPowerTime_mono (d : Nat) {m n : Nat} (h : m ≤ n) :
    StackPower.time d 1 m ≤ StackPower.time d 1 n := by
  change _ + (d * m ^ 0) * (11*m+9) + 8 ≤ _ + (d * n ^ 0) * (11*n+9) + 8
  simp only [StackPower.time, pow_zero, Nat.mul_one]
  gcongr

theorem exec_prepareFieldScan (d m : Nat) (data : Word) :
    let b := paddingPrimeBound d m
    ∃ t ≤ prepareFieldScanBound d m, Exec (prepareFieldScan d) (prepareFieldScan d).start
      (cutoffOutput m data) t (true, fieldScanRegisters m (sourceCutoffNat m) (b+1) b data) := by
  let s := sourceCutoffNat m
  let n := d*(s+2)
  let b := paddingPrimeBound d m
  let rem := cutoffFuel m-(s+1)
  let r := cutoffOutput m data
  let r₁ := set r 9 []
  let r₂ := set r₁ 10 []
  let r₃ := set r₂ 2 (Unary s)
  let r₄ := set r₃ 2 (Unary (s+1))
  let r₅ := set r₄ 2 (Unary (s+1+1))
  let r₆ := set r₅ 3 (Unary n)
  let r₇ := set r₆ 2 []
  let r₈ := set (set r₇ 3 []) 10 (Unary n)
  let r₉ := set r₈ 0 (Unary n)
  let r₁₀ := floorRegisters r₈ n 16 n
  let r₁₁ := floorRegisters r₈ (n-16) 0 b
  let r₁₂ := set r₁₁ 0 []
  let r₁₃ := set r₁₂ 14 (Unary b)
  have h₁ := StackWords.exec_clear 9 r
  have h₂ := StackWords.exec_clear 10 r₁
  have h₃ := StackWords.exec_copy (k := 14) 8 2 6 (by decide) (by decide) (by decide) r₂ rfl
  have h₄ := StackWords.exec_increment 2 r₃ s rfl
  have h₅ := StackWords.exec_increment 2 r₄ (s+1) rfl
  have h₆ : Exec (StackFrame.lift arithmeticRegister (StackPower.power d 1)) (StackPower.power d 1).start
      r₅ (StackPower.time d 1 (s+2)) (true, r₆) := by
    simpa only [pow_one] using exec_power_lift d 1 (s+2) r₅ rfl rfl rfl rfl rfl
  have h₇ := StackWords.exec_clear 2 r₆
  have h₈ := StackWords.exec_transfer (k := 14) 3 10 (by decide) r₇
  have h₉ := StackWords.exec_copy (k := 14) 10 0 6 (by decide) (by decide) (by decide) r₈ rfl
  have h₁₀ := StackControl.exec_write 1 (Unary 16) r₉
  have hstart : set r₉ 1 (Unary 16 ++ r₉ 1) = r₁₀ := by
    funext j
    fin_cases j <;> rfl
  have hb : n+(16-n) = b := by
    change n+(16-n) = max 16 n
    omega
  obtain ⟨t, ht, h₁₁⟩ := exec_floor r₈ n 16 n
  rw [hb] at h₁₁
  rw [hstart] at h₁₀
  have h₁₂ := StackWords.exec_clear 0 r₁₁
  have h₁₃ := StackWords.exec_copy (k := 14) 10 14 6 (by decide) (by decide) (by decide) r₁₂ rfl
  have h₁₄ := StackWords.exec_increment 14 r₁₃ b rfl
  have hfin : set r₁₃ 14 (Unary (b+1)) = fieldScanRegisters m s (b+1) b data := by
    funext j
    fin_cases j <;> rfl
  rw [hfin] at h₁₄
  have hs : r₂ 8 = Unary s := rfl
  have hzero : r₂ 2 = [] := rfl
  rw [hs,hzero] at h₃
  have hn : r₇ 3 = Unary n := rfl
  have hnil : r₇ 10 = [] := rfl
  rw [hn, hnil, List.reverse_replicate, List.append_nil] at h₈
  have h₈' : r₈ 10 = Unary n := rfl
  have h₈₀ : r₈ 0 = [] := rfl
  rw [h₈', h₈₀] at h₉
  have h₁₂₁₀ : r₁₂ 10 = Unary b := rfl
  have h₁₂₁₄ : r₁₂ 14 = [] := rfl
  rw [h₁₂₁₀,h₁₂₁₄] at h₁₃
  have h := exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃ (exec_seq _ _ h₄
    (exec_seq _ _ h₅ (exec_seq _ _ h₆ (exec_seq _ _ h₇ (exec_seq _ _ h₈
    (exec_seq _ _ h₉ (exec_seq _ _ h₁₀ (exec_seq _ _ h₁₁ (exec_seq _ _ h₁₂
    (exec_seq _ _ h₁₃ h₁₄))))))))))))
  refine ⟨_, ?_, h⟩
  have hcap : s+2 ≤ 16*m+3 := by have := sourceCutoffNat_le m; omega
  have hpow := linearPowerTime_mono d hcap
  have hnb : n ≤ b := Nat.le_max_right _ _
  have hm : s+rem ≤ 16*m+2 := by
    have := sourceCutoffNat_le m
    dsimp [rem, cutoffFuel]
    omega
  have hr₉ : (r 9).length = s := List.length_replicate
  have hr₁₁₀ : (r₁ 10).length = rem := List.length_replicate
  have hr₆₂ : (r₆ 2).length = s+2 := List.length_replicate
  have hr₁₁₀' : (r₁₁ 0).length = n-16 := List.length_replicate
  rw [hr₉, hr₁₁₀, hr₆₂, hr₁₁₀']
  simp only [List.length_replicate, List.length_nil, Nat.zero_add]
  change _ ≤ StackPower.time d 1 (16*m+3) + 6*(16*m+3) + 13*b + 16*m + 135
  omega

end GraphDomination45946.MachinePadding
