/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingSeedTest
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Seed Test for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingSeedFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

/-- Branch on an empty unary stack. The two bit branches have identical code. -/
private def unaryCase {A B : Type} (j : Fin 15) (empty : Program 14 A)
    (nonempty : Program 14 B) := peekCase j empty nonempty nonempty

private def unaryCaseEncoding {A B : Type} (empty : Encoding A) (nonempty : Encoding B) :=
  Encoding.unit.sum (empty.sum (nonempty.sum nonempty))

private theorem exec_unaryCase {A B : Type} (j : Fin 15) (empty : Program 14 A)
    (nonempty : Program 14 B) (r : Registers 14) (n : Nat) (hn : r j = Unary n)
    {t : Nat} {result : Bool × Registers 14}
    (h : if n = 0 then Exec empty empty.start r t result
         else Exec nonempty nonempty.start r t result) :
    Exec (unaryCase j empty nonempty) (.inl ()) r (t+1) result := by
  cases n with
  | zero => exact exec_peekCase_empty j _ _ _ hn (by simpa using h)
  | succ n =>
    have hn' : r j = true :: Unary n := hn
    exact exec_peekCase_one j _ _ _ hn' (by simpa using h)

/-- Consume one copied unary block in the graph field-size test. -/
private def takeBlock : Program 14 (Fin 4) where
  start := 0
  code := fun l =>
    if l = 0 then .pop 2 2 1 1
    else if l = 1 then .pop 1 3 0 0
    else if l = 2 then .halt true else .halt false

private def blockRegisters (r : Registers 14) (remainder pending : Nat) : Registers 14 :=
  set (set r 1 (Unary remainder)) 2 (Unary pending)

private theorem exec_takeBlock (r : Registers 14) (n d : Nat) :
    Exec takeBlock 0 (blockRegisters r n d) (2 * min n d + 2 + (if n < d then 1 else 0))
      (decide (d ≤ n), blockRegisters r (n-d) (d-(n+1))) := by
  induction d generalizing n with
  | zero =>
    simp only [Nat.min_zero, Nat.mul_zero, Nat.zero_add, Nat.not_lt_zero, ite_false, Nat.add_zero,
      Nat.zero_le, decide_true, Nat.sub_zero, Nat.zero_sub]
    apply Exec.next (q' := 2) (r' := blockRegisters r n 0)
    · simp [StackProgram.step, takeBlock, blockRegisters, StackMachine.branch]
    · exact .halt rfl
  | succ d ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_min, Nat.mul_zero, Nat.zero_add, Nat.zero_lt_succ, ite_true,
        Nat.not_succ_le_zero, decide_false, Nat.zero_sub, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      exact .next (q' := 1) (r' := blockRegisters r 0 d) (by
        simp [StackProgram.step, takeBlock, blockRegisters, StackMachine.branch, List.replicate_succ])
        (.next (q' := 3) (r' := blockRegisters r 0 d) (by
          change Sum.inr (3, set (blockRegisters r 0 d) 1 []) = _
          have hsame : blockRegisters r 0 d 1 = [] := rfl
          rw [← hsame, StackWords.set_unchanged]) (.halt rfl))
    | succ n =>
      have hp : StackProgram.step takeBlock 0 (blockRegisters r (n+1) (d+1)) =
          .inr (1, blockRegisters r (n+1) d) := by
        simp [StackProgram.step, takeBlock, blockRegisters, StackMachine.branch, List.replicate_succ]
      have hq : StackProgram.step takeBlock 1 (blockRegisters r (n+1) d) =
          .inr (0, blockRegisters r n d) := by
        change Sum.inr (0, set (blockRegisters r (n+1) d) 1 (Unary n)) = _
        congr 2
        funext j
        fin_cases j <;> rfl
      have hx := Exec.next hp (Exec.next hq (ih n))
      have hmin : min (n+1) (d+1) = min n d + 1 := by omega
      have ht : 2 * min (n+1) (d+1) + 2 + (if n+1 < d+1 then 1 else 0) =
          1+(1+(2 * min n d + 2 + (if n < d then 1 else 0))) := by
        rw [hmin]
        simp only [Nat.add_lt_add_iff_right]
        omega
      rw [ht]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.succ_sub_succ_eq_sub,
        Nat.add_le_add_iff_right] using hx

private def blockTest :=
  seq (StackWords.copy (k := 14) 0 2 6) takeBlock

private def blockTestEncoding := StackWords.copyMapEncoding.sum (Encoding.fin 3)

private def markExact :=
  seq (StackWords.increment (k := 14) 3) (stop 14 false)

private def tryBlock :=
  StackControl.choose blockTest (stop 14 true) (stop 14 false)

private def remainderStep := unaryCase 1 markExact tryBlock

private def remainderStepEncoding :=
  unaryCaseEncoding (Encoding.bool.sum Encoding.unit)
    (StackControl.chooseEncoding blockTestEncoding Encoding.unit)

private def remainderLoop := loop remainderStep

private def divisorRegisters (r : Registers 14) (remainder pending : Nat) (exactHit : Bool) :
    Registers 14 :=
  set (blockRegisters r remainder pending) 3 (if exactHit then [true] else [])

private theorem divisorRegisters_zero (r : Registers 14)
    (h₁ : r 1 = []) (h₂ : r 2 = []) (h₃ : r 3 = []) :
    divisorRegisters r 0 0 false = r := by
  funext j
  by_cases hj₁ : j = 1
  · subst j; exact h₁.symm
  by_cases hj₂ : j = 2
  · subst j; exact h₂.symm
  by_cases hj₃ : j = 3
  · subst j; exact h₃.symm
  simp [divisorRegisters, blockRegisters, StackMachine.set, hj₁, hj₂, hj₃]

private theorem exec_remainderStep (r : Registers 14) (n d : Nat)
    (h₀ : r 0 = Unary d) (h₆ : r 6 = []) :
    ∃ t ≤ 8*d+14,
      Exec remainderStep remainderStep.start (divisorRegisters r n 0 false) t
        (decide (0 < n ∧ d ≤ n),
          divisorRegisters r (n-d) (if n = 0 then 0 else d-(n+1)) (decide (n = 0))) := by
  let input := divisorRegisters r n 0 false
  by_cases hn : n = 0
  · subst n
    have hi := StackWords.exec_increment 3 input 0 rfl
    have hiout : set input 3 (Unary 1) = divisorRegisters r 0 0 true :=
      StackWords.set_overwrite _ _ _ _
    rw [hiout] at hi
    have hm := exec_seq _ _ hi (exec_stop 14 false (divisorRegisters r 0 0 true))
    have h := exec_unaryCase 1 markExact tryBlock input 0 rfl (by exact hm)
    refine ⟨4, by omega, ?_⟩
    simpa [remainderStep, unaryCase, peekCase] using h
  · let copy := divisorRegisters r n d false
    let out := divisorRegisters r (n-d) (d-(n+1)) false
    have hcopy := StackWords.exec_copy (k := 14) 0 2 6 (by decide) (by decide) (by decide)
      input (by exact h₆)
    have hi₀ : input 0 = Unary d := h₀
    have hi₂ : input 2 = [] := rfl
    rw [hi₀, hi₂, List.length_replicate, List.length_nil, Nat.zero_add] at hcopy
    have hc : set input 2 (Unary d) = copy := by
      funext j
      by_cases hj : j = 3
      · subst j; rfl
      · simp [copy, input, divisorRegisters, blockRegisters, StackMachine.set, hj]
        split <;> rfl
    rw [hc] at hcopy
    let base := set r 3 []
    have horigin (a b : Nat) : divisorRegisters r a b false = blockRegisters base a b := by
      funext j
      by_cases hj : j = 3
      · subst j; rfl
      · simp [base, divisorRegisters, blockRegisters, StackMachine.set, hj]
    have ht := exec_takeBlock base n d
    rw [← horigin, ← horigin] at ht
    have hb := exec_seq _ _ hcopy ht
    let cost := 5*d+6+(2 * min n d + 2 + (if n < d then 1 else 0))
    have hcost : cost+2 ≤ 8*d+14 := by
      have hmin := Nat.min_le_right n d
      dsimp [cost]
      split <;> omega
    have hstart : tryBlock.start = .inl (.inl (.inl false)) := rfl
    by_cases hd : d ≤ n
    · simp only [hd, decide_true] at hb
      have hx := StackControl.exec_choose blockTest (stop 14 true) (stop 14 false) hb
        (exec_stop 14 true out)
      have hy := exec_unaryCase 1 markExact tryBlock input n (by rfl)
        (t := cost+1) (by simp only [hn, hstart, ite_false]; exact hx)
      refine ⟨cost+2, hcost, ?_⟩
      simpa [remainderStep, unaryCase, peekCase, Nat.add_assoc, hn, hd, Nat.pos_of_ne_zero hn, out] using hy
    · simp only [hd, decide_false] at hb
      have hx := StackControl.exec_choose blockTest (stop 14 true) (stop 14 false) hb
        (exec_stop 14 false out)
      have hy := exec_unaryCase 1 markExact tryBlock input n (by rfl)
        (t := cost+1) (by simp only [hn, hstart, ite_false]; exact hx)
      refine ⟨cost+2, hcost, ?_⟩
      simpa [remainderStep, unaryCase, peekCase, Nat.add_assoc, hn, hd, out] using hy

private theorem exec_remainderLoop (r : Registers 14) (n d : Nat)
    (hd : 0 < d) (h₀ : r 0 = Unary d) (h₆ : r 6 = []) :
    ∃ t pending, t ≤ (n+1)*(8*d+14) ∧ pending ≤ d ∧
      Exec remainderLoop remainderLoop.start (divisorRegisters r n 0 false) t
        (true, divisorRegisters r 0 pending (decide (d ∣ n))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨t, ht, hstep⟩ := exec_remainderStep r n d h₀ h₆
    by_cases hn : n = 0
    · subst n
      have hs : Exec remainderStep remainderStep.start (divisorRegisters r 0 0 false) t
          (false, divisorRegisters r 0 0 true) := by simpa using hstep
      exact ⟨t, 0, by simpa using ht, Nat.zero_le _, by
        simpa only [Nat.dvd_zero, decide_true, remainderLoop, loop] using exec_loop_exit remainderStep hs⟩
    · by_cases hdn : d ≤ n
      · have hpend : d-(n+1) = 0 := by omega
        have hs : Exec remainderStep remainderStep.start (divisorRegisters r n 0 false) t
            (true, divisorRegisters r (n-d) 0 false) := by
          simpa [hn, Nat.pos_of_ne_zero hn, hdn, hpend] using hstep
        obtain ⟨u, p, hu, hp, hr⟩ := ih (n-d) (by omega)
        have he := exec_loop_next remainderStep hs hr
        have hdvd : d ∣ n-d ↔ d ∣ n := by
          simp only [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_eq_sub_mod hdn]
        have hb := Nat.mul_le_mul_right (8*d+14) (show n-d+2 ≤ n+1 by omega)
        have htime : t+u ≤ (n+1)*(8*d+14) := by
          calc
            t+u ≤ (8*d+14)+(n-d+1)*(8*d+14) := Nat.add_le_add ht hu
            _ = (n-d+2)*(8*d+14) := by ring
            _ ≤ _ := hb
        simp only [hdvd] at he
        exact ⟨t+u, p, htime, hp, he⟩
      · have hsub : n-d = 0 := by omega
        have hdvd : ¬d ∣ n := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (by omega : n < d)]
          exact hn
        have hs : Exec remainderStep remainderStep.start (divisorRegisters r n 0 false) t
            (false, divisorRegisters r 0 (d-(n+1)) false) := by
          simpa [hn, hdn, hsub] using hstep
        refine ⟨t, d-(n+1), ht.trans ?_, Nat.sub_le _ _, ?_⟩
        · exact Nat.le_mul_of_pos_left _ (by omega)
        · simpa only [hdvd, decide_false, remainderLoop, loop] using exec_loop_exit remainderStep hs

private def finishDivisor :=
  seq (StackWords.clear (k := 14) 2)
    (unaryCase 3 (stop 14 false) (StackWords.clear 3))

private def finishDivisorEncoding :=
  Encoding.bool.sum (unaryCaseEncoding Encoding.unit Encoding.bool)

private def divisorTest :=
  seq (StackWords.copy (k := 14) 14 1 6) <| seq remainderLoop finishDivisor

private def divisorTestEncoding :=
  StackWords.copyMapEncoding.sum (remainderStepEncoding.sum finishDivisorEncoding)

private def divisorTestBound (q d : Nat) :=
  (q+1)*(8*d+14) + 5*q + d + 12

private theorem exec_divisorTest (r : Registers 14) (q d : Nat)
    (hq : r 14 = Unary q) (h₀ : r 0 = Unary d) (hd : 0 < d)
    (h₁ : r 1 = []) (h₂ : r 2 = []) (h₃ : r 3 = []) (h₆ : r 6 = []) :
    ∃ t ≤ divisorTestBound q d,
      Exec divisorTest divisorTest.start r t (decide (d ∣ q), r) := by
  have hcopy := StackWords.exec_copy (k := 14) 14 1 6 (by decide) (by decide) (by decide) r h₆
  have hc : set r 1 (Unary q) = divisorRegisters r q 0 false := by
    funext j
    by_cases hj₂ : j = 2
    · subst j; exact h₂
    by_cases hj₃ : j = 3
    · subst j; exact h₃
    simp [divisorRegisters, blockRegisters, StackMachine.set, hj₂, hj₃]
  rw [hq, h₁, List.length_replicate, List.length_nil, Nat.zero_add, hc] at hcopy
  obtain ⟨u, p, hu, hp, hr⟩ := exec_remainderLoop r q d hd h₀ h₆
  let b := decide (d ∣ q)
  let out := divisorRegisters r 0 p b
  let mid := divisorRegisters r 0 0 b
  have hclear := StackWords.exec_clear 2 out
  have hlen : (out 2).length = p := List.length_replicate
  have hmid : set out 2 [] = mid := by
    funext j
    by_cases hj : j = 2 <;> simp [out, mid, divisorRegisters, blockRegisters, StackMachine.set, hj]
  rw [hlen,hmid] at hclear
  have hrestore := divisorRegisters_zero r h₁ h₂ h₃
  have hfinish : ∃ v ≤ 4, Exec (unaryCase 3 (stop 14 false) (StackWords.clear 3))
      (.inl ()) mid v (b, r) := by
    cases hb : b
    · have hm : mid = r := by simpa [mid, hb] using hrestore
      have hz : mid 3 = Unary 0 := by rw [hm]; exact h₃
      have hs := exec_unaryCase 3 (stop 14 false) (StackWords.clear 3) mid 0 hz
        (result := (false, r)) (t := 1) (by
          have hs := exec_stop 14 false mid
          have he : (false, mid) = (false, r) := congrArg (Prod.mk false) hm
          rw [he] at hs
          exact hs)
      exact ⟨2, by decide, hs⟩
    · have hl : (mid 3).length = 1 := by simp [mid,b,hb,divisorRegisters]
      have hout : set mid 3 [] = r := by
        rw [show set mid 3 [] = divisorRegisters r 0 0 false from StackWords.set_overwrite _ _ _ _]
        exact hrestore
      have hc := StackWords.exec_clear 3 mid
      rw [hl,hout] at hc
      have hm : mid 3 = Unary 1 := by simp [mid,hb,divisorRegisters,List.replicate_succ]
      have hs := exec_unaryCase 3 (stop 14 false) (StackWords.clear 3) mid 1 hm
        (t := 3) (by exact hc)
      exact ⟨4, le_rfl, hs⟩
  obtain ⟨v, hv, hf⟩ := hfinish
  have h := exec_seq _ _ hcopy (exec_seq _ _ hr (exec_seq _ _ hclear hf))
  refine ⟨_, ?_, h⟩
  unfold divisorTestBound
  omega

private def divisorStep :=
  StackControl.choose divisorTest
    (StackControl.widenLeft (B := Bool) (stop 14 false))
    (StackControl.widenRight (A := Unit) (StackWords.increment 0))

private def divisorStepEncoding :=
  StackControl.chooseEncoding divisorTestEncoding (Encoding.unit.sum Encoding.bool)

private def divisorScan := whileCounter 4 divisorStep

private def divisorScanRegisters (r : Registers 14) (candidate fuel : Nat) : Registers 14 :=
  set (set r 0 (Unary candidate)) 4 (Unary fuel)

private theorem divisorTestBound_mono (q : Nat) {d e : Nat} (h : d ≤ e) :
    divisorTestBound q d ≤ divisorTestBound q e := by
  unfold divisorTestBound
  gcongr

private theorem exec_divisorScan (r : Registers 14) (q candidate fuel : Nat)
    (hq : r 14 = Unary q) (h₁ : r 1 = []) (h₂ : r 2 = []) (h₃ : r 3 = []) (h₆ : r 6 = [])
    (hl : 2 ≤ candidate) (hh : candidate+fuel ≤ q) :
    ∃ t next left, t ≤ fuel*(divisorTestBound q q+3)+2 ∧ next ≤ q ∧ left ≤ fuel ∧
      Exec divisorScan divisorScan.start (divisorScanRegisters r candidate fuel) t
        ((firstWithin (fun j => decide (j ∣ q)) candidate fuel).isNone,
          divisorScanRegisters r next left) := by
  induction fuel generalizing candidate with
  | zero =>
    refine ⟨2, candidate, 0, by simp, by omega, le_rfl, ?_⟩
    exact exec_whileCounter_done 4 divisorStep (divisorScanRegisters r candidate 0) rfl
  | succ fuel ih =>
    let input := divisorScanRegisters r candidate (fuel+1)
    let popped := divisorScanRegisters r candidate fuel
    have hpop : set input 4 (Unary fuel) = popped := StackWords.set_overwrite _ _ _ _
    have hsplit : input 4 = true :: Unary fuel := rfl
    obtain ⟨t, ht, he⟩ := exec_divisorTest popped q candidate hq rfl (by omega) h₁ h₂ h₃ h₆
    have ht' := ht.trans (divisorTestBound_mono q (show candidate ≤ q by omega))
    rw [← hpop] at he
    by_cases hd : candidate ∣ q
    · simp only [hd, decide_true] at he
      have hstop := StackControl.exec_widenLeft (B := Bool) _ (exec_stop 14 false (set input 4 (Unary fuel)))
      have hstep := StackControl.exec_choose divisorTest
        (StackControl.widenLeft (B := Bool) (stop 14 false))
        (StackControl.widenRight (A := Unit) (StackWords.increment 0)) he hstop
      have h := exec_whileCounter_failure 4 divisorStep hsplit hstep
      rw [hpop] at h
      refine ⟨t+1+1, candidate, fuel, ?_, by omega, by omega, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · simpa only [firstWithin, hd, decide_true, ite_true, Option.isNone_some, divisorScan, whileCounter] using h
    · simp only [hd, decide_false] at he
      have hinc := StackWords.exec_increment 0 (set input 4 (Unary fuel)) candidate rfl
      have hout : set (set input 4 (Unary fuel)) 0 (Unary (candidate+1)) =
          divisorScanRegisters r (candidate+1) fuel := by
        funext j
        fin_cases j <;> rfl
      rw [hout] at hinc
      have hgo := StackControl.exec_widenRight (A := Unit) _ hinc
      have hstep := StackControl.exec_choose divisorTest
        (StackControl.widenLeft (B := Bool) (stop 14 false))
        (StackControl.widenRight (A := Unit) (StackWords.increment 0)) he hgo
      obtain ⟨u, next, left, hu, hn, hf, hrest⟩ := ih (candidate+1) (by omega) (by omega)
      have he := exec_whileCounter_next 4 divisorStep hsplit hstep hrest
      refine ⟨t+2+u+1, next, left, ?_, hn, by omega, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · simpa only [firstWithin, hd, decide_false, Bool.false_eq_true, ite_false, divisorScan, whileCounter] using he

private theorem firstWithin_divisor_isNone (q candidate fuel : Nat) :
    (firstWithin (fun j => decide (j ∣ q)) candidate fuel).isNone = true ↔
    ∀ j, candidate ≤ j → j < candidate+fuel → ¬ j ∣ q := by
  induction fuel generalizing candidate with
  | zero =>
    simp only [firstWithin, Option.isNone_none, Nat.add_zero, true_iff]
    omega
  | succ fuel ih =>
    rw [firstWithin]
    by_cases hd : candidate ∣ q
    · simp only [hd, decide_true, ite_true, Option.isNone_some, Bool.false_eq_true, false_iff]
      intro h
      exact h candidate le_rfl (by omega) hd
    · simp only [hd, decide_false, Bool.false_eq_true, ite_false, ih]
      constructor
      · intro h j hj hk
        by_cases he : j = candidate
        · simpa only [he] using hd
        · exact h j (by omega) (by omega)
      · intro h j hj hk
        exact h j (by omega) (by omega)

private def setupTest :=
  seq (StackWords.copy (k := 14) 14 4 6) <|
  seq (StackWords.decrement 4) <|
  seq (StackWords.decrement 4) (StackControl.write 0 (Unary 2))

private def setupTestEncoding :=
  StackWords.copyMapEncoding.sum <|
    Encoding.bool.sum <| Encoding.bool.sum (StackControl.writeEncoding (Unary 2))

private def finishTest (result : Bool) :=
  seq (StackWords.clear (k := 14) 0) <|
  seq (StackWords.clear 4) (stop 14 result)

private def finishTestEncoding := Encoding.bool.sum (Encoding.bool.sum Encoding.unit)

private def smallPrimeTest :=
  seq setupTest (StackControl.choose divisorScan (finishTest true) (finishTest false))

private def smallPrimeTestEncoding :=
  setupTestEncoding.sum <|
    StackControl.chooseEncoding (Encoding.bool.sum divisorStepEncoding) finishTestEncoding

def fieldSizeTestBound (q : Nat) :=
  q*(divisorTestBound q q+3)+8*q+24

theorem fieldSizeTestBound_mono {q cap : Nat} (h : q ≤ cap) :
    fieldSizeTestBound q ≤ fieldSizeTestBound cap := by
  unfold fieldSizeTestBound divisorTestBound
  gcongr

theorem fieldSizeTestBound_polynomial : PolynomialBound fieldSizeTestBound := by
  unfold fieldSizeTestBound divisorTestBound
  repeat first
    | exact PolynomialBound.identity
    | apply PolynomialBound.add
    | apply PolynomialBound.mul
    | apply PolynomialBound.constant

private theorem exec_setupTest (r : Registers 14) (q : Nat)
    (hq : r 14 = Unary q) (h₀ : r 0 = []) (h₄ : r 4 = []) (h₆ : r 6 = []) :
    Exec setupTest setupTest.start r (5*q+15) (true, divisorScanRegisters r 2 (q-2)) := by
  let r₁ := set r 4 (Unary q)
  let r₂ := set r₁ 4 (Unary (q-1))
  let r₃ := set r₂ 4 (Unary (q-1-1))
  have hc := StackWords.exec_copy (k := 14) 14 4 6 (by decide) (by decide) (by decide) r h₆
  rw [hq,h₄,List.length_replicate,List.length_nil,Nat.zero_add] at hc
  have hd := StackWords.exec_decrement 4 r₁ q rfl
  have hd' := StackWords.exec_decrement 4 r₂ (q-1) rfl
  have hw := StackControl.exec_write 0 (Unary 2) r₃
  have hout : set r₃ 0 (Unary 2 ++ r₃ 0) = divisorScanRegisters r 2 (q-2) := by
    have hsub : q-1-1 = q-2 := by omega
    funext j
    fin_cases j <;> simp [r₃,r₂,r₁,divisorScanRegisters,StackMachine.set,hsub,h₀]
  rw [hout] at hw
  have h := exec_seq _ _ hc (exec_seq _ _ hd (exec_seq _ _ hd' hw))
  have ht : 5*q+6+(2+(2+(2*(Unary 2).length+1))) = 5*q+15 := by
    simp only [List.length_replicate]
  rw [ht] at h
  exact h

private theorem exec_finishTest (r : Registers 14) (next left : Nat)
    (h₀ : r 0 = []) (h₄ : r 4 = []) (result : Bool) :
    Exec (finishTest result) (finishTest result).start (divisorScanRegisters r next left)
      (next+left+5) (result, r) := by
  let mid := set (divisorScanRegisters r next left) 0 []
  have hclear := StackWords.exec_clear 0 (divisorScanRegisters r next left)
  have hl : (divisorScanRegisters r next left 0).length = next := List.length_replicate
  rw [hl] at hclear
  have hclear' := StackWords.exec_clear 4 mid
  have hm : (mid 4).length = left := List.length_replicate
  have hout : set mid 4 [] = r := by
    funext j
    by_cases hj₀ : j = 0
    · subst j; exact h₀.symm
    by_cases hj₄ : j = 4
    · subst j; exact h₄.symm
    simp [mid,divisorScanRegisters,StackMachine.set,hj₀,hj₄]
  rw [hm,hout] at hclear'
  have h := exec_seq _ _ hclear (exec_seq _ _ hclear' (exec_stop 14 result r))
  have htime : next+2+(left+2+1) = next+left+5 := by omega
  rw [htime] at h
  exact h

private theorem exec_smallPrimeTest (r : Registers 14) (q : Nat) (hql : 2 ≤ q)
    (hq : r 14 = Unary q) (h₀ : r 0 = []) (h₁ : r 1 = []) (h₂ : r 2 = [])
    (h₃ : r 3 = []) (h₄ : r 4 = []) (h₆ : r 6 = []) :
    ∃ t ≤ fieldSizeTestBound q, Exec smallPrimeTest smallPrimeTest.start r t (decide q.Prime, r) := by
  have hsetup := exec_setupTest r q hq h₀ h₄ h₆
  obtain ⟨t, next, left, ht, hn, hl, he⟩ :=
    exec_divisorScan r q 2 (q-2) hq h₁ h₂ h₃ h₆ le_rfl (by omega)
  have hprime : (firstWithin (fun j => decide (j ∣ q)) 2 (q-2)).isNone = decide q.Prime := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, firstWithin_divisor_isNone, Nat.prime_def_lt']
    have hs : 2+(q-2) = q := by omega
    simp only [hs, hql, true_and]
  rw [hprime] at he
  have hfinish : Exec (if decide q.Prime then finishTest true else finishTest false)
      (if decide q.Prime then finishTest true else finishTest false).start
      (divisorScanRegisters r next left) (next+left+5) (decide q.Prime, r) := by
    cases hb : decide q.Prime
    · exact exec_finishTest r next left h₀ h₄ false
    · exact exec_finishTest r next left h₀ h₄ true
  have h := exec_seq _ _ hsetup
    (StackControl.exec_choose divisorScan (finishTest true) (finishTest false) he hfinish)
  refine ⟨_, ?_, h⟩
  have hmul := Nat.mul_le_mul_right (divisorTestBound q q+3) (Nat.sub_le q 2)
  unfold fieldSizeTestBound
  omega

private def fieldStep :=
  StackControl.choose smallPrimeTest
    (StackControl.widenLeft (B := Bool) (stop 14 false))
    (StackControl.widenRight (A := Unit) (StackWords.increment 14))

/-- Search exactly the allocated unary graph field-size interval.
False signals a selected size, and true signals exhaustion. -/
def selectFieldSize := whileCounter 10 fieldStep

def selectFieldSizeEncoding :=
  Encoding.bool.sum <|
    StackControl.chooseEncoding smallPrimeTestEncoding (Encoding.unit.sum Encoding.bool)

def selectFieldSizeBound (b : Nat) := b*(fieldSizeTestBound (2*b)+3)+2

theorem selectFieldSizeBound_polynomial : PolynomialBound selectFieldSizeBound :=
  (PolynomialBound.identity.mul
    ((fieldSizeTestBound_polynomial.comp ((PolynomialBound.constant 2).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 3))).add (PolynomialBound.constant 2)

private theorem exec_selectFieldSize_from (m cutoff q fuel cap selected : Nat) (data : Word)
    (hmin : 2 ≤ q) (hmax : q+fuel ≤ cap+1)
    (hfirst : firstWithin (fun n => decide n.Prime) q fuel = some selected) :
    ∃ t ≤ fuel*(fieldSizeTestBound cap+3)+2,
      Exec selectFieldSize selectFieldSize.start (fieldScanRegisters m cutoff q fuel data) t
        (false, fieldScanRegisters m cutoff selected (fuel-(selected-q+1)) data) := by
  induction fuel generalizing q with
  | zero => simp [firstWithin] at hfirst
  | succ fuel ih =>
    let input := fieldScanRegisters m cutoff q (fuel+1) data
    let popped := fieldScanRegisters m cutoff q fuel data
    have hsplit : input 10 = true :: Unary fuel := rfl
    have hpop : set input 10 (Unary fuel) = popped := by
      funext j
      fin_cases j <;> rfl
    obtain ⟨t, ht, he⟩ := exec_smallPrimeTest popped q hmin rfl rfl rfl rfl rfl rfl rfl
    have ht' := ht.trans (fieldSizeTestBound_mono (show q ≤ cap by omega))
    rw [← hpop] at he
    rw [firstWithin] at hfirst
    by_cases hq : q.Prime
    · simp only [hq, decide_true, ite_true, Option.some.injEq] at hfirst
      subst selected
      simp only [hq, decide_true] at he
      have hstop := StackControl.exec_widenLeft (B := Bool) _ (exec_stop 14 false (set input 10 (Unary fuel)))
      have hstep := StackControl.exec_choose smallPrimeTest
        (StackControl.widenLeft (B := Bool) (stop 14 false))
        (StackControl.widenRight (A := Unit) (StackWords.increment 14)) he hstop
      have h := exec_whileCounter_failure 10 fieldStep hsplit hstep
      rw [hpop] at h
      refine ⟨t+1+1, ?_, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · simpa only [selectFieldSize, whileCounter, Nat.sub_self, Nat.zero_add, Nat.add_sub_cancel] using h
    · simp only [hq, decide_false, Bool.false_eq_true, ite_false] at hfirst
      simp only [hq, decide_false] at he
      have hinc := StackWords.exec_increment 14 (set input 10 (Unary fuel)) q rfl
      have hout : set (set input 10 (Unary fuel)) 14 (Unary (q+1)) =
          fieldScanRegisters m cutoff (q+1) fuel data := by
        funext j
        fin_cases j <;> rfl
      rw [hout] at hinc
      have hgo := StackControl.exec_widenRight (A := Unit) _ hinc
      have hstep := StackControl.exec_choose smallPrimeTest
        (StackControl.widenLeft (B := Bool) (stop 14 false))
        (StackControl.widenRight (A := Unit) (StackWords.increment 14)) he hgo
      obtain ⟨u, hu, hrest⟩ := ih (q+1) (by omega) (by omega) hfirst
      have h := exec_whileCounter_next 10 fieldStep hsplit hstep hrest
      have hlo := (firstWithin_eq_some.mp hfirst).1
      have hleft : fuel-(selected-(q+1)+1) = fuel+1-(selected-q+1) := by omega
      rw [hleft] at h
      refine ⟨t+2+u+1, ?_, h⟩
      rw [Nat.succ_mul]
      omega

theorem exec_selectFieldSize (d m : Nat) (data : Word) :
    let b := paddingPrimeBound d m
    let q := paddingPrime d m
    ∃ t ≤ selectFieldSizeBound b,
      Exec selectFieldSize selectFieldSize.start
        (fieldScanRegisters m (sourceCutoffNat m) (b+1) b data) t
        (false, fieldScanRegisters m (sourceCutoffNat m) q (b-(q-(b+1)+1)) data) := by
  let b := paddingPrimeBound d m
  have hb : 16 ≤ b := Nat.le_max_left _ _
  exact exec_selectFieldSize_from m (sourceCutoffNat m) (b+1) b (2*b) (paddingPrime d m)
    data (by omega) (by omega) (firstWithin_paddingPrime d m)

end GraphDomination45946.MachinePadding
