/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CValidationBlocks
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Validation Blocks for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CMachine

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

/-- Clear a scratch stack on either result of a test. -/
def clearAfter (j : CellReg) (test : CellBlock) : CellBlock :=
  choose test (clear j >>>₁ CellBlock.halt true) (clear j >>>₁ CellBlock.halt false)

theorem run_clearAfter {j : CellReg} {test : CellBlock} {r s : CellRegisters}
    {bit : Bool} {cost : Nat} (h : Run test r bit s cost) :
    Run (clearAfter j test) r bit (set s j []) (cost + ((s j).length + 3)) := by
  have hc := run_clear j s
  cases bit
  · exact h.onFalse (hc.then (run_halt false _))
  · exact h.onTrue (hc.then (run_halt true _))

/-- Registers seven and eight hold row indices. Register ten holds the inner scan index. -/
def IndexRegister (j : CellReg) : Prop := j = 7 ∨ j = 8 ∨ j = 10

/-- Read a row-major bit and restore the five temporary stacks. -/
def indexedBit (row col : CellReg) : CellBlock :=
  copy row 1 5 >>>₁ mulAdd 13 1 4 2 5 >>>₁
  copy col 2 5 >>>₁ transfer 2 4 >>>₁ clearAfter 4 lookup

def bitCost (bound : Nat) : Nat := 50 * (bound + 1)

theorem run_indexedBit (row col : CellReg) (hr : IndexRegister row) (hc : IndexRegister col)
    (r : CellRegisters) (n i j bound : Nat)
    (hn : r 13 = Unary n) (hi : r row = Unary i) (hj : r col = Unary j)
    (h₀ : r 0 = []) (h₁ : r 1 = []) (h₂ : r 2 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (hI : i ≤ bound) (hAddr : n*i+j ≤ bound) (hData : (r 11).length ≤ bound) :
    Run (indexedBit row col) r ((r 11)[n*i+j]?.getD false) r (bitCost bound) := by
  have hr₁ : row ≠ 1 := by rcases hr with (rfl | rfl | rfl) <;> decide
  have hr₅ : row ≠ 5 := by rcases hr with (rfl | rfl | rfl) <;> decide
  have hc₂ : col ≠ 2 := by rcases hc with (rfl | rfl | rfl) <;> decide
  have hc₄ : col ≠ 4 := by rcases hc with (rfl | rfl | rfl) <;> decide
  have hc₅ : col ≠ 5 := by rcases hc with (rfl | rfl | rfl) <;> decide
  let a := set r 1 (Unary i)
  let b := set r 4 (Unary (i*n))
  let c := set b 2 (Unary j)
  let d := set r 4 (Unary (n*i+j))
  have e₁ : Run (copy row 1 5) r true a (5*i+6) := by
    simpa [a,h₁,hi] using run_copy row 1 5 hr₁ hr₅ (by decide) r h₅
  have e₂ : Run (mulAdd 13 1 4 2 5) a true b (i*(7*n+9)+2) := by
    simpa [a,b,← h₁] using
      run_mulAdd 13 1 4 2 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a i n 0 (by simp [a]) (by simp [a,hn]) (by simp [a,h₄])
        (by simp [a,h₂]) (by simp [a,h₅])
  have e₃ : Run (copy col 2 5) b true c (5*j+6) := by
    simpa [b,c,hc₄,hj,h₂] using run_copy col 2 5 hc₂ hc₅ (by decide) b (by simp [b,h₅])
  have e₄ : Run (transfer 2 4) c true d (2*j+2) := by
    have e := run_add 2 4 (by decide) c j (i*n) (by simp [c]) (by simp [b,c])
    have he : set (set c 2 []) 4 (Unary (j+i*n)) = d := by
      rw [show set c 2 [] = b by simp [c, ← (show b 2 = [] by simp [b,h₂])]]
      simp [b,d, Nat.add_comm, Nat.mul_comm]
    rwa [he] at e
  have e₅ : Run lookup d ((r 11)[n*i+j]?.getD false) d
      (6*(r 11).length+7*(n*i+j)+15) := by
    simpa [d] using run_lookup d (n*i+j) (by simp [d,h₀]) (by simp [d,h₁]) (by simp [d])
  have e₆ : Run (clearAfter 4 lookup) d ((r 11)[n*i+j]?.getD false) r
      (6*(r 11).length+7*(n*i+j)+15+(n*i+j+3)) := by
    simpa [d,← h₄] using run_clearAfter (j := 4) e₅
  refine (e₁.then (e₂.then (e₃.then (e₄.then e₆)))).weaken ?_
  rw [show i*(7*n+9) = 7*(n*i)+9*i by ring]
  unfold bitCost
  omega

/-- Test a predicate at each index, consuming an internal unary loop counter. -/
def scanAll (fuel : CellReg) (body : CellBlock) : CellBlock :=
  copy 13 fuel 5 >>>₁ clearAfter fuel (counter fuel body)

def scanCost (bound cost : Nat) : Nat :=
  5*bound+6 + (bound*(cost+1)+2) + (bound+3)

private theorem allFin_succ (good : Nat → Prop) (n : Nat) :
    (∀ i : Fin (n+1), good i.val) ↔ (∀ i : Fin n, good i.val) ∧ good n := by
  constructor
  · intro h
    exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩
  · intro h i
    by_cases hi : i.val < n
    · exact h.1 ⟨i.val,hi⟩
    · have he : i.val = n := by omega
      simpa only [he] using h.2

private theorem run_descendingAll (fuel : CellReg) (body : CellBlock)
    (r : CellRegisters) (good : Nat → Prop) [DecidablePred good] (n cost : Nat)
    (step : ∀ i < n, Run body (set r fuel (Unary i)) (decide (good i))
      (set r fuel (Unary i)) cost) :
    ∃ left ≤ n, Run (counter fuel body) (set r fuel (Unary n))
      (decide (∀ i : Fin n, good i.val)) (set r fuel (Unary left)) (n*(cost+1)+2) := by
  induction n with
  | zero =>
    have h : ∀ i : Fin 0, good i.val := fun i => Fin.elim0 i
    exact ⟨0, by rfl, ⟨2, by omega, by
      rw [decide_eq_true h]
      simpa only [counter, whileCounter] using
        exec_whileCounter_done fuel body.program (set r fuel (Unary 0)) (by simp)⟩⟩
  | succ n ih =>
    have hn : (set r fuel (Unary (n+1))) fuel = true :: Unary n := by
      simp [List.replicate_succ]
    have e := step n (by omega)
    obtain ⟨t,ht,he⟩ := e
    have he' : Exec body.program body.program.start
        (set (set r fuel (Unary (n+1))) fuel (Unary n)) t
        (decide (good n),set r fuel (Unary n)) := by simpa only [StackWords.set_overwrite] using he
    by_cases hg : good n
    · obtain ⟨left,hl,u,hu,hu'⟩ := ih (fun i hi => step i (by omega))
      rw [decide_eq_true hg] at he'
      refine ⟨left, by omega, t+u+1, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · simpa only [counter, whileCounter, allFin_succ, hg, and_true] using
          exec_whileCounter_next fuel body.program hn he' (by
            simpa only [counter, whileCounter, StackWords.set_overwrite] using hu')
    · rw [decide_eq_false hg] at he'
      refine ⟨n, by omega, t+1, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hbad : ¬ (∀ i : Fin (n+1), good i.val) := fun h => hg (h (Fin.last n))
        simpa only [counter, whileCounter, hbad, decide_false, StackWords.set_overwrite] using
          exec_whileCounter_failure fuel body.program hn he'

theorem run_scanAll (fuel : CellReg) (body : CellBlock) (r : CellRegisters)
    (good : Nat → Prop) [DecidablePred good] (n bound cost : Nat)
    (hf₁ : 13 ≠ fuel) (hf₂ : fuel ≠ 5) (hs : r 5 = []) (hf : r fuel = [])
    (hn : r 13 = Unary n) (hbound : n ≤ bound)
    (step : ∀ i < n, Run body (set r fuel (Unary i)) (decide (good i))
      (set r fuel (Unary i)) cost) :
    Run (scanAll fuel body) r (decide (∀ i : Fin n, good i.val)) r (scanCost bound cost) := by
  have e₁ : Run (copy 13 fuel 5) r true (set r fuel (Unary n)) (5*n+6) := by
    simpa [hf,hn] using run_copy 13 fuel 5 hf₁ (by decide) hf₂ r hs
  obtain ⟨left,hl,e₂⟩ := run_descendingAll fuel body r good n cost step
  have e₃ := run_clearAfter (j := fuel) e₂
  have he : set (set r fuel (Unary left)) fuel [] = r := by simp [← hf]
  rw [he] at e₃
  simp only [StackMachine.set_same,List.length_replicate] at e₃
  refine (e₁.then e₃).weaken ?_
  have hm := Nat.mul_le_mul_right (cost+1) hbound
  unfold scanCost
  omega

/-- Branch on a test and return the negated bit. -/
def negate (test : CellBlock) : CellBlock :=
  choose test (CellBlock.halt false) (CellBlock.halt true)

theorem run_negate {test : CellBlock} {r : CellRegisters} {b : Bool} {cost : Nat}
    (e : Run test r b r cost) : Run (negate test) r (!b) r (cost+1) := by
  cases b
  · exact e.onFalse (run_halt true r)
  · exact e.onTrue (run_halt false r)

/-- Stop at the first failing test. -/
def both (left right : CellBlock) : CellBlock :=
  choose left right (CellBlock.halt false)

theorem run_both {left right : CellBlock} {r : CellRegisters} {b c : Bool}
    {lc rc : Nat} (e : Run left r b r lc) (f : Run right r c r rc) :
    Run (both left right) r (b && c) r (lc+rc+1) := by
  cases b
  · exact (e.onFalse (yes := right) (run_halt false r)).weaken (by omega)
  · exact (e.onTrue (no := CellBlock.halt false) f).weaken (by omega)

end Foucaud45946.Machine
