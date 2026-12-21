/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CValidationCounts
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Validation Counts for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CValidationBlocks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946 GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)
open scoped BigOperators

/-- The shared matrix and the scratch space needed for indexed reads. -/
structure ValidationFrame (r : CellRegisters) (n bound : Nat) : Prop where
  order : r 13 = Unary n
  size : n*n ≤ bound
  dataSize : (r 11).length ≤ bound
  empty0 : r 0 = []
  empty1 : r 1 = []
  empty2 : r 2 = []
  empty4 : r 4 = []
  empty5 : r 5 = []

theorem ValidationFrame.setIndex {r : CellRegisters} {n bound : Nat} (h : ValidationFrame r n bound)
    {reg : CellReg} (hr : IndexRegister reg) (v : Nat) :
    ValidationFrame (set r reg (Unary v)) n bound := by
  rcases h with ⟨ho,hs,hd,h₀,h₁,h₂,h₄,h₅⟩
  rcases hr with (rfl | rfl | rfl) <;> constructor <;> simp_all

def incidenceBit (data : Word) (n i j : Nat) : Bool := data[n*i+j]?.getD false

theorem payloadBits_eq_incidenceBit (p : Nat) (data : Word) (i j : Fin (3*p)) :
    payloadBits p data i j = incidenceBit data (3*p) i.val j.val := by
  simp [payloadBits,incidenceBit,Nat.mul_comm,Nat.add_comm]

theorem ValidationFrame.read {r : CellRegisters} {n bound : Nat} (h : ValidationFrame r n bound)
    (row col : CellReg) (hr : IndexRegister row) (hc : IndexRegister col)
    (i j : Nat) (hi : i < n) (hj : j < n) (hri : r row = Unary i) (hcj : r col = Unary j) :
    Run (indexedBit row col) r (incidenceBit (r 11) n i j) r (bitCost bound) := by
  have haddr : n*i+j ≤ n*n := by
    have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at hm
    omega
  have hn : n ≤ n*n := by
    have hnpos : 1 ≤ n := by omega
    simpa using Nat.mul_le_mul_left n hnpos
  exact run_indexedBit row col hr hc r n i j bound h.order hri hcj h.empty0 h.empty1 h.empty2
    h.empty4 h.empty5 ((hi.le.trans hn).trans h.size) (haddr.trans h.size) h.dataSize

def countOnes (bit : Nat → Bool) (n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, if bit i then 1 else 0

theorem countOnes_eq_card (bit : Nat → Bool) (n : Nat) :
    countOnes bit n = (Finset.univ.filter fun i : Fin n => bit i.val = true).card := by
  calc
    countOnes bit n = ∑ i : Fin n, if bit i.val then (1 : Nat) else 0 :=
      (Fin.sum_univ_eq_sum_range (fun i => if bit i then (1 : Nat) else 0) n).symm
    _ = _ := Finset.sum_boole (fun i : Fin n => bit i.val = true) Finset.univ

private def countState (r : CellRegisters) (left count : Nat) : CellRegisters :=
  set (set r 10 (Unary left)) 12 (Unary count)

private def countStep (test : CellBlock) : CellBlock :=
  choose test (inc 12) (CellBlock.halt true)

private theorem run_countStep (test : CellBlock) (r : CellRegisters) (i count : Nat)
    (bit : Bool) (cost : Nat)
    (e : Run test (countState r i count) bit (countState r i count) cost) :
    Run (countStep test) (countState r i count) true
      (countState r i (count+(if bit then 1 else 0))) (cost+2) := by
  cases bit
  · exact (e.onFalse (yes := inc 12) (run_halt true _)).weaken (by omega)
  · exact e.onTrue (no := CellBlock.halt true) (by
      simpa [countState] using run_inc 12 (countState r i count) count (by simp [countState]))

private theorem run_countLoop (test : CellBlock) (r : CellRegisters) (bit : Nat → Bool) (n cost : Nat)
    (step : ∀ i < n, ∀ count, Run test (countState r i count) (bit i) (countState r i count) cost)
    (start : Nat) :
    Run (counter 10 (countStep test)) (countState r n start) true
      (countState r 0 (start+countOnes bit n)) (n*(cost+3)+2) := by
  induction n generalizing start with
  | zero =>
    have e := exec_whileCounter_done 10 (countStep test).program (countState r 0 start)
      (by simp [countState])
    refine ⟨2, by omega, ?_⟩
    simpa [counter,whileCounter,countOnes] using e
  | succ n ih =>
    let next := start + if bit n then 1 else 0
    have hn : countState r (n+1) start 10 = true :: Unary n := by
      simp [countState,List.replicate_succ]
    have hpop : set (countState r (n+1) start) 10 (Unary n) = countState r n start := by
      rw [countState, set_comm (a := 12) (b := 10) (by decide)]
      simp [countState]
    obtain ⟨t,ht,he⟩ := run_countStep test r n start (bit n) cost (step n (by omega) start)
    obtain ⟨u,hu,hr⟩ := ih (fun i hi => step i (by omega)) next
    have hc : next + countOnes bit n = start + countOnes bit (n+1) := by
      simp only [next,countOnes,Finset.sum_range_succ]
      omega
    refine ⟨t+u+1, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [← hpop] at he
      have hr' : Exec (whileCounter (10 : CellReg) (countStep test).program) (.inl false)
          (countState r n next) u (true,countState r 0 (start+countOnes bit (n+1))) := by
        simpa only [hc,counter,whileCounter] using hr
      simpa only [counter,whileCounter] using
        exec_whileCounter_next 10 (countStep test).program hn he hr'

def lineBit (column : Bool) (data : Word) (n fixed moving : Nat) : Bool :=
  if column then incidenceBit data n moving fixed else incidenceBit data n fixed moving

private def lineRead (column : Bool) : CellBlock :=
  if column then indexedBit 10 7 else indexedBit 7 10

/-- Count a row or column and compare the unary count with three. -/
def checkLine (column : Bool) : CellBlock :=
  copy 13 10 5 >>>₁ counter 10 (countStep (lineRead column)) >>>₁
    writeWord 3 (Unary 3) >>>₁
    clearAfter 12 (clearAfter 3 (both (compareSub false 12 3 9) (compareSub false 3 12 9)))

def lineCost (bound : Nat) : Nat :=
  5*bound+6 + (bound*(bitCost bound+3)+2) + (bound+90)

theorem run_checkLine (column : Bool) (r : CellRegisters) (n i bound : Nat)
    (frame : ValidationFrame r n bound) (hi : i < n) (hbound : n ≤ bound)
    (h₇ : r 7 = Unary i) (h₁₀ : r 10 = []) (h₁₂ : r 12 = [])
    (h₃ : r 3 = []) (h₉ : r 9 = []) :
    Run (checkLine column) r (decide (countOnes (lineBit column (r 11) n i) n = 3)) r
      (lineCost bound) := by
  let bit := lineBit column (r 11) n i
  let count := countOnes bit n
  have e₁ : Run (copy 13 10 5) r true (countState r n 0) (5*n+6) := by
    have hs : (set r (10 : CellReg) (Unary n)) 12 = [] := by simpa using h₁₂
    have he : countState r n 0 = set r 10 (Unary n) := by
      change set (set r 10 (Unary n)) 12 [] = set r 10 (Unary n)
      rw [← hs]
      exact StackWords.set_unchanged _ _
    simpa [he,h₁₀,frame.order] using
      run_copy 13 10 5 (by decide) (by decide) (by decide) r frame.empty5
  have step (j : Nat) (hj : j < n) (k : Nat) :
      Run (lineRead column) (countState r j k) (bit j) (countState r j k) (bitCost bound) := by
    let s := countState r j k
    have f : ValidationFrame s n bound := by
      rcases frame.setIndex (reg := 10) (Or.inr (Or.inr rfl)) j with ⟨ho,hs,hd,h₀,h₁,h₂,h₄,h₅⟩
      exact ⟨by simpa [s,countState] using ho,hs,by simpa [s,countState] using hd,
        by simpa [s,countState] using h₀,by simpa [s,countState] using h₁,
        by simpa [s,countState] using h₂,by simpa [s,countState] using h₄,
        by simpa [s,countState] using h₅⟩
    have hrow : s 7 = Unary i := by simp [s,countState,h₇]
    have hscan : s 10 = Unary j := by simp [s,countState]
    cases column
    · simpa [s,countState,bit,lineBit,lineRead] using
        f.read 7 10 (Or.inl rfl) (Or.inr (Or.inr rfl)) i j hi hj hrow hscan
    · simpa [s,countState,bit,lineBit,lineRead] using
        f.read 10 7 (Or.inr (Or.inr rfl)) (Or.inl rfl) j i hj hi hscan hrow
  let u := set r 12 (Unary count)
  have e₂ : Run (counter 10 (countStep (lineRead column))) (countState r n 0) true u
      (n*(bitCost bound+3)+2) := by
    simpa [countState,u,count,← h₁₀] using run_countLoop (lineRead column) r bit n _ step 0
  let v := set u 3 (Unary 3)
  have e₃ : Run (writeWord 3 (Unary 3)) u true v 7 := by
    simpa [u,v,h₃] using run_writeWord u 3 (Unary 3)
  have hv : v 12 = Unary count := by simp [u,v]
  have hv₃ : v 3 = Unary 3 := by simp [v]
  have hv₉ : v 9 = [] := by simp [u,v,h₉]
  have a := run_compareSub false 12 3 9 (by decide) (by decide) (by decide) v count 3 hv hv₃ hv₉
  have b := run_compareSub false 3 12 9 (by decide) (by decide) (by decide) v 3 count hv₃ hv hv₉
  have ea : Run (compareSub false 12 3 9) v (decide (3 ≤ count)) v 32 := by
    simp only [Bool.false_and,Bool.false_eq_true,ite_false] at a
    exact a.weaken (by have := Nat.min_le_right count 3; omega)
  have eb : Run (compareSub false 3 12 9) v (decide (count ≤ 3)) v 32 := by
    simp only [Bool.false_and,Bool.false_eq_true,ite_false] at b
    exact b.weaken (by have := Nat.min_le_left 3 count; omega)
  have ebit : (decide (3 ≤ count) && decide (count ≤ 3)) = decide (count = 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    omega
  have e₄ := run_clearAfter (j := 12) (run_clearAfter (j := 3) (run_both ea eb))
  have hu : set v 3 [] = u := by
    have hs : u 3 = [] := by simpa [u] using h₃
    simp [v,← hs]
  have hr : set u 12 [] = r := by simp [u,← h₁₂]
  rw [hu,hr,ebit,hv₃,show u 12 = Unary count by simp [u]] at e₄
  simp only [List.length_replicate] at e₄
  have hcount : count ≤ n := by
    change countOnes bit n ≤ n
    rw [countOnes_eq_card]
    exact (Finset.card_filter_le _ _).trans (by simp)
  change Run (checkLine column) r (decide (count = 3)) r (lineCost bound)
  refine (e₁.then (e₂.then (e₃.then e₄))).weaken ?_
  have hm := Nat.mul_le_mul_right (bitCost bound+3) hbound
  unfold lineCost
  omega

def checkLines (column : Bool) : CellBlock := scanAll 7 (checkLine column)

def linesCost (bound : Nat) : Nat := scanCost bound (lineCost bound)

theorem run_checkLines (column : Bool) (r : CellRegisters) (n bound : Nat)
    (frame : ValidationFrame r n bound) (hbound : n ≤ bound)
    (h₇ : r 7 = []) (h₁₀ : r 10 = []) (h₁₂ : r 12 = []) (h₃ : r 3 = []) (h₉ : r 9 = []) :
    Run (checkLines column) r
      (decide (∀ i : Fin n, countOnes (lineBit column (r 11) n i.val) n = 3))
      r (linesCost bound) := by
  apply run_scanAll 7 (checkLine column) r
    (fun i => countOnes (lineBit column (r 11) n i) n = 3) n bound (lineCost bound)
    (by decide) (by decide) frame.empty5 h₇ frame.order hbound
  intro i hi
  simpa using run_checkLine column (set r 7 (Unary i)) n i bound
    (frame.setIndex (Or.inl rfl) i) hi hbound (by simp) (by simp [h₁₀]) (by simp [h₁₂])
    (by simp [h₃]) (by simp [h₉])

theorem lineCount_row (p : Nat) (data : Word) (i : Fin (3*p)) :
    countOnes (lineBit false data (3*p) i.val) (3*p) = (triples (payloadBits p data) i).card := by
  simp only [countOnes_eq_card,triples,lineBit,Bool.false_eq_true,ite_false,payloadBits_eq_incidenceBit]

theorem lineCount_col (p : Nat) (data : Word) (j : Fin (3*p)) :
    countOnes (lineBit true data (3*p) j.val) (3*p) = (incident (triples (payloadBits p data)) j).card := by
  simp only [countOnes_eq_card,incident,mem_triples,lineBit,ite_true,payloadBits_eq_incidenceBit]

end Foucaud45946.Machine
