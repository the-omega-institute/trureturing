/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingEmitMachine
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Emit Machine for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingEmission
import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixStride

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

private abbrev unary (n : Nat) : Word := List.replicate n true

/-- The cell evaluator sees the flat row-major index in register 6. It
returns the bit in the halt flag and restores all registers. -/
def cellState (frame : Registers 14) (index remaining : Nat) (reversed : Word) : Registers 14 :=
  set (set (set frame 6 (unary index)) 10 (unary remaining)) 12 reversed

def emitBit {L : Type} (cell : Program 14 L) :=
  seq (StackControl.choose cell (push (k := 14) 12 true) (push 12 false))
    (StackWords.increment 6)

def emitBitEncoding {L : Type} (enc : Encoding L) :=
  (StackControl.chooseEncoding enc Encoding.bool).sum Encoding.bool

def emitCells {L : Type} (cell : Program 14 L) := whileCounter 10 (emitBit cell)
def emitCellsEncoding {L : Type} (enc : Encoding L) := Encoding.bool.sum (emitBitEncoding enc)

def cellsFrom (bit : Nat → Bool) (index count : Nat) : Word :=
  List.ofFn (fun i : Fin count => bit (index+i.val))

private theorem cellsFrom_succ (bit : Nat → Bool) (index count : Nat) :
    cellsFrom bit index (count+1) = bit index :: cellsFrom bit (index+1) count := by
  rw [cellsFrom, List.ofFn_succ]
  simp [cellsFrom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem exec_emitBit {L : Type} (cell : Program 14 L)
    (frame : Registers 14) (index remaining : Nat) (reversed : Word)
    (bit : Bool) (time : Nat)
    (hcell : Exec cell cell.start (cellState frame index remaining reversed) time
      (bit, cellState frame index remaining reversed)) :
    Exec (emitBit cell) (emitBit cell).start (cellState frame index remaining reversed)
      (time+4) (true, cellState frame (index+1) remaining (bit::reversed)) := by
  let r := cellState frame index remaining reversed
  let s := set r 12 (bit::reversed)
  have hx : Exec (if bit then push 12 true else push 12 false)
      (if bit then push (k := 14) 12 true else push 12 false).start r 2 (true,s) := by
    cases bit
    · exact exec_push _ _ _
    · exact exec_push _ _ _
  have hh := StackControl.exec_choose cell (push 12 true) (push 12 false) hcell hx
  have hy := StackWords.exec_increment (k := 14) 6 s index rfl
  have ho : set s 6 (unary (index+1)) = cellState frame (index+1) remaining (bit::reversed) := by
    funext j
    fin_cases j <;> rfl
  rw [ho] at hy
  have h := exec_seq _ _ hh hy
  rw [Nat.add_assoc] at h
  exact h

/-- The emitter writes every row-major bit once, even when the evaluator
returns false, and keeps the reverse output on stack 12. -/
theorem exec_emitCells {L : Type} (cell : Program 14 L)
    (frame : Registers 14) (bit : Nat → Bool) (index count cost : Nat) (reversed : Word)
    (hcell : ∀ i f acc, index ≤ i → i < index+count →
      ∃ u ≤ cost, Exec cell cell.start (cellState frame i f acc) u
        (bit i, cellState frame i f acc)) :
    ∃ time ≤ count*(cost+5)+2,
      Exec (emitCells cell) (emitCells cell).start (cellState frame index count reversed) time
        (true, cellState frame (index+count) 0 ((cellsFrom bit index count).reverse ++ reversed)) := by
  induction count generalizing index reversed with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, cellsFrom, List.ofFn_zero,
      List.reverse_nil, List.nil_append]
    exact ⟨2, le_rfl, exec_whileCounter_done 10 _ _ rfl⟩
  | succ count ih =>
    let r := cellState frame index (count+1) reversed
    have hsplit : r 10 = true :: unary count := List.replicate_succ
    have hpop : set r 10 (unary count) = cellState frame index count reversed := by
      funext j
      fin_cases j <;> rfl
    obtain ⟨u,hu,he⟩ := hcell index count reversed le_rfl (by omega)
    have he' := exec_emitBit cell frame index count reversed (bit index) u he
    rw [← hpop] at he'
    obtain ⟨v,hv,hr⟩ := ih (index+1) (bit index::reversed)
      (fun i f acc hlow hhi => hcell i f acc (by omega) (by omega))
    have h := exec_whileCounter_next 10 _ hsplit he' hr
    refine ⟨u+4+v+1, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · change Exec (whileCounter 10 (emitBit cell)) (.inl false) r _ _
      simpa only [cellsFrom_succ, List.reverse_cons, List.append_assoc, List.singleton_append,
        show index+1+count = index+(count+1) by omega] using h

/-- Finish the physical output by reversing the body into register zero and
prepending the order header held in register seven. -/
def finishEmission :=
  seq (StackWords.clear (k := 14) 0) <|
  seq (StackWords.transfer 12 0) <|
  seq (push 0 false) (StackWords.transfer 7 0)

def finishEmissionEncoding :=
  Encoding.bool.sum ((Encoding.fin 3).sum (Encoding.bool.sum (Encoding.fin 3)))

theorem exec_finishEmission (r : Registers 14) (n : Nat) (rev : Word)
    (h₇ : r 7 = unary n) (h₁₂ : r 12 = rev) :
    ∃ out, Exec finishEmission finishEmission.start r
      ((r 0).length + 2*rev.length + 2*n + 8) (true,out) ∧
      out 0 = unary n ++ false :: rev.reverse := by
  let s := set r 0 []
  let u := set (set s 12 []) 0 rev.reverse
  let v := set u 0 (false :: rev.reverse)
  have h₁ := StackWords.exec_clear 0 r
  have h₂ := StackWords.exec_transfer (k := 14) 12 0 (by decide) s
  have hs : s 12 = rev := h₁₂
  rw [hs] at h₂
  have h₂' : Exec (StackWords.transfer 12 0) (StackWords.transfer (k := 14) 12 0).start
      s (2*rev.length+2) (true,u) := by
    change Exec (StackWords.transfer 12 0) 0 s _ _
    simpa [u,s] using h₂
  have h₃ : Exec (push 0 false) false u 2 (true,v) := exec_push _ _ _
  have h₄ := StackWords.exec_transfer (k := 14) 7 0 (by decide) v
  have hv : v 7 = unary n := h₇
  rw [hv, List.length_replicate] at h₄
  have hx := exec_seq _ _ h₁ (exec_seq _ _ h₂' (exec_seq _ _ h₃ h₄))
  have htime : (r 0).length+2 + (2*rev.length+2+(2+(2*n+2))) =
      (r 0).length+2*rev.length+2*n+8 := by omega
  rw [htime] at hx
  refine ⟨_,hx,?_⟩
  simp [v, List.reverse_replicate]

def paddedBitAt {m : Nat} (A : AdjacencyMatrix m) (q t k : Nat) : Bool :=
  let n := paddedOrder m q t
  if h : k < n*n then
    let (i,j) := finProdFinEquiv.symm (⟨k,h⟩ : Fin (n*n))
    paddedCell A q t i j
  else false

theorem cellsFrom_paddedBitAt {m : Nat} (A : AdjacencyMatrix m) (q t : Nat) :
    let n := paddedOrder m q t
    unary n ++ false :: cellsFrom (paddedBitAt A q t) 0 (n*n) =
      (normalizedPaddingMatrix A q t).encode := by
  rw [← emitPadded_eq_encode]
  dsimp only [emitPadded, cellsFrom]
  apply congrArg (fun bits : Fin (paddedOrder m q t * paddedOrder m q t) → Bool =>
    unary (paddedOrder m q t) ++ false :: List.ofFn bits)
  funext k
  simp only [Nat.zero_add]
  unfold paddedBitAt
  simp [k.isLt]

def emitGraph {L : Type} (cell : Program 14 L) := seq (emitCells cell) finishEmission
def emitGraphEncoding {L : Type} (enc : Encoding L) := (emitCellsEncoding enc).sum finishEmissionEncoding

def emissionBound (order cost outputLength : Nat) :=
  order*order*(cost+7)+2*order+outputLength+10

theorem emissionBound_polynomial (order cost outputLength : Nat → Nat)
    (ho : PolynomialBound order) (hc : PolynomialBound cost) (hl : PolynomialBound outputLength) :
    PolynomialBound (fun n => emissionBound (order n) (cost n) (outputLength n)) :=
  ((((ho.mul ho).mul (hc.add (PolynomialBound.constant 7))).add
    ((PolynomialBound.constant 2).mul ho)).add hl).add (PolynomialBound.constant 10)

theorem exec_emitGraph {m : Nat} (A : AdjacencyMatrix m) (q t cost : Nat)
    {L : Type} (cell : Program 14 L) (frame : Registers 14) :
    let n := paddedOrder m q t
    frame 7 = unary n →
    (∀ i f acc, i < n*n →
      ∃ u ≤ cost, Exec cell cell.start (cellState frame i f acc) u
        (paddedBitAt A q t i, cellState frame i f acc)) →
    ∃ time out, time ≤ emissionBound n cost (frame 0).length ∧
      Exec (emitGraph cell) (emitGraph cell).start (cellState frame 0 (n*n) []) time (true,out) ∧
      out 0 = (normalizedPaddingMatrix A q t).encode := by
  dsimp only
  intro h₇ hcell
  let n := paddedOrder m q t
  let bits := cellsFrom (paddedBitAt A q t) 0 (n*n)
  obtain ⟨u,hu,he⟩ := exec_emitCells cell frame (paddedBitAt A q t) 0 (n*n) cost []
    (by intro i f acc _ hi; exact hcell i f acc (by simpa using hi))
  simp only [Nat.zero_add, List.append_nil] at he
  let r := cellState frame (n*n) 0 bits.reverse
  obtain ⟨out,hf,hout⟩ := exec_finishEmission r n bits.reverse h₇ rfl
  have h := exec_seq _ _ he hf
  have hl : bits.length = n*n := by simp [bits,cellsFrom]
  have h₀ : r 0 = frame 0 := rfl
  refine ⟨_, out, ?_, h, ?_⟩
  · simp only [List.length_reverse, hl, h₀, emissionBound]
    change u + ((frame 0).length + 2*(n*n) + 2*n + 8) ≤
      n*n*(cost+7)+2*n+(frame 0).length+10
    rw [Nat.mul_add] at hu ⊢
    omega
  · rw [hout, List.reverse_reverse]
    exact cellsFrom_paddedBitAt A q t

end GraphDomination45946.MachinePadding
