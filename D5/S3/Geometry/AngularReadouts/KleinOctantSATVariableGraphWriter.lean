/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATVariableGraphWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATVariableGraphWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The compiled stack writer produces the three palette edges and every positive/negative variable triangle from the actual input length, with an exact quadratic instruction count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaGraphWords

import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListGuard
import D5.S0.Computability.BinaryMachine.StackFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableGraphWriter
open Complexity StackProgram KleinOctantSATFormulaColorGraph KleinOctantSATFormulaGraphWords
open KleinOctantSATAxisCycleWriter (Nums Op bank chain chainEncoding chain_run act cost execCost unary)
open StackMachine (Registers set)
set_option autoImplicit false

private def ops : List Op := [.write 0,.write 2,.write 1,.write 2,.write 0,.write 1,.bump 0,.bump 0,.bump 1,.bump 1]
def counters (i : ℕ) : Nums := ![pos i,neg i,2]

private theorem block (i left : ℕ) (out : Word) (r : Registers 8) :
    Exec (chain ops) (chain ops).start (bank (counters i) left out r) (40*i+135)
      (true,bank (counters (i+1)) left (((varTriangle i).flatMap edgeBits).reverse++out) r) := by
  have e := chain_run ops (counters i,out) left r
  let last := ops.foldl (fun s cmd => act cmd s) (counters i,out)
  have nums : last.1=counters (i+1) := by
    funext j; fin_cases j <;> simp [last,ops,act,counters,Function.update,pos,neg] <;> omega
  have bits : last.2=((varTriangle i).flatMap edgeBits).reverse++out := by
    simp [last,ops,act,counters,varTriangle,edgeBits,List.reverse_append,List.append_assoc]
  have time : execCost ops (counters i,out)=40*i+135 := by
    simp [execCost,ops,act,cost,counters,pos,neg]; omega
  change Exec _ _ _ _ (true,bank last.1 left last.2 r) at e
  rwa [nums,bits,time] at e

def sweep := whileCounter (k:=8) 6 (chain ops)
private def batch (i n : ℕ) := (List.range' i n).flatMap (fun j => (varTriangle j).flatMap edgeBits)
private theorem batch_succ (i n : ℕ) : batch i (n+1)=(varTriangle i).flatMap edgeBits++batch (i+1) n := by
  simp [batch,List.range'_succ]

private theorem block_length (i : ℕ) : ((varTriangle i).flatMap edgeBits).length=8*i+24 := by
  simp [varTriangle,edgeBits,pos,neg]; omega

private theorem batch_length (i n : ℕ) : (batch i n).length=8*i*n+4*n^2+20*n := by
  induction n generalizing i with
  | zero => simp [batch]
  | succ n ih => rw [batch_succ,List.length_append,block_length,ih]; ring

private theorem sweep_run (i n : ℕ) (out : Word) (r : Registers 8) :
    Exec sweep sweep.start (bank (counters i) n out r) (40*i*n+20*n^2+116*n+2)
      (true,bank (counters (i+n)) 0 ((batch i n).reverse++out) r) := by
  change Exec (whileCounter 6 (chain ops)) (.inl false) _ _ _
  induction n generalizing i out with
  | zero => simpa [batch] using exec_whileCounter_done 6 (chain ops) (bank (counters i) 0 out r) rfl
  | succ n ih =>
    have counter : bank (counters i) (n+1) out r 6=true::unary n := List.replicate_succ ..
    have pop : set (bank (counters i) (n+1) out r) 6 (unary n)=bank (counters i) n out r := by
      funext j; fin_cases j <;> rfl
    have body := block i n out r
    rw [← pop] at body
    have e := exec_whileCounter_next 6 (chain ops) counter body
      (ih (i+1) (((varTriangle i).flatMap edgeBits).reverse++out))
    rw [batch_succ,List.reverse_append,List.append_assoc]
    rw [show i+1+n=i+(n+1) by omega,
      show 40*i+135+(40*(i+1)*n+20*n^2+116*n+2)+1=40*i*(n+1)+20*(n+1)^2+116*(n+1)+2 by ring] at e
    exact e

private theorem batch_all (n : ℕ) : batch 0 n=(varEdges n).flatMap edgeBits := by
  simp [batch,varEdges,List.range_eq_range',List.flatMap_assoc]

theorem variable_bits (n : ℕ) : ((varEdges n).flatMap edgeBits).length=4*n^2+20*n := by
  simpa [batch_all] using batch_length 0 n

private def fixedBits := (palette.flatMap edgeBits).reverse
private def prepare (j : Fin 9) (v : ℕ) := StackControl.write (k:=8) j (unary v)
private def setup := seq (StackWords.length (k:=8) 0 6 2) (seq (prepare 3 3) (seq (prepare 4 4)
  (seq (prepare 5 2) (StackControl.write 1 fixedBits))))
def writer := seq setup sweep
private def setupEncoding := StackWords.copyMapEncoding.sum ((StackControl.writeEncoding (unary 3)).sum
  ((StackControl.writeEncoding (unary 4)).sum ((StackControl.writeEncoding (unary 2)).sum (StackControl.writeEncoding fixedBits))))
def encoding := setupEncoding.sum (Encoding.bool.sum (chainEncoding ops))

def initial (w : Word) : Registers 8 := fun j => if j=0 then w else []
def written (w : Word) := (palette++varEdges w.length).flatMap edgeBits

private theorem setup_run (w : Word) :
    Exec setup setup.start (initial w) (5*w.length+52)
      (true,bank (counters 0) w.length fixedBits (initial w)) := by
  let r := initial w
  let a := set r 6 (unary w.length)
  let b := set a 3 (unary 3)
  let c := set b 4 (unary 4)
  let d := set c 5 (unary 2)
  have h := StackWords.exec_length (k:=8) 0 6 2 (by decide) (by decide) (by decide) r rfl
  have h₁ := StackControl.exec_write (k:=8) 3 (unary 3) a
  have h₂ := StackControl.exec_write (k:=8) 4 (unary 4) b
  have h₃ := StackControl.exec_write (k:=8) 5 (unary 2) c
  have h₄ := StackControl.exec_write (k:=8) 1 fixedBits d
  have e := exec_seq _ _ h (exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃ h₄)))
  have final : set d 1 (fixedBits++d 1)=bank (counters 0) w.length fixedBits r := by funext j; fin_cases j <;> rfl
  change Exec _ _ _ (0+5*w.length+6+(2*3+1+(2*4+1+(2*2+1+(2*fixedBits.length+1))))) (true,set d 1 (fixedBits++d 1)) at e
  rw [show fixedBits.length=12 by decide,final] at e
  rw [show 0+5*w.length+6+(2*3+1+(2*4+1+(2*2+1+(2*12+1))))=5*w.length+52 by omega] at e
  exact e

theorem writer_run (w : Word) : Exec writer writer.start (initial w) (20*w.length^2+121*w.length+54)
    (true,bank (counters w.length) 0 (written w).reverse (initial w)) := by
  have end' := sweep_run 0 w.length fixedBits (initial w)
  have e := exec_seq _ _ (setup_run w) end'
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,batch_all] at e
  rw [show 5*w.length+52+(20*w.length^2+116*w.length+2)=20*w.length^2+121*w.length+54 by omega] at e
  change Exec (seq setup sweep) (.inl setup.start) _ _ _
  simpa [written,List.flatMap_append,List.reverse_append,fixedBits] using e

private def guardSlot (i : Fin 3) : Fin 12 := ⟨9+i.val,by omega⟩
def workSlot (i : Fin 9) : Fin 12 := ⟨i.val,by omega⟩
private def guard := StackFrame.lift guardSlot KleinOctantLiteralListGuard.validator
def checkedWriter := seq (StackWords.copy (k:=11) 0 9 1) (seq guard (StackFrame.lift workSlot writer))
def checkedEncoding := StackWords.copyMapEncoding.sum (KleinOctantLiteralListGuard.encoding.sum encoding)

theorem checked_run (w : Word) :
    ∃ t rs, t≤20*w.length^2+136*w.length+66 ∧
      StackMachine.runInput (compile checkedWriter checkedEncoding) t w=some ((SAT.decode w).isSome,rs) ∧
      match SAT.decode w with
      | none => t≤15*w.length+12 ∧ rs 0=w
      | some _ => StackFrame.pull workSlot rs=bank (counters w.length) 0 (written w).reverse (initial w) := by
  let orig : Registers 11 := fun j => if j=0 then w else []
  let saved := set orig 9 w
  have cp := StackWords.exec_copy (k:=11) 0 9 1 (by decide) (by decide) (by decide) orig rfl
  change Exec _ _ _ (0+5*w.length+6) (true,saved) at cp
  obtain ⟨t,r,ht,small⟩ := KleinOctantLiteralListGuard.exec_validate w
  have ready : StackFrame.pull guardSlot saved=KleinOctantLiteralListGuard.state w 0 0 := by funext i; fin_cases i <;> rfl
  obtain ⟨mid,g,_,keep⟩ := StackFrame.exec_lift guardSlot (by decide +revert) _ small saved ready
  have clean : StackFrame.pull workSlot mid=initial w := by
    funext i
    change mid (workSlot i)=_
    rw [keep (workSlot i) (by intro j eq; have := congrArg Fin.val eq; change i.val=9+j.val at this; omega)]
    fin_cases i <;> rfl
  cases h : SAT.decode w with
  | none =>
    rw [h] at g
    have e := exec_seq _ _ cp (exec_seq_failure _ (StackFrame.lift workSlot writer) g)
    exact ⟨_,mid,by nlinarith,compile_exec checkedEncoding e,by omega,congrFun clean 0⟩
  | some f =>
    rw [h] at g
    obtain ⟨rs,b,work,_⟩ := StackFrame.exec_lift workSlot (by decide +revert) _ (writer_run w) mid clean
    have e := exec_seq _ _ cp (exec_seq _ _ g b)
    exact ⟨_,rs,by omega,compile_exec checkedEncoding e,work⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableGraphWriter
