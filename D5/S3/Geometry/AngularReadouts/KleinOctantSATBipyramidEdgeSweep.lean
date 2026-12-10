/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidEdgeSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidEdgeSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parse the endpoint pairs, write all bipyramid rows, and maintain both unary header counters with an explicit finite-stack time bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidBlockWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidEdgeSweep
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (bank unary)
open KleinOctantSATBipyramidBlockWriter (block segment)
open KleinOctantSATAxisGraphWriter (inputRows input_succ)
open StackMachine (Registers set)
set_option autoImplicit false

private def next := seq (StackWords.clear (k:=8) 3) (seq (StackWords.clear 4)
  (seq (StackControl.write 5 (unary 6)) (StackControl.write 8 (unary 12))))
def body := seq (StackParse.readUnary (k:=8) 0 3) (seq (StackParse.readUnary 0 4)
  (seq KleinOctantSATBipyramidBlockWriter.writer next))
private def nextEncoding := Encoding.bool.sum (Encoding.bool.sum
  ((StackControl.writeEncoding (unary 6)).sum (StackControl.writeEncoding (unary 12))))
def bodyEncoding := StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum
  (KleinOctantSATBipyramidBlockWriter.encoding.sum nextEncoding))

private theorem advance (w out : Word) (a b k n z : ℕ) :
    Exec next next.start (state w out a b k n 0 z) (a+2+(b+2+(13+25)))
      (true,state w out 0 0 (k+6) n 0 (z+12)) := by
  let x := state w out a b k n 0 z
  let y := state w out 0 b k n 0 z
  let t := state w out 0 0 k n 0 z
  let u := state w out 0 0 (k+6) n 0 z
  have ha := StackWords.exec_clear (k:=8) 3 x
  have hb := StackWords.exec_clear (k:=8) 4 y
  have hk := StackControl.exec_write (k:=8) 5 (unary 6) t
  have hz := StackControl.exec_write (k:=8) 8 (unary 12) u
  have xy : set x 3 []=y := by funext j; fin_cases j <;> rfl
  have yt : set y 4 []=t := by funext j; fin_cases j <;> rfl
  have tu : set t 5 (unary 6++t 5)=u := by funext j; fin_cases j <;> rfl
  have end' : set u 8 (unary 12++u 8)=state w out 0 0 (k+6) n 0 (z+12) := by funext j; fin_cases j <;> rfl
  rw [xy,show (x 3).length=a from List.length_replicate] at ha
  rw [yt,show (y 4).length=b from List.length_replicate] at hb
  rw [tu] at hk
  rw [end'] at hz
  exact exec_seq _ _ ha (exec_seq _ _ hb (exec_seq _ _ hk hz))

theorem body_run (w out : Word) (a b k n z : ℕ) :
    Exec body body.start (state (SAT.writeNat a++(SAT.writeNat b++w)) out 0 0 k n 0 z)
      (23*a+23*b+140*k+451)
      (true,state w ((block a b k).reverse++out) 0 0 (k+6) n 0 (z+12)) := by
  let l := state (SAT.writeNat a++(SAT.writeNat b++w)) out 0 0 k n 0 z
  let r := state (SAT.writeNat b++w) out a 0 k n 0 z
  let mid := state w out a b k n 0 z
  have ha := StackParse.exec_readUnary_encoded (k:=8) 0 3 (by decide) a (SAT.writeNat b++w) l rfl
  have hb := StackParse.exec_readUnary_encoded (k:=8) 0 4 (by decide) b w r rfl
  have lr : set (set l 0 (SAT.writeNat b++w)) 3 (List.replicate a true)=r := by funext j; fin_cases j <;> rfl
  have rm : set (set r 0 w) 4 (List.replicate b true)=mid := by funext j; fin_cases j <;> rfl
  rw [lr,show (l 3).length=0 from rfl,Nat.zero_add] at ha
  rw [rm,show (r 4).length=0 from rfl,Nat.zero_add] at hb
  have frame (buf : Word) : bank (KleinOctantSATLiteralGraphFields.nums a b k) n buf mid=state w buf a b k n 0 z := by
    funext j; fin_cases j <;> rfl
  have emit := KleinOctantSATBipyramidBlockWriter.block_run a b k n out mid
  rw [frame,frame] at emit
  have run := exec_seq _ _ ha (exec_seq _ _ hb (exec_seq _ _ emit (advance ..)))
  rw [show 2*a+4+(2*b+4+(20*a+20*b+140*k+401+(a+2+(b+2+(13+25)))))=23*a+23*b+140*k+451 by omega] at run
  exact run

def sweep := whileCounter (k:=8) 6 body
def encoding := Encoding.bool.sum bodyEncoding

/-- Covers arbitrary valid rows, including zero rows, repeated edges, and loops. -/
theorem sweep_run {v n : ℕ} (rs : Fin n → Fin 2 → Fin v) (tail out : Word) (k z : ℕ) :
    ∃ t≤n*(46*v+140*(k+6*n)+452)+2,
      Exec sweep sweep.start (state (inputRows rs++tail) out 0 0 k n 0 z) t
        (true,state tail ((segment rs k).reverse++out) 0 0 (k+6*n) 0 0 (z+12*n)) := by
  induction n generalizing k z out with
  | zero =>
    refine ⟨2,by simp,?_⟩
    simp [inputRows,KleinOctantSATBipyramidBlockWriter.segment,KleinOctantSATAxisGraphWriter.blocks,KleinOctantSATAxisTableWords.emit]
    exact exec_whileCounter_done 6 body _ rfl
  | succ n ih =>
    let a := (rs 0 0).val
    let b := (rs 0 1).val
    let rest := inputRows (Fin.tail rs)++tail
    let before := state (SAT.writeNat a++(SAT.writeNat b++rest)) out 0 0 k (n+1) 0 z
    have counter : before 6=true::unary n := List.replicate_succ ..
    have pop : set before 6 (unary n)=state (SAT.writeNat a++(SAT.writeNat b++rest)) out 0 0 k n 0 z := by
      funext j; fin_cases j <;> rfl
    have one := body_run rest out a b k n z
    rw [← pop] at one
    obtain ⟨t,ht,loop⟩ := ih (Fin.tail rs) ((block a b k).reverse++out) (k+6) (z+12)
    have run := exec_whileCounter_next 6 body counter one loop
    refine ⟨23*a+23*b+140*k+451+t+1,?_,?_⟩
    · have ha : a<v := (rs 0 0).isLt
      have hb : b<v := (rs 0 1).isLt
      change 23*a+23*b+140*k+451+t+1≤_
      nlinarith only [ht,ha,hb,Nat.zero_le n]
    · simp only [input_succ,List.append_assoc,KleinOctantSATBipyramidBlockWriter.segment_succ,List.reverse_append]
      rw [show k+6*(n+1)=k+6+6*n by omega,show z+12*(n+1)=z+12+12*n by omega]
      exact run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidEdgeSweep
