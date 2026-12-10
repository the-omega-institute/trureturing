/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathInputSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathInputSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read the numbered source endpoints from unary input and emit all original three-edge paths in order. The remaining input, previous output and a saved counter survive the loop. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathStreamWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathInputSweep
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATLiteralGraphFields (nums)
open KleinOctantSATAxisCycleWriter (bank unary)
open KleinOctantSATPathStreamWriter (writer block_run output)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (Registers set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def readPair := seq (StackParse.readUnary (k:=8) 0 3) (StackParse.readUnary 0 5)
private def shiftRight := StackTableauArithmetic.addLength (k:=8) 7 5 2
private def advance := seq (StackWords.clear (k:=8) 3)
  (seq (StackWords.clear 5) (StackControl.write 4 (unary 2)))
def body := seq readPair (seq shiftRight (seq (writer .legs) advance))
def sweep := whileCounter (k:=8) 6 body
def encoding := Encoding.bool.sum ((StackParse.readUnaryEncoding.sum StackParse.readUnaryEncoding).sum
  (StackTableauArithmetic.addEncoding.sum ((KleinOctantSATPathStreamWriter.encoding .legs).sum
    (Encoding.bool.sum (Encoding.bool.sum (StackControl.writeEncoding (unary 2)))))))

theorem emit_run (w out : Word) (x k z n v saved : ℕ) :
    Exec (writer .legs) (writer .legs).start (state w out x k z n v saved) (5*x+20*k+5*z+43)
      (true,state w ((output .legs x k z).reverse++out) x k z n v saved) := by
  let r := state w out x k z n v saved
  have frame (buf : Word) : bank (nums x k z) n buf r=state w buf x k z n v saved := by
    funext j; fin_cases j <;> rfl
  simpa only [frame,KleinOctantSATPathStreamWriter.steps] using block_run .legs x k z n out r

private theorem read_run (a b k n v z : ℕ) (w out : Word) :
    Exec readPair readPair.start (state (edgeBits (a,b)++w) out 0 k 0 n v z) (2*a+4+(2*b+4))
      (true,state w out a k b n v z) := by
  let x := state (SAT.writeNat a++(SAT.writeNat b++w)) out 0 k 0 n v z
  let y := state (SAT.writeNat b++w) out a k 0 n v z
  have one := StackParse.exec_readUnary_encoded (k:=8) 0 3 (by decide) a (SAT.writeNat b++w) x rfl
  have two := StackParse.exec_readUnary_encoded (k:=8) 0 5 (by decide) b w y rfl
  have xy : set (set x 0 (SAT.writeNat b++w)) 3 (List.replicate a true)=y := by funext j; fin_cases j <;> rfl
  have yz : set (set y 0 w) 5 (List.replicate b true)=state w out a k b n v z := by funext j; fin_cases j <;> rfl
  rw [xy,show (x 3).length=0 by rfl,Nat.zero_add] at one
  rw [yz,show (y 5).length=0 by rfl,Nat.zero_add] at two
  simp only [edgeBits,List.append_assoc]
  exact exec_seq _ _ one two

private theorem shift_run (a b k n v z : ℕ) (w out : Word) :
    Exec shiftRight shiftRight.start (state w out a k b n v z) (5*v+4)
      (true,state w out a k (v+b) n v z) := by
  let r := state w out a k b n v z
  have h := StackTableauArithmetic.exec_addLength (k:=8) 7 5 2 (by decide) (by decide) (by decide) r rfl
  have eq : set r 5 (List.replicate v true++r 5)=state w out a k (v+b) n v z := by
    funext j; fin_cases j <;> first | rfl | exact (List.replicate_add ..).symm
  rwa [show (r 7).length=v from List.length_replicate,eq] at h

private theorem advance_run (a b k n v z : ℕ) (w out : Word) :
    Exec advance advance.start (state w out a k b n v z) (a+2+(b+2+5)) (true,state w out 0 (k+2) 0 n v z) := by
  let x := state w out a k b n v z
  let y := state w out 0 k b n v z
  let t := state w out 0 k 0 n v z
  have one := StackWords.exec_clear (k:=8) 3 x
  have two := StackWords.exec_clear (k:=8) 5 y
  have inc := StackControl.exec_write (k:=8) 4 (unary 2) t
  have xy : set x 3 []=y := by funext j; fin_cases j <;> rfl
  have yt : set y 5 []=t := by funext j; fin_cases j <;> rfl
  have end' : set t 4 (unary 2++t 4)=state w out 0 (k+2) 0 n v z := by funext j; fin_cases j <;> rfl
  rw [xy,show (x 3).length=a from List.length_replicate] at one
  rw [yt,show (y 5).length=b from List.length_replicate] at two
  rw [end'] at inc
  exact exec_seq _ _ one (exec_seq _ _ two inc)

def edgeTime (a b k v : ℕ) := 8*a+8*b+20*k+11*v+64

theorem body_run (a b k n v z : ℕ) (tail out : Word) :
    Exec body body.start (state (edgeBits (a,b)++tail) out 0 k 0 n v z) (edgeTime a b k v)
      (true,state tail ((output .legs a k (v+b)).reverse++out) 0 (k+2) 0 n v z) := by
  have h := exec_seq _ _ (read_run a b k n v z tail out) (exec_seq _ _ (shift_run ..)
    (exec_seq _ _ (emit_run ..) (advance_run ..)))
  rw [show 2*a+4+(2*b+4)+(5*v+4+(5*a+20*k+5*(v+b)+43+(a+2+(v+b+2+5))))=edgeTime a b k v by unfold edgeTime; omega] at h
  exact h

def payload (v k : ℕ) : List (ℕ × ℕ) → Word
  | [] => []
  | (a,b)::es => output .legs a k (v+b)++payload v (k+2) es

def time (v k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 2
  | (a,b)::es => edgeTime a b k v+time v (k+2) es+1

theorem sweep_run (v k saved : ℕ) (es : List (ℕ × ℕ)) (tail out : Word) :
    Exec sweep sweep.start (state (es.flatMap edgeBits++tail) out 0 k 0 es.length v saved) (time v k es)
      (true,state tail ((payload v k es).reverse++out) 0 (k+2*es.length) 0 0 v saved) := by
  induction es generalizing k out with
  | nil =>
    simp [time,payload]
    exact exec_whileCounter_done 6 body _ rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    let rest := es.flatMap edgeBits++tail
    let x := state (edgeBits (a,b)++rest) out 0 k 0 (es.length+1) v saved
    have pop : set x 6 (unary es.length)=state (edgeBits (a,b)++rest) out 0 k 0 es.length v saved := by
      funext j; fin_cases j <;> rfl
    have one := body_run a b k es.length v saved rest out
    rw [←pop] at one
    have run := exec_whileCounter_next 6 body (show x 6=true::unary es.length from List.replicate_succ ..) one
      (ih (k+2) ((output .legs a k (v+b)).reverse++out))
    simp only [time,payload,List.length_cons,List.flatMap_cons,List.append_assoc,List.reverse_append,
      show k+2*(es.length+1)=k+2+2*es.length by omega]
    exact run

theorem time_bound (v k : ℕ) (es : List (ℕ × ℕ)) (h : ∀ e∈es, e.1<v ∧ e.2<v) :
    time v k es ≤ es.length*(27*v+20*(k+2*es.length)+65)+2 := by
  induction es generalizing k with
  | nil => simp [time]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    have ha := h (a,b) (List.mem_cons_self ..)
    obtain ⟨ha,hb⟩ := ha
    have t := ih (k+2) (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [time,edgeTime,List.length_cons]
    change a<v at ha
    change b<v at hb
    nlinarith only [t,ha,hb,Nat.zero_le es.length]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathInputSweep
