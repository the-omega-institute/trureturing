/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathBanSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathBanSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Emit the forbidden-axis rows for original and synchronization paths on nine stacks. Both counter loops have exact instruction counts. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathPassLayout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBanSweep
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATLiteralGraphFields (Piece word time program program_run nums labelsEncoding add_word)
open KleinOctantSATAxisCycleWriter (bank unary)
open KleinOctantSATPathStreamWriter (bans)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false

inductive Batch where | source | sync

def offsets : Batch → List (ℕ × ℕ)
  | .source => [(0,0),(1,1)]
  | .sync => [(0,2),(1,1),(2,0),(3,2)]

def stride (b : Batch) := (offsets b).length
def edges (b : Batch) (x p : ℕ) := (offsets b).map (fun e => (x+e.1,p+e.2))
private def pieces (b : Batch) : List Piece := (offsets b).flatMap (fun e =>
  [.ticks e.1,.number 0,.ticks e.2,.number 1])
def body (b : Batch) := seq (program (pieces b)) (StackControl.write (k:=8) 3 (unary (stride b)))
def sweep (b : Batch) := whileCounter 6 (body b)
def encoding (b : Batch) := Encoding.bool.sum ((labelsEncoding (pieces b)).sum (StackControl.writeEncoding (unary (stride b))))

def bodyTime (b : Batch) (x p : ℕ) := match b with
  | .source => 10*x+10*p+38
  | .sync => 20*x+20*p+88

theorem body_run (b : Batch) (w out : Word) (x p j n v z : ℕ) :
    Exec (body b) (body b).start (state w out x p j n v z) (bodyTime b x p)
      (true,state w (((edges b x p).flatMap edgeBits).reverse++out) (x+stride b) p j n v z) := by
  let r := state w out x p j n v z
  have frame (buf : Word) : bank (nums x p j) n buf r=state w buf x p j n v z := by
    funext q; fin_cases q <;> rfl
  have join (a k : ℕ) (t : Word) : unary a++(SAT.writeNat k++t)=SAT.writeNat (a+k)++t := by
    rw [←List.append_assoc,add_word]
  have layout : (pieces b).flatMap (word (nums x p j))=(edges b x p).flatMap edgeBits := by
    cases b <;> simp [pieces,edges,offsets,word,nums,edgeBits,List.append_assoc,join,add_word,Nat.add_comm]
  have h := program_run (pieces b) (nums x p j) n out r
  rw [layout,frame,frame] at h
  let buf := ((edges b x p).flatMap edgeBits).reverse++out
  let s := state w buf x p j n v z
  have inc := StackControl.exec_write (k:=8) 3 (unary (stride b)) s
  have end' : set s 3 (unary (stride b)++s 3)=state w buf (x+stride b) p j n v z := by
    change set s 3 (unary (stride b)++unary x)=_
    rw [Nat.add_comm x]
    funext q; fin_cases q <;> first | rfl | exact (List.replicate_add ..).symm
  rw [end',show (unary (stride b)).length=stride b from List.length_replicate] at inc
  have run := exec_seq _ _ h inc
  have cost : ((pieces b).map (time (nums x p j))).sum+1+(2*stride b+1)=bodyTime b x p := by
    cases b <;> simp [pieces,offsets,stride,time,nums,bodyTime] <;> omega
  rwa [cost] at run

def batchRows (b : Batch) (x p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => edges b x p++batchRows b (x+stride b) p n

def elapsed (b : Batch) (x p : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 => bodyTime b x p+elapsed b (x+stride b) p n+1

theorem sweep_run (b : Batch) (w out : Word) (x p j n v z : ℕ) :
    Exec (sweep b) (sweep b).start (state w out x p j n v z) (elapsed b x p n)
      (true,state w (((batchRows b x p n).flatMap edgeBits).reverse++out) (x+stride b*n) p j 0 v z) := by
  induction n generalizing x out with
  | zero =>
    simp only [batchRows,elapsed,List.flatMap_nil,List.reverse_nil,List.nil_append,Nat.mul_zero,Nat.add_zero]
    exact exec_whileCounter_done 6 (body b) _ rfl
  | succ n ih =>
    let r := state w out x p j (n+1) v z
    have pop : set r 6 (unary n)=state w out x p j n v z := by funext q; fin_cases q <;> rfl
    have one := body_run b w out x p j n v z
    rw [←pop] at one
    have run := exec_whileCounter_next 6 (body b) (show r 6=true::unary n from List.replicate_succ ..) one
      (ih (((edges b x p).flatMap edgeBits).reverse++out) (x+stride b))
    simp only [elapsed,batchRows,List.flatMap_append,List.reverse_append,List.append_assoc,
      show x+stride b*(n+1)=x+stride b+stride b*n by ring]
    exact run

theorem exact_time (b : Batch) (x p n : ℕ) :
    elapsed b x p n=match b with
      | .source => n*(10*x+10*p+29)+10*n^2+2
      | .sync => n*(20*x+20*p+49)+40*n^2+2 := by
  cases b <;> induction n generalizing x with
  | zero => simp [elapsed]
  | succ n ih => rw [elapsed,ih]; simp [bodyTime,stride,offsets]; ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBanSweep
