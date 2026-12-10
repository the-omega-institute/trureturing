/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictFan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictFan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write one ordered fan from a literal position to all its later positions in the same clause. Charge nine-stack steps to the actual unary endpoints. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerClause

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictFan
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueMarkerCells (emit emitEncoding emit_run)
open KleinOctantSATFormulaGraphWords (edgeBits)
open KleinOctantSATPathPayloadWriter (copy_run)
open StackMachine (set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def step := seq emit (push (k:=8) 4 true)
private def sweep := whileCounter 6 step
private def setup := seq (StackWords.copy (k:=8) 3 4 2) (seq (push 4 true) (StackWords.copy 8 6 2))
private def finish := seq (StackWords.clear (k:=8) 4) (push 3 true)
def writer := seq setup (seq sweep finish)
def encoding := (StackWords.copyMapEncoding.sum (Encoding.bool.sum StackWords.copyMapEncoding)).sum
  ((Encoding.bool.sum (emitEncoding.sum Encoding.bool)).sum (Encoding.bool.sum Encoding.bool))

def edges (x y : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => (x,y)::edges x (y+1) n

private theorem step_run (w out : Word) (x y n c z : ℕ) :
    Exec step step.start (state w out x y 0 n c z) (5*x+5*y+15)
      (true,state w ((edgeBits (x,y)).reverse++out) x (y+1) 0 n c z) := by
  let o := (edgeBits (x,y)).reverse++out
  let r := state w o x y 0 n c z
  have inc := exec_push (k:=8) 4 true r
  have end' : set r 4 (true::r 4)=state w o x (y+1) 0 n c z := by funext j; fin_cases j <;> rfl
  rw [end'] at inc
  rw [show 5*x+5*y+15=5*x+5*y+13+2 by omega]
  exact exec_seq _ _ (emit_run ..) inc

def sweepTime (x y n : ℕ) := 5*((edges x y n).flatMap edgeBits).length+6*n+2

private theorem sweep_run (w out : Word) (x y n c z : ℕ) :
    Exec sweep sweep.start (state w out x y 0 n c z) (sweepTime x y n)
      (true,state w (((edges x y n).flatMap edgeBits).reverse++out) x (y+n) 0 0 c z) := by
  induction n generalizing y out with
  | zero =>
    simp [sweepTime,edges]
    exact exec_whileCounter_done 6 step _ rfl
  | succ n ih =>
    let r := state w out x y 0 (n+1) c z
    have pop : set r 6 (unary n)=state w out x y 0 n c z := by funext j; fin_cases j <;> rfl
    have a := step_run w out x y n c z
    rw [←pop] at a
    have run := exec_whileCounter_next 6 step (show r 6=true::unary n from List.replicate_succ ..) a
      (ih ((edgeBits (x,y)).reverse++out) (y+1))
    have cost : sweepTime x y (n+1)=5*x+5*y+15+sweepTime x (y+1) n+1 := by
      simp [sweepTime,edges,edgeBits]; omega
    simp only [cost,edges,List.flatMap_cons,List.reverse_append,List.append_assoc,
      show y+(n+1)=y+1+n by omega]
    exact run

def ticks (x n : ℕ) := 5*((edges x (x+1) n).flatMap edgeBits).length+6*x+12*n+21

theorem fan_run (w out : Word) (x n c : ℕ) :
    Exec writer writer.start (state w out x 0 0 0 c n) (ticks x n)
      (true,state w (((edges x (x+1) n).flatMap edgeBits).reverse++out) (x+1) 0 0 0 c n) := by
  let r := state w out x 0 0 0 c n
  let s := state w out x x 0 0 c n
  let t := state w out x (x+1) 0 0 c n
  let u := state w out x (x+1) 0 n c n
  let o := ((edges x (x+1) n).flatMap edgeBits).reverse++out
  let a := state w o x (x+1+n) 0 0 c n
  let b := state w o x 0 0 0 c n
  have cp := copy_run 3 4 (a:=x) (b:=0) (r:=r) (s:=s) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext j; fin_cases j <;> rfl)
  have inc := exec_push (k:=8) 4 true s
  have st : set s 4 (true::s 4)=t := by funext j; fin_cases j <;> rfl
  rw [st] at inc
  have loop := copy_run 8 6 (a:=n) (b:=0) (r:=t) (s:=u) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext j; fin_cases j <;> rfl)
  have clear := StackWords.exec_clear (k:=8) 4 a
  have ab : set a 4 []=b := by funext j; fin_cases j <;> rfl
  rw [ab,show (a 4).length=x+1+n from List.length_replicate] at clear
  have adv := exec_push (k:=8) 3 true b
  have end' : set b 3 (true::b 3)=state w o (x+1) 0 0 0 c n := by funext j; fin_cases j <;> rfl
  rw [end'] at adv
  have run := exec_seq _ _ (exec_seq _ _ cp (exec_seq _ _ inc loop))
    (exec_seq _ _ (sweep_run w out x (x+1) n c n) (exec_seq _ _ clear adv))
  rw [show ticks x n=(0+5*x+6+(2+(0+5*n+6)))+(sweepTime x (x+1) n+(x+1+n+2+2)) by
    unfold ticks sweepTime; omega]
  exact run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictFan
