/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerCells
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerCells
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write each numbered vertex and its block marker on nine stacks. The variable sweep emits two consecutive choices per name with an exact step count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathPayloadWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerCells
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATLiteralGraphFields (Piece program program_run word time nums labelsEncoding)
open KleinOctantSATAxisCycleWriter (bank unary)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false

private def fields : List Piece := [.number 0,.number 1]
def emit := program fields
def emitEncoding := labelsEncoding fields
def cell := seq emit (push (k:=8) 3 true)
def cellEncoding := emitEncoding.sum Encoding.bool
private def pair := seq cell (seq cell (push (k:=8) 4 true))
def choices := whileCounter 6 pair
def encoding := Encoding.bool.sum (cellEncoding.sum (cellEncoding.sum Encoding.bool))

theorem emit_run (w out : Word) (x p j n c z : ℕ) :
    Exec emit emit.start (state w out x p j n c z) (5*x+5*p+13)
      (true,state w ((edgeBits (x,p)).reverse++out) x p j n c z) := by
  let r := state w out x p j n c z
  have frame (o : Word) : bank (nums x p j) n o r=state w o x p j n c z := by funext q; fin_cases q <;> rfl
  have a := program_run fields (nums x p j) n out r
  have layout : fields.flatMap (word (nums x p j))=edgeBits (x,p) := by simp [fields,word,nums,edgeBits]
  have cost : (fields.map (time (nums x p j))).sum+1=5*x+5*p+13 := by simp [fields,nums,time]; omega
  rwa [frame,frame,layout,cost] at a

theorem cell_run (w out : Word) (x p j n c z : ℕ) :
    Exec cell cell.start (state w out x p j n c z) (5*x+5*p+15)
      (true,state w ((edgeBits (x,p)).reverse++out) (x+1) p j n c z) := by
  have a := emit_run w out x p j n c z
  let o := (edgeBits (x,p)).reverse++out
  let s := state w o x p j n c z
  have inc := exec_push (k:=8) 3 true s
  have end' : set s 3 (true::s 3)=state w o (x+1) p j n c z := by funext q; fin_cases q <;> rfl
  rw [end'] at inc
  rw [show 5*x+5*p+15=5*x+5*p+13+2 by omega]
  exact exec_seq _ _ a inc

def pairRows (x p : ℕ) := [(x,p),(x+1,p)]
def choiceRows (x p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => pairRows x p++choiceRows (x+2) (p+1) n

private theorem pair_run (w out : Word) (x p j n c z : ℕ) :
    Exec pair pair.start (state w out x p j n c z) (10*x+10*p+37)
      (true,state w (((pairRows x p).flatMap edgeBits).reverse++out) (x+2) (p+1) j n c z) := by
  let o := (edgeBits (x,p)).reverse++out
  let b := (edgeBits (x+1,p)).reverse++o
  let r := state w b (x+2) p j n c z
  have inc := exec_push (k:=8) 4 true r
  have end' : set r 4 (true::r 4)=state w b (x+2) (p+1) j n c z := by funext q; fin_cases q <;> rfl
  rw [end'] at inc
  rw [show 10*x+10*p+37=5*x+5*p+15+(5*(x+1)+5*p+15+2) by omega]
  simp only [pairRows,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc]
  exact exec_seq _ _ (cell_run w out x p j n c z) (exec_seq _ _ (cell_run ..) inc)

def choiceTime (x p n : ℕ) := n*(10*x+10*p+23)+15*n^2+2

theorem choices_run (w out : Word) (x p j n c z : ℕ) :
    Exec choices choices.start (state w out x p j n c z) (choiceTime x p n)
      (true,state w (((choiceRows x p n).flatMap edgeBits).reverse++out) (x+2*n) (p+n) j 0 c z) := by
  induction n generalizing x p out with
  | zero =>
    simp [choiceTime,choiceRows]
    exact exec_whileCounter_done 6 pair _ rfl
  | succ n ih =>
    let r := state w out x p j (n+1) c z
    have pop : set r 6 (unary n)=state w out x p j n c z := by funext q; fin_cases q <;> rfl
    have a := pair_run w out x p j n c z
    rw [←pop] at a
    have run := exec_whileCounter_next 6 pair (show r 6=true::unary n from List.replicate_succ ..) a
      (ih (((pairRows x p).flatMap edgeBits).reverse++out) (x+2) (p+1))
    rw [show choiceTime x p (n+1)=10*x+10*p+37+choiceTime (x+2) (p+1) n+1 by unfold choiceTime; ring]
    simp only [choiceRows,List.flatMap_append,List.reverse_append,List.append_assoc,
      show x+2*(n+1)=x+2+2*n by omega,show p+(n+1)=p+1+n by omega]
    exact run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerCells
