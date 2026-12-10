/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerClause
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerClause
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read a source clause and emit one marker row per occurrence. Charge separately the bytes of the encoded literal fields and of the written rows. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerCells

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerClause
open Complexity StackProgram
open SAT (Clause Literal encodeLiteral encodeClause writeNat writeValues)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueMarkerCells (cell cellEncoding cell_run)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def skip := seq (pop (k:=8) 0) (seq (StackParse.readUnary 0 5) (StackWords.clear 5))
def skipEncoding := Encoding.bool.sum (StackParse.readUnaryEncoding.sum Encoding.bool)
private def literal := seq skip cell
private def sweep := whileCounter 6 literal
def clause := seq (StackParse.readUnary (k:=8) 0 6) (seq sweep (push 4 true))
def encoding := StackParse.readUnaryEncoding.sum ((Encoding.bool.sum
  (skipEncoding.sum cellEncoding)).sum Encoding.bool)

theorem skip_run (l : Literal) (w out : Word) (x p n c z : ℕ) :
    Exec skip skip.start (state (encodeLiteral l++w) out x p 0 n c z) (3*l.var+8)
      (true,state w out x p 0 n c z) := by
  let r := state (encodeLiteral l++w) out x p 0 n c z
  let s := state (writeNat l.var++w) out x p 0 n c z
  let a := state w out x p l.var n c z
  have pop := exec_pop (k:=8) 0 r
  have read := StackParse.exec_readUnary_encoded (k:=8) 0 5 (by decide) l.var w s rfl
  have drop := StackWords.exec_clear (k:=8) 5 a
  have rs : set r 0 (r 0).tail=s := by funext q; fin_cases q <;> rfl
  have sa : set (set s 0 w) 5 (List.replicate l.var true)=a := by funext q; fin_cases q <;> rfl
  have end' : set a 5 []=state w out x p 0 n c z := by funext q; fin_cases q <;> rfl
  rw [rs] at pop
  rw [sa,show (s 5).length=0 by rfl,Nat.zero_add] at read
  rw [end',show (a 5).length=l.var from List.length_replicate] at drop
  rw [show 3*l.var+8=2+(2*l.var+4+(l.var+2)) by omega]
  exact exec_seq _ _ pop (exec_seq _ _ read drop)

def rows (x p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => (x,p)::rows (x+1) p n
def sweepTime (x p : ℕ) (c : Clause) := 3*(writeValues encodeLiteral c).length+
  5*((rows x p c.length).flatMap edgeBits).length+8*c.length+2

private theorem sweep_run (c : Clause) (w out : Word) (x p q z : ℕ) :
    Exec sweep sweep.start (state (writeValues encodeLiteral c++w) out x p 0 c.length q z) (sweepTime x p c)
      (true,state w (((rows x p c.length).flatMap edgeBits).reverse++out) (x+c.length) p 0 0 q z) := by
  induction c generalizing x out with
  | nil =>
    simp [writeValues,rows,sweepTime]
    exact exec_whileCounter_done 6 literal _ rfl
  | cons l c ih =>
    let rest := writeValues encodeLiteral c++w
    let r := state (encodeLiteral l++rest) out x p 0 (c.length+1) q z
    have pop : set r 6 (unary c.length)=state (encodeLiteral l++rest) out x p 0 c.length q z := by
      funext j; fin_cases j <;> rfl
    have step := exec_seq skip cell (skip_run l rest out x p c.length q z) (cell_run ..)
    rw [←pop] at step
    have run := exec_whileCounter_next 6 literal (show r 6=true::unary c.length from List.replicate_succ ..) step
      (ih ((edgeBits (x,p)).reverse++out) (x+1))
    have cost : sweepTime x p (l::c)=3*l.var+8+(5*x+5*p+15)+sweepTime (x+1) p c+1 := by
      simp [sweepTime,rows,writeValues,edgeBits,encodeLiteral]; omega
    simp only [cost,writeValues,List.length_cons,rows,List.flatMap_cons,List.reverse_append,List.append_assoc,
      show x+(c.length+1)=x+1+c.length by omega]
    exact run

def ticks (x p : ℕ) (c : Clause) := 2*c.length+4+(sweepTime x p c+2)

theorem clause_run (c : Clause) (w out : Word) (x p q z : ℕ) :
    Exec clause clause.start (state (encodeClause c++w) out x p 0 0 q z) (ticks x p c)
      (true,state w (((rows x p c.length).flatMap edgeBits).reverse++out) (x+c.length) (p+1) 0 0 q z) := by
  let rest := writeValues encodeLiteral c++w
  let r := state (writeNat c.length++rest) out x p 0 0 q z
  let s := state rest out x p 0 c.length q z
  let o := ((rows x p c.length).flatMap edgeBits).reverse++out
  let t := state w o (x+c.length) p 0 0 q z
  have a := StackParse.exec_readUnary_encoded (k:=8) 0 6 (by decide) c.length rest r rfl
  have rs : set (set r 0 rest) 6 (List.replicate c.length true)=s := by funext j; fin_cases j <;> rfl
  rw [rs,show (r 6).length=0 by rfl,Nat.zero_add] at a
  have h := exec_push (k:=8) 4 true t
  have end' : set t 4 (true::t 4)=state w o (x+c.length) (p+1) 0 0 q z := by funext j; fin_cases j <;> rfl
  rw [end'] at h
  simp only [encodeClause,SAT.writeList,List.append_assoc]
  exact exec_seq _ _ a (exec_seq _ _ (sweep_run ..) h)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerClause
