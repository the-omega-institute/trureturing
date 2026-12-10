/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consume the encoded formula and append precisely the ordered cliques of literal positions within its clauses. The program preserves an arbitrary trailing input and prior output buffer. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictFan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictSweep
open Complexity StackProgram
open SAT (CNF Clause encode encodeClause encodeLiteral writeValues writeNat)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def step := seq KleinOctantSATFirstTrueMarkerClause.skip KleinOctantSATClauseConflictFan.writer
private def sweep := whileCounter (k:=8) 8 step
private def clause := seq (StackParse.readUnary (k:=8) 0 8) sweep
private def body := whileCounter (k:=8) 7 clause
def writer := seq (StackParse.readUnary (k:=8) 0 7) body
def encoding := StackParse.readUnaryEncoding.sum (Encoding.bool.sum (StackParse.readUnaryEncoding.sum
  (Encoding.bool.sum (KleinOctantSATFirstTrueMarkerClause.skipEncoding.sum KleinOctantSATClauseConflictFan.encoding))))

def clique (x : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => KleinOctantSATClauseConflictFan.edges x (x+1) n++clique (x+1) n
def rows (x : ℕ) : CNF → List (ℕ × ℕ)
  | [] => []
  | c::f => clique x c.length++rows (x+c.length) f

def localTime (x : ℕ) : Clause → ℕ
  | [] => 2
  | l::c => 3*l.var+8+KleinOctantSATClauseConflictFan.ticks x c.length+localTime (x+1) c+1
def bodyTime (x : ℕ) : CNF → ℕ
  | [] => 2
  | c::f => 2*c.length+4+localTime x c+bodyTime (x+c.length) f+1
def ticks (x : ℕ) (f : CNF) := 2*f.length+4+bodyTime x f

private theorem sweep_run (c : Clause) (w out : Word) (x q : ℕ) :
    Exec sweep sweep.start (state (writeValues encodeLiteral c++w) out x 0 0 0 q c.length) (localTime x c)
      (true,state w (((clique x c.length).flatMap edgeBits).reverse++out) (x+c.length) 0 0 0 q 0) := by
  induction c generalizing x out with
  | nil =>
    simp [localTime,clique,writeValues]
    exact exec_whileCounter_done 8 step _ rfl
  | cons l c ih =>
    let rest := writeValues encodeLiteral c++w
    let r := state (encodeLiteral l++rest) out x 0 0 0 q (c.length+1)
    let buf := ((KleinOctantSATClauseConflictFan.edges x (x+1) c.length).flatMap edgeBits).reverse++out
    have pop : set r 8 (unary c.length)=state (encodeLiteral l++rest) out x 0 0 0 q c.length := by
      funext j; fin_cases j <;> rfl
    have a := exec_seq _ _ (KleinOctantSATFirstTrueMarkerClause.skip_run l rest out x 0 0 q c.length)
      (KleinOctantSATClauseConflictFan.fan_run rest out x c.length q)
    rw [←pop] at a
    have run := exec_whileCounter_next 8 step (show r 8=true::unary c.length from List.replicate_succ ..) a
      (ih buf (x+1))
    simp only [writeValues,List.length_cons,localTime,clique,List.flatMap_append,List.reverse_append,
      List.append_assoc,show x+(c.length+1)=x+1+c.length by omega]
    exact run

private theorem clause_run (c : Clause) (w out : Word) (x q : ℕ) :
    Exec clause clause.start (state (encodeClause c++w) out x 0 0 0 q 0) (2*c.length+4+localTime x c)
      (true,state w (((clique x c.length).flatMap edgeBits).reverse++out) (x+c.length) 0 0 0 q 0) := by
  let rest := writeValues encodeLiteral c++w
  let r := state (writeNat c.length++rest) out x 0 0 0 q 0
  have h := StackParse.exec_readUnary_encoded (k:=8) 0 8 (by decide) c.length rest r rfl
  have rs : set (set r 0 rest) 8 (List.replicate c.length true)=state rest out x 0 0 0 q c.length := by
    funext j; fin_cases j <;> rfl
  rw [rs,show (r 8).length=0 by rfl,Nat.zero_add] at h
  simp only [encodeClause,SAT.writeList,List.append_assoc]
  exact exec_seq _ _ h (sweep_run ..)

private theorem body_run (f : CNF) (tail out : Word) (x : ℕ) :
    Exec body body.start (state (writeValues encodeClause f++tail) out x 0 0 0 f.length 0) (bodyTime x f)
      (true,state tail (((rows x f).flatMap edgeBits).reverse++out) (x+f.flatten.length) 0 0 0 0 0) := by
  induction f generalizing x out with
  | nil =>
    simp [bodyTime,rows,writeValues]
    exact exec_whileCounter_done 7 clause _ rfl
  | cons c f ih =>
    let rest := writeValues encodeClause f++tail
    let r := state (encodeClause c++rest) out x 0 0 0 (f.length+1) 0
    let buf := ((clique x c.length).flatMap edgeBits).reverse++out
    have pop : set r 7 (unary f.length)=state (encodeClause c++rest) out x 0 0 0 f.length 0 := by
      funext j; fin_cases j <;> rfl
    have a := clause_run c rest out x f.length
    rw [←pop] at a
    have run := exec_whileCounter_next 7 clause (show r 7=true::unary f.length from List.replicate_succ ..) a
      (ih buf (x+c.length))
    simp only [writeValues,List.length_cons,bodyTime,rows,List.flatMap_append,List.reverse_append,List.append_assoc,
      List.flatten_cons,List.length_append,show x+(c.length+f.flatten.length)=x+c.length+f.flatten.length by omega]
    exact run

theorem run (f : CNF) (x : ℕ) (tail out : Word) :
    Exec writer writer.start (state (encode f++tail) out x 0 0 0 0 0) (ticks x f)
      (true,state tail (((rows x f).flatMap edgeBits).reverse++out) (x+f.flatten.length) 0 0 0 0 0) := by
  let rest := writeValues encodeClause f++tail
  let r := state (writeNat f.length++rest) out x 0 0 0 0 0
  have h := StackParse.exec_readUnary_encoded (k:=8) 0 7 (by decide) f.length rest r rfl
  have rs : set (set r 0 rest) 7 (List.replicate f.length true)=state rest out x 0 0 0 f.length 0 := by
    funext j; fin_cases j <;> rfl
  rw [rs,show (r 7).length=0 by rfl,Nat.zero_add] at h
  simp only [encode,SAT.writeList,List.append_assoc]
  exact exec_seq _ _ h (body_run ..)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictSweep
