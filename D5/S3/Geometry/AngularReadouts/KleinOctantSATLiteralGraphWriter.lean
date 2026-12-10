/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATLiteralGraphWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATLiteralGraphWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decode one signed SAT literal, emit its five graph rows and advance the graph counters with an exact finite-stack instruction count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphFields

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphWriter
open Complexity StackProgram KleinOctantSATFormulaGraphWords KleinOctantSATFormulaColorGraph
open KleinOctantSATClauseColorChain (gate)
open KleinOctantSATAxisCycleWriter (unary bank)
open StackMachine (Registers set)
set_option autoImplicit false

/-- The literal and clause loop counts are separate from the number of graph rows written. -/
def state (input output : Word) (p i k literals clauses rows : ℕ) : Registers 8 :=
  ![input,output,[],unary p,unary i,unary k,unary literals,unary clauses,unary rows]

private def sign : Program 8 (Fin 3) where
  start := 0
  code q := if q=0 then .pop 0 1 1 2 else .halt (decide (q=2))

private def emit (b : Bool) := seq (StackParse.readUnary (k:=8) 0 4) (KleinOctantSATLiteralGraphFields.writer b)
private def emitEncoding (b : Bool) := StackParse.readUnaryEncoding.sum (KleinOctantSATLiteralGraphFields.encoding b)
private def parseEmit := StackControl.choose sign (StackControl.widenLeft (emit true)) (StackControl.widenRight (emit false))
private def advance := seq (StackWords.copy (k:=8) 5 3 2)
  (seq (StackControl.write 5 (unary 3)) (StackControl.write 8 (unary 5)))

def writer := seq parseEmit advance
def encoding := (StackControl.chooseEncoding (Encoding.fin 2) ((emitEncoding true).sum (emitEncoding false))).sum
  (StackWords.copyMapEncoding.sum ((StackControl.writeEncoding (unary 3)).sum (StackControl.writeEncoding (unary 5))))

private theorem sign_run (b : Bool) (w out : Word) (p i k n m z : ℕ) :
    Exec sign sign.start (state (b::w) out p i k n m z) 2 (b,state w out p i k n m z) := by
  have h : set (state (b::w) out p i k n m z) 0 w=state w out p i k n m z := by
    funext j; fin_cases j <;> rfl
  cases b
  · exact .next (congrArg (fun r => Sum.inr ((1 : Fin 3),r)) h) (.halt rfl)
  · exact .next (congrArg (fun r => Sum.inr ((2 : Fin 3),r)) h) (.halt rfl)

def bits (p k : ℕ) (l : SAT.Literal) := (gate p (site l) k).flatMap edgeBits

private theorem emit_run (b : Bool) (w out : Word) (p old i k n m z : ℕ) :
    Exec (emit b) (emit b).start (state (SAT.writeNat i++w) out p old k n m z)
      (old+2*i+4+(5*p+10*i+40*k+(if b then 96 else 98)))
      (true,state w ((bits p k ⟨i,b⟩).reverse++out) p i k n m z) := by
  let a := state (SAT.writeNat i++w) out p old k n m z
  let mid := state w out p i k n m z
  have read := StackParse.exec_readUnary_encoded (k:=8) 0 4 (by decide) i w a rfl
  have mid_eq : set (set a 0 w) 4 (List.replicate i true)=mid := by funext j; fin_cases j <;> rfl
  rw [show (a 4).length=old from List.length_replicate,mid_eq] at read
  have frame (o : Word) : bank (KleinOctantSATLiteralGraphFields.nums p i k) n o mid=state w o p i k n m z := by
    funext j; fin_cases j <;> rfl
  have e := KleinOctantSATLiteralGraphFields.fields_run p i k n b out mid
  rw [frame,frame] at e
  exact exec_seq _ _ read e

private theorem advance_run (w out : Word) (p i k n m z : ℕ) :
    Exec advance advance.start (state w out p i k n m z) (p+5*k+6+(7+11))
      (true,state w out k i (k+3) n m (z+5)) := by
  let a := state w out p i k n m z
  let b := state w out k i k n m z
  let c := state w out k i (k+3) n m z
  have cp := StackWords.exec_copy (k:=8) 5 3 2 (by decide) (by decide) (by decide) a rfl
  have cp_eq : set a 3 (a 5)=b := by funext j; fin_cases j <;> rfl
  rw [cp_eq,show (a 3).length=p from List.length_replicate,show (a 5).length=k from List.length_replicate] at cp
  have fresh := StackControl.exec_write (k:=8) 5 (unary 3) b
  have rows := StackControl.exec_write (k:=8) 8 (unary 5) c
  have fresh_eq : set b 5 (unary 3++b 5)=c := by
    funext j; fin_cases j <;> rfl
  have rows_eq : set c 8 (unary 5++c 8)=state w out k i (k+3) n m (z+5) := by
    funext j; fin_cases j <;> rfl
  rw [fresh_eq] at fresh
  rw [rows_eq] at rows
  exact exec_seq _ _ cp (exec_seq _ _ fresh rows)

def steps (p old k : ℕ) (l : SAT.Literal) :=
  old+12*l.var+6*p+45*k+(if l.positive then 126 else 128)

/-- The unconsumed suffix, both loop counters and the previously written output are arbitrary. -/
theorem literal_run (w out : Word) (p old k n m z : ℕ) (l : SAT.Literal) :
    Exec writer writer.start (state (SAT.encodeLiteral l++w) out p old k n m z) (steps p old k l)
      (true,state w ((bits p k l).reverse++out) k l.var (k+3) n m (z+5)) := by
  rcases l with ⟨i,b⟩
  have sg := sign_run b (SAT.writeNat i++w) out p old k n m z
  have em := emit_run b w out p old i k n m z
  have adv := advance_run w ((bits p k ⟨i,b⟩).reverse++out) p i k n m z
  cases b
  · have e := StackControl.exec_choose sign (StackControl.widenLeft (emit true)) (StackControl.widenRight (emit false)) sg
        (StackControl.exec_widenRight (A:=_) (emit false) em)
    have all := exec_seq _ _ e adv
    rw [show 2+(old+2*i+4+(5*p+10*i+40*k+(if false then 96 else 98)))+(p+5*k+6+(7+11))=steps p old k ⟨i,false⟩ by simp [steps]; omega] at all
    exact all
  · have e := StackControl.exec_choose sign (StackControl.widenLeft (emit true)) (StackControl.widenRight (emit false)) sg
        (StackControl.exec_widenLeft (B:=_) (emit true) em)
    have all := exec_seq _ _ e adv
    rw [show 2+(old+2*i+4+(5*p+10*i+40*k+(if true then 96 else 98)))+(p+5*k+6+(7+11))=steps p old k ⟨i,true⟩ by simp [steps]; omega] at all
    exact all

end D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphWriter
