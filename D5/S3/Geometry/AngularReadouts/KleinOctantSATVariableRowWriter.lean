/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATVariableRowWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATVariableRowWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write one complete canonical variable-led source row including its optional complement and every mixed edge. The writer starts at the original syntax word and keeps the assignment index and name intact. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVariableRows
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedSourceWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableRowWriter
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATFirstTrueMixedFlags (flags targets)
open KleinOctantSATFirstTrueConflictSuffix (cut)
open KleinOctantSATFirstTrueVariableRows (row)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATFormulaGraphWords (edgeBits)
open KleinOctantSATLiteralGraphFields (Piece program program_run word time nums labelsEncoding)
open KleinOctantSATAxisCycleWriter (bank unary)
set_option autoImplicit false

private def parts : Bool → List Piece
  | true => []
  | false => [.number 0,.ticks 1,.number 0]
private def lead (b : Bool) := program (parts b)
def leadTime (x : ℕ) (b : Bool) := if b then 1 else 10*x+16
def leadBits (x : ℕ) (b : Bool) := if b then [] else edgeBits (x,x+1)

private theorem lead_run (w out : Word) (x j v : ℕ) (b : Bool) :
    Exec (lead b) (lead b).start (state w out x j v 0 0 0) (leadTime x b)
      (true,state w ((leadBits x b).reverse++out) x j v 0 0 0) := by
  let r := state w out x j v 0 0 0
  have lift (o : Word) : bank (nums x j v) 0 o r=state w o x j v 0 0 0 := by funext i; fin_cases i <;> rfl
  have ex := program_run (parts b) (nums x j v) 0 out r
  have layout : (parts b).flatMap (word (nums x j v))=leadBits x b := by
    cases b <;> simp [parts,leadBits,word,edgeBits,nums,unary,SAT.writeNat]
  have cost : ((parts b).map (time (nums x j v))).sum+1=leadTime x b := by
    cases b <;> simp [parts,time,nums,leadTime]; omega
  rwa [lift,lift,layout,cost] at ex

def writer (b : Bool) := seq (lead b) (KleinOctantSATMixedSourceWriter.writer b)
def encoding (b : Bool) := (labelsEncoding (parts b)).sum KleinOctantSATMixedSourceWriter.encoding
def ticks (f : CNF) (x v : ℕ) (b : Bool) := leadTime x b+KleinOctantSATMixedSourceWriter.ticks x (cut f) v b f

theorem row_bits (f : CNF) (x v : ℕ) (b : Bool) :
    ((row f x v b).flatMap edgeBits)=leadBits x b++KleinOctantSATMixedClauseWriter.words x (cut f) (flags v b f) := by
  cases b <;> simp [row,leadBits,KleinOctantSATMixedClauseWriter.words]

theorem run (f : CNF) (x v : ℕ) (b : Bool) (tail out : Word) :
    Exec (writer b) (writer b).start (state (encode f++tail) out x (cut f) v 0 0 0) (ticks f x v b)
      (true,state tail (((row f x v b).flatMap edgeBits).reverse++out) x (cut f+f.flatten.length) v 0 0 0) := by
  rw [row_bits,List.reverse_append,List.append_assoc]
  exact exec_seq _ _ (lead_run ..) (KleinOctantSATMixedSourceWriter.run ..)

theorem compiled (f : CNF) (x v : ℕ) (b : Bool) (tail out : Word) :
    StackMachine.run (compile (writer b) (encoding b)) (ticks f x v b)
      ⟨(encoding b).encode (writer b).start,state (encode f++tail) out x (cut f) v 0 0 0⟩=
    some (true,state tail (((row f x v b).flatMap edgeBits).reverse++out) x (cut f+f.flatten.length) v 0 0 0) :=
  compile_exec _ (run ..)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableRowWriter
