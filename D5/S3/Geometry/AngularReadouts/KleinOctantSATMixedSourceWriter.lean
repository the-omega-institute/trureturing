/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMixedSourceWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMixedSourceWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Stream the mixed conflict edges of one variable choice across an entire encoded CNF, preserving a delimiter tail and previous output. Count every parsing and data instruction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedClauseWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedSourceWriter
open Complexity StackProgram
open SAT (CNF Clause encode encodeClause writeNat writeValues)
open KleinOctantSATFirstTrueMixedFlags (flags)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATMixedClauseWriter (words words_append)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (set)
set_option autoImplicit false

private def body (b : Bool) := whileCounter 7 (KleinOctantSATMixedClauseWriter.writer b)
def writer (b : Bool) := seq (StackParse.readUnary (k:=8) 0 7) (body b)
def encoding := StackParse.readUnaryEncoding.sum (Encoding.bool.sum KleinOctantSATMixedClauseWriter.encoding)
def bodyTime (x j v : ℕ) (b : Bool) : CNF → ℕ
  | [] => 2
  | c::f => KleinOctantSATMixedClauseWriter.ticks x j v b c+bodyTime x (j+c.length) v b f+1
def ticks (x j v : ℕ) (b : Bool) (f : CNF) := 2*f.length+4+bodyTime x j v b f

private theorem body_run (f : CNF) (w out : Word) (x j v : ℕ) (b : Bool) :
    Exec (body b) (body b).start (state (writeValues encodeClause f++w) out x j v 0 f.length 0)
      (bodyTime x j v b f) (true,state w ((words x j (flags v b f)).reverse++out) x (j+f.flatten.length) v 0 0 0) := by
  induction f generalizing j out with
  | nil =>
    simp [flags,words,KleinOctantSATFirstTrueMixedFlags.targets,bodyTime,writeValues]
    exact exec_whileCounter_done 7 _ _ rfl
  | cons c f ih =>
    let tail := writeValues encodeClause f++w
    let r := state (encodeClause c++tail) out x j v 0 (f.length+1) 0
    have pop : set r 7 (unary f.length)=state (encodeClause c++tail) out x j v 0 f.length 0 := by
      funext i; fin_cases i <;> rfl
    have ex := KleinOctantSATMixedClauseWriter.run c tail out x j v f.length b
    rw [←pop] at ex
    have run := exec_whileCounter_next 7 _ (show r 7=true::unary f.length from List.replicate_succ ..) ex (ih _ (j+c.length))
    simp only [flags,List.flatMap_cons,words_append,KleinOctantSATFirstTrueMixedFlags.clause_length,
      List.reverse_append,List.append_assoc,bodyTime,writeValues,List.length_cons,List.flatten_cons,List.length_append,
      Nat.add_assoc] at run ⊢
    exact run

theorem run (f : CNF) (tail out : Word) (x j v : ℕ) (b : Bool) :
    Exec (writer b) (writer b).start (state (encode f++tail) out x j v 0 0 0) (ticks x j v b f)
      (true,state tail ((words x j (flags v b f)).reverse++out) x (j+f.flatten.length) v 0 0 0) := by
  let rest := writeValues encodeClause f++tail
  let r := state (writeNat f.length++rest) out x j v 0 0 0
  have h := StackParse.exec_readUnary_encoded (k:=8) 0 7 (by decide) f.length rest r rfl
  have rs : set (set r 0 rest) 7 (List.replicate f.length true)=state rest out x j v 0 f.length 0 := by
    funext i; fin_cases i <;> rfl
  rw [rs,show (r 7).length=0 by rfl,Nat.zero_add] at h
  simp only [encode,SAT.writeList,List.append_assoc]
  exact exec_seq _ _ h (body_run f tail out x j v b)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedSourceWriter
