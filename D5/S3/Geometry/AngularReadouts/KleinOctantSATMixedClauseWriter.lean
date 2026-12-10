/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMixedClauseWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMixedClauseWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consume one length-delimited clause, stream its mixed edges in order, and clear the prefix flag before the next clause, with exact running time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMixedFlags
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedLiteralWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedClauseWriter
open Complexity StackProgram
open SAT (Literal Clause encodeClause encodeLiteral writeNat writeValues)
open KleinOctantSATFirstTrueMixedFlags (targets)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATFormulaGraphWords (edgeBits)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (set)
set_option autoImplicit false

def words (x j : ℕ) (bs : List Bool) : Word := ((targets j bs).map (Prod.mk x)).flatMap edgeBits

theorem words_append (x j : ℕ) (as bs : List Bool) :
    words x j (as++bs)=words x j as++words x (j+as.length) bs := by
  induction as generalizing j with
  | nil => simp [words,targets]
  | cons b as ih =>
    have pair : j+(as.length+1)=j+1+as.length := by omega
    cases b <;> simp [words,targets] at ih ⊢ <;> simp [ih,pair]

private def loop (b : Bool) := whileCounter 6 (KleinOctantSATMixedLiteralWriter.writer b)
def writer (b : Bool) := seq (StackParse.readUnary (k:=8) 0 6) (seq (loop b) (StackWords.clear 8))
def encoding := StackParse.readUnaryEncoding.sum ((Encoding.bool.sum KleinOctantSATMixedLiteralWriter.encoding).sum Encoding.bool)
def within (x j v : ℕ) (b seen : Bool) : Clause → ℕ
  | [] => 2
  | l::c => KleinOctantSATMixedLiteralWriter.ticks x j v b seen l+within x (j+1) v b (seen || decide (l=⟨v,b⟩)) c+1
def finalFlag (v : ℕ) (b seen : Bool) : Clause → Bool
  | [] => seen
  | l::c => finalFlag v b (seen || decide (l=⟨v,b⟩)) c
def ticks (x j v : ℕ) (b : Bool) (c : Clause) :=
  2*c.length+4+(within x j v b false c+((finalFlag v b false c).toNat+2))

private theorem cons_output (x j : ℕ) (out : Word) (h : Bool) (bs : List Bool) :
    (words x (j+1) bs).reverse++KleinOctantSATMixedCellAction.appendEdge out x j h=
    (words x j (h::bs)).reverse++out := by
  cases h <;> simp [words,targets,KleinOctantSATMixedCellAction.appendEdge,List.append_assoc]

private theorem loop_run (c : Clause) (w out : Word) (x j v q : ℕ) (b seen : Bool) :
    Exec (loop b) (loop b).start (state (writeValues encodeLiteral c++w) out x j v c.length q seen.toNat)
      (within x j v b seen c) (true,state w
        ((words x j (KleinOctantSATFirstTrueMixedFlags.clause v b seen c)).reverse++out)
        x (j+c.length) v 0 q (finalFlag v b seen c).toNat) := by
  induction c generalizing j seen out with
  | nil =>
    simp [words,targets,KleinOctantSATFirstTrueMixedFlags.clause,finalFlag,within,writeValues]
    exact exec_whileCounter_done 6 _ _ rfl
  | cons l c ih =>
    let tail := writeValues encodeLiteral c++w
    let r := state (encodeLiteral l++tail) out x j v (c.length+1) q seen.toNat
    have pop : set r 6 (unary c.length)=state (encodeLiteral l++tail) out x j v c.length q seen.toNat := by
      funext i; fin_cases i <;> rfl
    have ex := KleinOctantSATMixedLiteralWriter.run l tail out x j v c.length q b seen
    rw [←pop] at ex
    have run := exec_whileCounter_next 6 _ (show r 6=true::unary c.length from List.replicate_succ ..) ex
      (ih _ (j+1) (seen || decide (l=⟨v,b⟩)))
    simp only [cons_output] at run
    simp only [writeValues,List.append_assoc,List.length_cons,within,finalFlag,KleinOctantSATFirstTrueMixedFlags.clause,
      show j+(c.length+1)=j+1+c.length by omega]
    exact run

theorem run (c : Clause) (w out : Word) (x j v q : ℕ) (b : Bool) :
    Exec (writer b) (writer b).start (state (encodeClause c++w) out x j v 0 q 0) (ticks x j v b c)
      (true,state w ((words x j (KleinOctantSATFirstTrueMixedFlags.clause v b false c)).reverse++out)
        x (j+c.length) v 0 q 0) := by
  let tail := writeValues encodeLiteral c++w
  let r := state (writeNat c.length++tail) out x j v 0 q 0
  have h := StackParse.exec_readUnary_encoded (k:=8) 0 6 (by decide) c.length tail r rfl
  have rs : set (set r 0 tail) 6 (List.replicate c.length true)=state tail out x j v c.length q 0 := by
    funext i; fin_cases i <;> rfl
  rw [rs,show (r 6).length=0 by rfl,Nat.zero_add] at h
  let result := (words x j (KleinOctantSATFirstTrueMixedFlags.clause v b false c)).reverse++out
  let z := (finalFlag v b false c).toNat
  let last := state w result x (j+c.length) v 0 q z
  have clear := StackWords.exec_clear (k:=8) 8 last
  have done' : set last 8 []=state w result x (j+c.length) v 0 q 0 := by funext i; fin_cases i <;> rfl
  rw [done',show (last 8).length=z from List.length_replicate] at clear
  simp only [encodeClause,SAT.writeList,List.append_assoc]
  exact exec_seq _ _ h (exec_seq _ _ (loop_run c w out x j v q b false) clear)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMixedClauseWriter
