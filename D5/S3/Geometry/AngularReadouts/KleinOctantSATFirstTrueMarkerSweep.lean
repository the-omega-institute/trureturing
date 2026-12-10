/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMarkerSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consume the original CNF word, advance the marker on every clause including empty ones, and append the full variable and occurrence incidence suffix with a counted nine-stack program. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerClause

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerSweep
open Complexity StackProgram
open SAT (CNF encode encodeClause writeNat writeValues)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFormulaGraphWords (edgeBits)
open KleinOctantSATFirstTrueMarkerCells (choiceRows choiceTime)
open StackMachine (set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def occurrences (x p : ℕ) : CNF → List (ℕ × ℕ)
  | [] => []
  | c::f => KleinOctantSATFirstTrueMarkerClause.rows x p c.length++occurrences (x+c.length) (p+1) f
private def body := whileCounter (k:=8) 7 KleinOctantSATFirstTrueMarkerClause.clause
private def scan := seq (StackParse.readUnary (k:=8) 0 7) body
def writer := seq KleinOctantSATFirstTrueMarkerCells.choices scan
def encoding := KleinOctantSATFirstTrueMarkerCells.encoding.sum
  (StackParse.readUnaryEncoding.sum (Encoding.bool.sum KleinOctantSATFirstTrueMarkerClause.encoding))

def scanTime (x p : ℕ) (f : CNF) := 3*(writeValues encodeClause f).length+
  5*((occurrences x p f).flatMap edgeBits).length+7*f.flatten.length+6*f.length+2

private theorem body_run (f : CNF) (x p z : ℕ) (tail out : Word) :
    Exec body body.start (state (writeValues encodeClause f++tail) out x p 0 0 f.length z) (scanTime x p f)
      (true,state tail (((occurrences x p f).flatMap edgeBits).reverse++out) (x+f.flatten.length) (p+f.length) 0 0 0 z) := by
  induction f generalizing x p out with
  | nil =>
    simp [scanTime,occurrences,writeValues]
    exact exec_whileCounter_done 7 _ _ rfl
  | cons c f ih =>
    let rest := writeValues encodeClause f++tail
    let r := state (encodeClause c++rest) out x p 0 0 (f.length+1) z
    let buf := ((KleinOctantSATFirstTrueMarkerClause.rows x p c.length).flatMap edgeBits).reverse++out
    have pop : set r 7 (unary f.length)=state (encodeClause c++rest) out x p 0 0 f.length z := by
      funext j; fin_cases j <;> rfl
    have a := KleinOctantSATFirstTrueMarkerClause.clause_run c rest out x p f.length z
    rw [←pop] at a
    have run := exec_whileCounter_next 7 _ (show r 7=true::unary f.length from List.replicate_succ ..) a
      (ih (x+c.length) (p+1) buf)
    have cost : scanTime x p (c::f)=KleinOctantSATFirstTrueMarkerClause.ticks x p c+scanTime (x+c.length) (p+1) f+1 := by
      simp [scanTime,occurrences,writeValues,encodeClause,SAT.writeList,KleinOctantSATFirstTrueMarkerClause.ticks,
        KleinOctantSATFirstTrueMarkerClause.sweepTime,List.flatMap_append]; omega
    simp only [writeValues,cost,occurrences,List.flatMap_append,List.reverse_append,List.append_assoc,List.flatten_cons,
      List.length_append,List.length_cons,show x+(c.length+f.flatten.length)=x+c.length+f.flatten.length by omega,
      show p+(f.length+1)=p+1+f.length by omega]
    exact run

def payload (d w : ℕ) (f : CNF) := choiceRows 0 w d++occurrences (2*d) (w+d) f
def ticks (d w : ℕ) (f : CNF) := choiceTime 0 w d+(2*f.length+4+scanTime (2*d) (w+d) f)

theorem run (f : CNF) (d w z : ℕ) (tail out : Word) :
    Exec writer writer.start (state (encode f++tail) out 0 w 0 d 0 z) (ticks d w f)
      (true,state tail (((payload d w f).flatMap edgeBits).reverse++out) (2*d+f.flatten.length) (w+d+f.length) 0 0 0 z) := by
  let rest := writeValues encodeClause f++tail
  let buf := ((choiceRows 0 w d).flatMap edgeBits).reverse++out
  let r := state (writeNat f.length++rest) buf (2*d) (w+d) 0 0 0 z
  let s := state rest buf (2*d) (w+d) 0 0 f.length z
  have read := StackParse.exec_readUnary_encoded (k:=8) 0 7 (by decide) f.length rest r rfl
  have rs : set (set r 0 rest) 7 (List.replicate f.length true)=s := by funext j; fin_cases j <;> rfl
  rw [rs,show (r 7).length=0 by rfl,Nat.zero_add] at read
  have start := KleinOctantSATFirstTrueMarkerCells.choices_run (encode f++tail) out 0 w 0 d 0 z
  simp only [Nat.zero_add,encode,SAT.writeList,List.append_assoc] at start
  simp only [payload,List.flatMap_append,List.reverse_append,List.append_assoc,encode,SAT.writeList]
  exact exec_seq _ _ start (exec_seq _ _ read (body_run ..))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMarkerSweep
