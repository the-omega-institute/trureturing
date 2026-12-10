/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySelectorMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Assemble and compile the complete selector formula from its unary source word. Count the exact number of primitive instructions in terms of its original bit length, clause count and occurrence count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorLists
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityWordReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorMachine
open Complexity StackProgram
open SAT (CNF Clause encode encodeClause writeValues writeNat)
open SATBounds (encodeClause_cons_length encode_cons_length)
open KleinOctantSATMajoritySelector (guardClause formula)
open KleinOctantSATMajoritySelectorFields (bank)
open KleinOctantSATMajoritySelectorLists (litTicks clauseCode header headerCode header_run clause clause_run)
open StackMachine (set)
set_option autoImplicit false

def rowLoop := whileCounter 7 clause
def extraClause := encodeClause [⟨0,false⟩,⟨1,false⟩]
def render := seq (header true extraClause) rowLoop
def writer := seq render (StackWords.transfer (k:=8) 1 0)
def encoding := ((headerCode extraClause).sum (Encoding.bool.sum clauseCode)).sum (Encoding.fin 3)
def rowTicks : CNF → ℕ
  | [] => 2
  | c::f => 7*c.length+17+litTicks c+rowTicks f+1

private theorem row_loop (f : CNF) (w out : Word) : Exec rowLoop rowLoop.start
    (bank (writeValues encodeClause f++w) out 0 0 f.length) (rowTicks f)
    (true,bank w ((writeValues encodeClause (f.map guardClause)).reverse++out) 0 0 0) := by
  induction f generalizing out with
  | nil => exact exec_whileCounter_done 7 clause _ rfl
  | cons c f ih =>
    let tail := writeValues encodeClause f++w
    let src := encodeClause c++tail
    let s := bank src out 0 0 (f.length+1)
    let o := (encodeClause (guardClause c)).reverse++out
    have dec : set s 7 (List.replicate f.length true)=bank src out 0 0 f.length := by funext i; fin_cases i <;> rfl
    have body := clause_run c tail out f.length
    change Exec _ _ (bank src out 0 0 f.length) _ _ at body
    rw [←dec] at body
    have all := exec_whileCounter_next 7 clause (show s 7=true::List.replicate f.length true from rfl) body (ih o)
    simpa only [rowLoop,whileCounter,rowTicks,List.map_cons,writeValues,List.append_assoc,List.reverse_append,
      List.length_cons,s,src,tail,o] using all

private theorem lit_balance (c : Clause) : litTicks c+2*c.length+6=8*(encodeClause c).length := by
  induction c with
  | nil => rfl
  | cons l c ih => simp only [litTicks,encodeClause_cons_length,List.length_cons]; omega

private theorem row_balance (f : CNF) : rowTicks f+6=8*(encode f).length+5*f.flatten.length+4*f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    have hc := lit_balance c
    simp only [rowTicks,encode_cons_length,List.flatten_cons,List.length_append,List.length_cons]
    omega

def ticks (f : CNF) := 10*(encode f).length+9*f.flatten.length+17*f.length+43

theorem run (f : CNF) : Exec writer writer.start (bank (encode f) [] 0 0 0) (ticks f)
    (true,bank (encode (formula f)) [] 0 0 0) := by
  let startBits := writeNat (f.length+1)++extraClause
  let dst := encode (formula f)
  have hd := header_run true f.length 0 extraClause (writeValues encodeClause f) []
  have bd := row_loop f [] startBits.reverse
  rw [List.append_nil] at bd
  rw [List.append_nil] at hd
  have front := exec_seq _ _ hd bd
  have output : dst=startBits++writeValues encodeClause (f.map guardClause) := by
    simp only [dst,encode,SAT.writeList,formula,List.length_cons,List.length_map,writeValues,startBits,
      extraClause,List.append_assoc]
  have first : Exec render render.start (bank (encode f) [] 0 0 0) (7*f.length+29+rowTicks f)
      (true,bank [] dst.reverse 0 0 0) := by
    rw [output,List.reverse_append]
    exact front
  have mv := StackWords.exec_transfer (k:=8) 1 0 (by decide) (bank [] dst.reverse 0 0 0)
  have post : set (set (bank [] dst.reverse 0 0 0) 1 []) 0
      ((bank [] dst.reverse 0 0 0 1).reverse++bank [] dst.reverse 0 0 0 0)=bank dst [] 0 0 0 := by
    change set (set _ 1 []) 0 (dst.reverse.reverse++[])=_
    rw [List.reverse_reverse,List.append_nil]
    funext i; fin_cases i <;> rfl
  rw [post,show (bank [] dst.reverse 0 0 0 1).length=dst.length from List.length_reverse] at mv
  have balance := row_balance f
  have size := KleinOctantSATMajorityWordReduction.selector_bits f
  rw [show ticks f=7*f.length+29+rowTicks f+(2*dst.length+2) by dsimp [ticks,dst]; omega]
  exact exec_seq _ _ first mv

theorem bound (f : CNF) : ticks f≤27*(encode f).length+43 := by
  have h := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at h
  unfold ticks; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelectorMachine
