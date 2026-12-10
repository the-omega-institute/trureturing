/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFormulaClauseSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFormulaClauseSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consume the clause count and every encoded clause, write the full chain list and bound the finite-stack time by literal occurrences and clause count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseGraphWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaClauseSweep
open Complexity StackProgram KleinOctantSATFormulaGraphWords KleinOctantSATFormulaColorGraph
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (set)
set_option autoImplicit false

private def sweep := whileCounter (k:=8) 7 KleinOctantSATClauseGraphWriter.writer
def writer := seq (StackParse.readUnary (k:=8) 0 7) sweep
def encoding := StackParse.readUnaryEncoding.sum (Encoding.bool.sum KleinOctantSATClauseGraphWriter.encoding)

private theorem sweep_run (f : SAT.CNF) (w out : Word) (k z B : ℕ)
    (hk : k+3*occurrences f≤B) (hv : ∀ c∈f, ∀ l∈c, l.var≤B) :
    ∃ t≤occurrences f*(64*B+131)+f.length*(7*B+21)+2,
      Exec sweep sweep.start (state (SAT.writeValues SAT.encodeClause f++w) out 0 0 k 0 f.length z) t
        (true,state w (((clauses k f).flatMap edgeBits).reverse++out) 0 0 (k+3*occurrences f) 0 0
          (z+5*occurrences f+f.length)) := by
  induction f generalizing out k z with
  | nil =>
    refine ⟨2,by simp [occurrences],?_⟩
    simp [SAT.writeValues,occurrences,clauses]
    exact exec_whileCounter_done 7 KleinOctantSATClauseGraphWriter.writer (state w out 0 0 k 0 0 z) rfl
  | cons c f ih =>
    let rest := SAT.writeValues SAT.encodeClause f++w
    let out' := ((KleinOctantSATClauseColorChain.chain k 0 (c.map site)).flatMap edgeBits).reverse++out
    have occ : occurrences (c::f)=c.length+occurrences f := by simp [occurrences]
    rw [occ] at hk
    obtain ⟨s,hs,body⟩ := KleinOctantSATClauseGraphWriter.clause_run c rest out k f.length z B
      (by omega) (hv c (by simp))
    obtain ⟨t,ht,loop⟩ := ih out' (k+3*c.length) (z+5*c.length+1) (by omega)
      (fun a ha => hv a (by simp [ha]))
    let before := state (SAT.encodeClause c++rest) out 0 0 k 0 (f.length+1) z
    have counter : before 7=true::unary f.length := List.replicate_succ ..
    have pop : set before 7 (unary f.length)=state (SAT.encodeClause c++rest) out 0 0 k 0 f.length z := by
      funext j; fin_cases j <;> rfl
    rw [← pop] at body
    have run := exec_whileCounter_next 7 _ counter body loop
    refine ⟨s+t+1,?_,?_⟩
    · rw [occ,List.length_cons]; nlinarith only [hs,ht]
    · simp only [SAT.writeValues,List.append_assoc,clauses,List.flatMap_append,List.reverse_append,List.length_cons,occ]
      rw [show k+3*(c.length+occurrences f)=k+3*c.length+3*occurrences f by omega,
        show z+5*(c.length+occurrences f)+(f.length+1)=z+5*c.length+1+5*occurrences f+f.length by omega]
      exact run

theorem formula_run (f : SAT.CNF) (w out : Word) (k z B : ℕ)
    (hk : k+3*occurrences f≤B) (hv : ∀ c∈f, ∀ l∈c, l.var≤B) :
    ∃ t≤occurrences f*(64*B+131)+f.length*(7*B+23)+6,
      Exec writer writer.start (state (SAT.encode f++w) out 0 0 k 0 0 z) t
        (true,state w (((clauses k f).flatMap edgeBits).reverse++out) 0 0 (k+3*occurrences f) 0 0
          (z+5*occurrences f+f.length)) := by
  let rest := SAT.writeValues SAT.encodeClause f++w
  let a := state (SAT.writeNat f.length++rest) out 0 0 k 0 0 z
  have read := StackParse.exec_readUnary_encoded (k:=8) 0 7 (by decide) f.length rest a rfl
  have ra : set (set a 0 rest) 7 (List.replicate f.length true)=state rest out 0 0 k 0 f.length z := by
    funext j; fin_cases j <;> rfl
  rw [ra,show (a 7).length=0 from rfl,Nat.zero_add] at read
  obtain ⟨t,ht,loop⟩ := sweep_run f w out k z B hk hv
  refine ⟨2*f.length+4+t,?_,?_⟩
  · rw [show f.length*(7*B+23)=f.length*(7*B+21)+2*f.length by ring]; omega
  · simp only [SAT.encode,SAT.writeList,List.append_assoc]
    exact exec_seq _ _ read loop

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaClauseSweep
