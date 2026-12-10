/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATGraphFileFinish
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATGraphFileFinish
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Join variable and clause graph writers, restore forward row order and prepend the two graph header fields with a quadratic stack instruction bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaClauseSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATGraphFileFinish
open Complexity StackProgram KleinOctantSATFormulaGraphWords KleinOctantSATFormulaColorGraph
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (bank unary)
open KleinOctantSATVariableGraphWriter (written initial counters)
open StackMachine (Registers set)
set_option autoImplicit false

private def prepare := seq (StackWords.length (k:=8) 0 8 2)
  (seq (StackTableauArithmetic.addLength 3 8 2) (seq (StackControl.moveWord 3 5 2) (StackWords.clear 4)))
private def prepareEncoding := StackWords.copyMapEncoding.sum
  (StackTableauArithmetic.addEncoding.sum (StackControl.moveEncoding.sum Encoding.bool))
private def finish := seq (StackWords.transfer (k:=8) 1 0)
  (seq (StackTableauArithmetic.prependNat 8 0 2) (StackTableauArithmetic.prependNat 5 0 2))
private def finishEncoding := (Encoding.fin 3).sum
  (StackTableauArithmetic.prependNatEncoding.sum StackTableauArithmetic.prependNatEncoding)
def writer := seq prepare (seq KleinOctantSATFormulaClauseSweep.writer finish)
def encoding := prepareEncoding.sum (KleinOctantSATFormulaClauseSweep.encoding.sum finishEncoding)

private theorem prepare_run (w out : Word) :
    Exec prepare prepare.start (bank (counters w.length) 0 out (initial w)) (25*w.length+51)
      (true,state w out 0 0 (pos w.length) 0 0 (3+3*w.length)) := by
  let L := w.length
  let a := bank (counters L) 0 out (initial w)
  let b := state w out (pos L) (neg L) 2 0 0 L
  let c := state w out (pos L) (neg L) 2 0 0 (3+3*L)
  let d := state w out 0 (neg L) (pos L) 0 0 (3+3*L)
  have h₁ := StackWords.exec_length (k:=8) 0 8 2 (by decide) (by decide) (by decide) a rfl
  have h₂ := StackTableauArithmetic.exec_addLength (k:=8) 3 8 2 (by decide) (by decide) (by decide) b rfl
  have h₃ := StackControl.exec_moveWord (k:=8) 3 5 2 (by decide) (by decide) (by decide) c rfl
  have h₄ := StackWords.exec_clear (k:=8) 4 d
  have ab : set a 8 (List.replicate (a 0).length true)=b := by funext j; fin_cases j <;> rfl
  have plus : unary (pos L)++unary L=unary (3+3*L) := by
    rw [show 3+3*L=pos L+L by unfold pos; omega]; exact (List.replicate_add ..).symm
  have bc : set b 8 (List.replicate (pos L) true++b 8)=c := by
    funext j; fin_cases j <;> first | rfl | exact plus
  have cd : set (set c 3 []) 5 (c 3)=d := by funext j; fin_cases j <;> rfl
  have de : set d 4 []=state w out 0 0 (pos L) 0 0 (3+3*L) := by funext j; fin_cases j <;> rfl
  rw [ab] at h₁
  rw [show (b 3).length=pos L from List.length_replicate,bc] at h₂
  rw [show (c 3).length=pos L from List.length_replicate,show (c 5).length=2 from rfl,cd] at h₃
  rw [show (d 4).length=neg L from List.length_replicate,de] at h₄
  have run := exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃ h₄))
  change Exec _ _ _ (0+5*L+6+(5*pos L+4+(2+4*pos L+6+(neg L+2)))) _ at run
  rw [show 0+5*L+6+(5*pos L+4+(2+4*pos L+6+(neg L+2)))=25*L+51 by unfold neg pos; omega] at run
  exact run

private theorem finish_run (buf : Word) (v z : ℕ) :
    Exec finish finish.start (state [] buf.reverse 0 0 v 0 0 z) (2*buf.length+5*z+5*v+14)
      (true,state (SAT.writeNat v++SAT.writeNat z++buf) [] 0 0 v 0 0 z) := by
  let a := state [] buf.reverse 0 0 v 0 0 z
  let b := state buf [] 0 0 v 0 0 z
  let c := state (SAT.writeNat z++buf) [] 0 0 v 0 0 z
  have h := StackWords.exec_transfer (k:=8) 1 0 (by decide) a
  have ab : set (set a 1 []) 0 ((a 1).reverse++a 0)=b := by
    change set (set a 1 []) 0 (buf.reverse.reverse++[])=b
    rw [List.reverse_reverse,List.append_nil]
    funext j; fin_cases j <;> rfl
  rw [ab,show (a 1).length=buf.length from List.length_reverse] at h
  have h₂ := StackTableauArithmetic.exec_prependNat (k:=8) 8 0 2 (by decide) (by decide) (by decide) b rfl
  have h₃ := StackTableauArithmetic.exec_prependNat (k:=8) 5 0 2 (by decide) (by decide) (by decide) c rfl
  have bc : set b 0 (SAT.writeNat z++b 0)=c := by funext j; fin_cases j <;> rfl
  have cd : set c 0 (SAT.writeNat v++c 0)=state (SAT.writeNat v++SAT.writeNat z++buf) [] 0 0 v 0 0 z := by
    rw [List.append_assoc]; funext j; fin_cases j <;> rfl
  rw [show (b 8).length=z from List.length_replicate,bc] at h₂
  rw [show (c 5).length=v from List.length_replicate,cd] at h₃
  have run := exec_seq _ _ h (exec_seq _ _ h₂ h₃)
  rw [show 2*buf.length+2+(5*z+6+(5*v+6))=2*buf.length+5*z+5*v+14 by omega] at run
  exact run

/-- Complete a validated prefix on exactly the original encoded SAT input. -/
theorem valid_run (f : SAT.CNF) :
    let w := SAT.encode f
    let L := w.length
    ∃ t≤1000*(L+1)^2, ∃ r, Exec writer writer.start (bank (counters L) 0 (written w).reverse (initial w)) t (true,r)
      ∧ r 0=compileFormula f := by
  let w := SAT.encode f
  let L := w.length
  let buf := (graph L f).flatMap edgeBits
  let v := vertices L f
  let z := (graph L f).length
  have counts := counts_bound f
  change occurrences f+f.length≤L at counts
  have hv : v≤3+5*L := by dsimp [v,vertices,pos]; omega
  have hz : z≤3+8*L := by dsimp [z]; rw [graph_length]; omega
  have size := output_bits w
  have eq : reduce w=compileFormula f := by simp [reduce,w]
  rw [eq] at size
  change (serialize v (graph L f)).length≤150*(L+1)^2 at size
  have hb : buf.length≤150*(L+1)^2 := by simp only [serialize,List.length_append] at size; dsimp [buf]; omega
  have start := prepare_run w (written w).reverse
  have bound : pos L+3*occurrences f≤3+5*L := hv
  obtain ⟨s,hs,body⟩ := KleinOctantSATFormulaClauseSweep.formula_run f [] (written w).reverse (pos L) (3+3*L)
    (3+5*L) bound (fun c hc l hl => by have h := encoded_range f c hc l hl; change l.var<L at h; omega)
  rw [List.append_nil] at body
  have layout : ((clauses (pos L) f).flatMap edgeBits).reverse++(written w).reverse=buf.reverse := by
    simp [buf,graph,written,List.flatMap_append,List.reverse_append,L]
  rw [layout,← graph_length] at body
  have end' := finish_run buf v z
  have run := exec_seq _ _ start (exec_seq _ _ body end')
  refine ⟨_,?_,_,run,?_⟩
  · have h₁ := Nat.mul_le_mul_right (64*(3+5*L)+131) (show occurrences f≤L by omega)
    have h₂ := Nat.mul_le_mul_right (7*(3+5*L)+23) (show f.length≤L by omega)
    change 25*L+51+(s+(2*buf.length+5*z+5*v+14))≤1000*(L+1)^2
    nlinarith only [hs,h₁,h₂,hb,hv,hz]
  · rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATGraphFileFinish
