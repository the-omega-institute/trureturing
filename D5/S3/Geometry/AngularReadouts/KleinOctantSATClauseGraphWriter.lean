/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseGraphWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseGraphWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A counted literal loop emits a whole clause's graph chain including its terminal edge and restores the registers for the next clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATLiteralGraphWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseGraphWriter
open Complexity StackProgram KleinOctantSATFormulaGraphWords KleinOctantSATFormulaColorGraph
open KleinOctantSATClauseColorChain (gate chain)
open KleinOctantSATAxisCycleWriter (unary field fieldEncoding field_run)
open KleinOctantSATLiteralGraphWriter (state literal_run steps bits)
open StackMachine (Registers set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def closeRow := seq (field 3) (seq (push 1 false) (seq (push 8 true)
  (seq (StackWords.clear 3) (StackWords.clear 4))))
private def sweep := whileCounter (k:=8) 6 KleinOctantSATLiteralGraphWriter.writer
def writer := seq (StackParse.readUnary (k:=8) 0 6) (seq sweep closeRow)
def encoding := StackParse.readUnaryEncoding.sum ((Encoding.bool.sum KleinOctantSATLiteralGraphWriter.encoding).sum
  (fieldEncoding.sum (Encoding.bool.sum (Encoding.bool.sum (Encoding.bool.sum Encoding.bool)))))

private theorem close_run (w out : Word) (p i k m z : ℕ) :
    Exec closeRow closeRow.start (state w out p i k 0 m z) (6*p+i+14)
      (true,state w ((edgeBits (p,0)).reverse++out) 0 0 k 0 m (z+1)) := by
  let a := state w out p i k 0 m z
  let x := (SAT.writeNat p).reverse++out
  let b := state w x p i k 0 m z
  let c := state w (false::x) p i k 0 m z
  let d := state w (false::x) p i k 0 m (z+1)
  let e := state w (false::x) 0 i k 0 m (z+1)
  have h := field_run 3 a p (by decide) (by decide) rfl rfl
  have h₂ := exec_push (k:=8) 1 false b
  have h₃ := exec_push (k:=8) 8 true c
  have h₄ := StackWords.exec_clear (k:=8) 3 d
  have h₅ := StackWords.exec_clear (k:=8) 4 e
  have ab : set a 1 ((SAT.writeNat p).reverse++a 1)=b := by funext j; fin_cases j <;> rfl
  have bc : set b 1 (false::b 1)=c := by funext j; fin_cases j <;> rfl
  have cd : set c 8 (true::c 8)=d := by funext j; fin_cases j <;> rfl
  have de : set d 3 []=e := by funext j; fin_cases j <;> rfl
  have ef : set e 4 []=state w (false::x) 0 0 k 0 m (z+1) := by funext j; fin_cases j <;> rfl
  rw [ab] at h
  rw [bc] at h₂
  rw [cd] at h₃
  rw [de,show (d 3).length=p from List.length_replicate] at h₄
  rw [ef,show (e 4).length=i from List.length_replicate] at h₅
  have run := exec_seq _ _ h (exec_seq _ _ h₂ (exec_seq _ _ h₃ (exec_seq _ _ h₄ h₅)))
  rw [show 5*p+6+(2+(2+(p+2+(i+2))))=6*p+i+14 by omega] at run
  simp only [edgeBits,List.reverse_append,SAT.writeNat,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append]
  exact run

private theorem sweep_close (c : SAT.Clause) (w out : Word) (p old k m z B : ℕ)
    (hp : p≤B) (hold : old≤B) (hk : k+3*c.length≤B) (hv : ∀ l∈c, l.var≤B) :
    ∃ t u mid, Exec sweep sweep.start (state (SAT.writeValues SAT.encodeLiteral c++w) out p old k c.length m z) t (true,mid) ∧
      Exec closeRow closeRow.start mid u
        (true,state w (((chain k p (c.map site)).flatMap edgeBits).reverse++out) 0 0 (k+3*c.length) 0 m (z+5*c.length+1)) ∧
      t+u≤c.length*(64*B+129)+7*B+16 := by
  induction c generalizing p old k out z with
  | nil =>
    refine ⟨2,6*p+old+14,_,exec_whileCounter_done 6 _ _ rfl,?_,?_⟩
    · simpa [chain,SAT.writeValues] using close_run w out p old k m z
    · simp; omega
  | cons l c ih =>
    let rest := SAT.writeValues SAT.encodeLiteral c++w
    let output := (bits p k l).reverse++out
    have hlen := List.length_cons (a:=l) (as:=c)
    obtain ⟨t,u,mid,loop,last,ht⟩ := ih output k l.var (k+3) (z+5) (by omega)
      (hv l (by simp)) (by omega) (fun a ha => hv a (by simp [ha]))
    let before := state (SAT.encodeLiteral l++rest) out p old k (c.length+1) m z
    have counter : before 6=true::unary c.length := List.replicate_succ ..
    have pop : set before 6 (unary c.length)=state (SAT.encodeLiteral l++rest) out p old k c.length m z := by
      funext j; fin_cases j <;> rfl
    have body := literal_run rest out p old k c.length m z l
    rw [← pop] at body
    have loop' := exec_whileCounter_next 6 _ counter body loop
    refine ⟨steps p old k l+t+1,u,mid,?_,?_,?_⟩
    · simp only [SAT.writeValues,List.append_assoc,List.length_cons]
      exact loop'
    · simpa only [output,bits,List.map_cons,chain,List.flatMap_append,List.reverse_append,List.append_assoc,
        List.length_cons,show k+3+3*c.length=k+3*(c.length+1) by omega,
        show z+5+5*c.length+1=z+5*(c.length+1)+1 by omega] using last
    · have hl := hv l (by simp)
      have cost : steps p old k l≤64*B+128 := by
        unfold steps; split <;> omega
      rw [List.length_cons,Nat.succ_mul]; omega

/-- With fresh vertex IDs and literal indices bounded by B, a clause of length n
    costs at most n*(64*B+131)+7*B+20 stack instructions. -/
theorem clause_run (c : SAT.Clause) (w out : Word) (k m z B : ℕ)
    (hk : k+3*c.length≤B) (hv : ∀ l∈c, l.var≤B) :
    ∃ t≤c.length*(64*B+131)+7*B+20,
      Exec writer writer.start (state (SAT.encodeClause c++w) out 0 0 k 0 m z) t
        (true,state w (((chain k 0 (c.map site)).flatMap edgeBits).reverse++out) 0 0 (k+3*c.length) 0 m (z+5*c.length+1)) := by
  let rest := SAT.writeValues SAT.encodeLiteral c++w
  let a := state (SAT.writeNat c.length++rest) out 0 0 k 0 m z
  have read := StackParse.exec_readUnary_encoded (k:=8) 0 6 (by decide) c.length rest a rfl
  have ra : set (set a 0 rest) 6 (List.replicate c.length true)=state rest out 0 0 k c.length m z := by
    funext j; fin_cases j <;> rfl
  rw [ra,show (a 6).length=0 from rfl,Nat.zero_add] at read
  obtain ⟨t,u,mid,loop,last,cost⟩ := sweep_close c w out 0 0 k m z B (Nat.zero_le _) (Nat.zero_le _) hk hv
  refine ⟨2*c.length+4+(t+u),?_,?_⟩
  · rw [show c.length*(64*B+131)=c.length*(64*B+129)+2*c.length by ring]; omega
  · simp only [SAT.encodeClause,SAT.writeList,List.append_assoc]
    exact exec_seq _ _ read (exec_seq _ _ loop last)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseGraphWriter
