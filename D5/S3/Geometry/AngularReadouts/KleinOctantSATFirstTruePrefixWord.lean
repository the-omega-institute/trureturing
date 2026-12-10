/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePrefixWord
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePrefixWord
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read a unary query followed by signed prefix fields on one tape. Write both polarity flags and the exact field count, with a quadratic tape bound in the complete input bit length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixWord
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATFirstTruePrefixMachine (fields bank sweep sweep_run)
open KleinOctantSATFirstTrueLiteralProbe (unary)
set_option autoImplicit false

def query (v : ℕ) (xs : SAT.Clause) := SAT.writeNat v++fields xs
def result (v : ℕ) (xs : SAT.Clause) : Word :=
  decide ((⟨v,false⟩ : SAT.Literal)∈xs) :: decide ((⟨v,true⟩ : SAT.Literal)∈xs) :: SAT.writeNat xs.length

private def flag (j : Fin 7) : Program 6 (Fin 4) where
  start := 0
  code i := match i with
    | 0 => .peek j 1 2 2
    | 1 => .push 0 false 3
    | 2 => .push 0 true 3
    | _ => .halt true

private theorem flag_run (j : Fin 7) (r : Registers 6) :
    Exec (flag j) 0 r 3 (true,set r 0 ((! (r j).isEmpty)::r 0)) := by
  cases h : r j with
  | nil =>
    apply Exec.next (q':=1) (r':=r)
    · simp [StackProgram.step,flag,h,StackMachine.branch]
    · exact .next rfl (.halt rfl)
  | cons b tail =>
    apply Exec.next (q':=2) (r':=r)
    · cases b <;> simp [StackProgram.step,flag,h,StackMachine.branch]
    · exact .next rfl (.halt rfl)

private def emit := seq (push (k:=6) 0 false) (seq (StackWords.transfer 5 0) (seq (flag 4) (flag 3)))
def program := seq (StackParse.readUnary (k:=6) 0 1) (seq sweep emit)
def initial (w : Word) : Registers 6 := fun j => if j=0 then w else []

private theorem emit_run (v : ℕ) (xs : SAT.Clause) : let n := xs.count ⟨v,false⟩; let p := xs.count ⟨v,true⟩
    ∃ out, Exec emit emit.start (bank [] v n p xs.length []) (2+(2*xs.length+2+(3+3))) (true,out) ∧ out 0=result v xs := by
  let r := bank [] v (xs.count ⟨v,false⟩) (xs.count ⟨v,true⟩) xs.length []
  let mid := set r 0 [false]
  let acc := set (set mid 5 []) 0 (SAT.writeNat xs.length)
  have move := StackWords.exec_transfer (k:=6) 5 0 (by decide) mid
  have rev : (mid 5).reverse++mid 0=SAT.writeNat xs.length := by
    change (List.replicate xs.length true).reverse++[false]=_
    simp [StackParse.writeNat_eq]
  rw [rev, show (mid 5).length=xs.length from List.length_replicate] at move
  have pos := flag_run 4 acc
  let marked := set acc 0 ((! (acc 4).isEmpty)::acc 0)
  have neg := flag_run 3 marked
  refine ⟨_,exec_seq _ _ (exec_push (k:=6) 0 false r) (exec_seq _ _ move (exec_seq _ _ pos neg)),?_⟩
  change (! (unary (xs.count ⟨v,false⟩)).isEmpty) :: (! (unary (xs.count ⟨v,true⟩)).isEmpty) :: SAT.writeNat xs.length = _
  simp [result,unary,List.count_eq_zero]

theorem program_run (v : ℕ) (xs : SAT.Clause) : ∃ t out, t ≤ 8*(query v xs).length+16 ∧
    Exec program program.start (initial (query v xs)) t (true,out) ∧ out 0=result v xs := by
  let w := query v xs
  let r := initial w
  have parse := StackParse.exec_readUnary_encoded (k:=6) 0 1 (by decide) v (fields xs) r rfl
  have mid : set (set r 0 (fields xs)) 1 (unary v)=bank (fields xs) v 0 0 0 [] := by
    funext i; fin_cases i <;> rfl
  change Exec _ _ _ (0+2*v+4) (true,set (set r 0 (fields xs)) 1 (unary v)) at parse
  rw [mid,Nat.zero_add] at parse
  obtain ⟨t,ht,hr⟩ := sweep_run xs v []
  obtain ⟨out,last,hout⟩ := emit_run v xs
  have count : ∀ c : SAT.Clause, c.length ≤ (fields c).length := by
    intro c
    induction c with
    | nil => rfl
    | cons l c ih =>
      change c.length ≤ (SAT.writeValues SAT.encodeLiteral c).length at ih
      simp only [List.length_cons,fields,SAT.writeValues,List.length_append,SATBounds.encodeLiteral_length]
      omega
  refine ⟨_,out,?_,exec_seq _ _ parse (exec_seq _ _ hr last),hout⟩
  have h := count xs
  simp only [query,List.length_append,SATBounds.writeNat_length]
  omega

private noncomputable def encodeControl {L : Type} [Fintype L] (start : L) : Encoding L :=
  let e := (Fintype.equivFin L).trans (finCongr (show Fintype.card L=Fintype.card L-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨start⟩ : Nonempty L)
    omega))
  ⟨_,e,e.symm,e.symm_apply_apply⟩
noncomputable def machine := compile program (encodeControl program.start)

theorem tape_run (v : ℕ) (xs : SAT.Clause) : let w := query v xs
    ∃ t tape, t ≤ 10000*(w.length+1)^2 ∧ Complexity.runInput (StackCompile.compile machine) t w=some (true,tape) ∧
      tape.output=result v xs := by
  let w := query v xs
  obtain ⟨u,out,hu,exec,hout⟩ := program_run v xs
  have stack : StackMachine.runInput machine u w=some (true,out) := compile_exec _ exec
  obtain ⟨t,tape,ht,h,ho⟩ := StackCompile.simulate machine u _ _ stack
  refine ⟨t,tape,ht.trans ?_,h,ho.trans hout⟩
  let L := w.length
  change u ≤ 8*L+16 at hu
  change 2*L+2*6+9+u*(4*((6+1)*(L+u+1)+1)+13) ≤ 10000*(L+1)^2
  calc
    _ ≤ 2*L+2*6+9+(8*L+16)*(4*(7*(L+(8*L+16)+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixWord
