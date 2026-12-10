/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueQueryMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueQueryMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One fixed machine reads the queried value, raw variable name, literal prefix count and source offset, then scans in place. On correctly addressed fields its stack time is linear and its binary single-tape time quadratic in the whole query word. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueClauseScan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueQueryMachine
open Complexity StackProgram StackControl KleinOctantSATFirstTrueLiteralProbe KleinOctantSATFirstTrueClauseScan
open StackMachine (Registers set)
set_option autoImplicit false

def query (p : Bool) (v count offset : ℕ) (source : Word) :=
  p :: (SAT.writeNat v ++ (SAT.writeNat count ++ (SAT.writeNat offset ++ source)))

private def skipBytes := whileCounter (k:=3) 3 (pop 0)
private theorem skip_run (a tail : Word) (v c : ℕ) :
    Exec skipBytes skipBytes.start (bank (a ++ tail) v c a.length) (3*a.length+2)
      (true,bank tail v c 0) := by
  induction a with
  | nil => exact exec_whileCounter_done 3 (pop 0) _ rfl
  | cons b a ih =>
    have ctr : bank ((b::a) ++ tail) v c (a.length+1) 3 = true :: unary a.length := rfl
    have one : Exec (pop (k:=3) 0) false (set (bank ((b::a) ++ tail) v c (a.length+1)) 3 (unary a.length)) 2
        (true,bank (a ++ tail) v c a.length) := by
      rw [put3]
      exact (put0 ((b::a) ++ tail) (a ++ tail) v c a.length) ▸ exec_pop 0 _
    have e := exec_whileCounter_next 3 (pop 0) ctr one ih
    change Exec (whileCounter 3 (pop 0)) (.inl false) _ _ _
    simpa only [List.length_cons,show 3*(a.length+1)+2 = 2+(3*a.length+2)+1 by omega] using e

private def header := seq (StackParse.readUnary (k:=3) 0 1)
  (seq (StackParse.readUnary 0 2) (StackParse.readUnary 0 3))
private def pipeline (p : Bool) := seq header (seq skipBytes (scan p))

private def sign : Program 3 (Fin 3) where
  start := 0
  code q := if q=0 then .pop 0 1 1 2 else .halt (decide (q=2))

def program := choose sign (pipeline true) (pipeline false)

private theorem header_run (v c k : ℕ) (w : Word) :
    Exec header header.start (bank (SAT.writeNat v ++ (SAT.writeNat c ++ (SAT.writeNat k ++ w))) 0 0 0)
      ((2*v+4)+((2*c+4)+(2*k+4))) (true,bank w v c k) := by
  let t := SAT.writeNat k ++ w
  let s := SAT.writeNat c ++ t
  have a := StackParse.exec_readUnary_encoded (k:=3) 0 1 (by decide) v s (bank (SAT.writeNat v++s) 0 0 0) rfl
  have b := StackParse.exec_readUnary_encoded (k:=3) 0 2 (by decide) c t (bank s v 0 0) rfl
  have z := StackParse.exec_readUnary_encoded (k:=3) 0 3 (by decide) k w (bank t v c 0) rfl
  simp only [put0,put1,put2,put3,at1,at2,at3,List.length_replicate,Nat.zero_add] at a b z
  exact exec_seq _ _ a (exec_seq _ _ b z)

theorem query_run (p : Bool) (v : ℕ) (a : Word) (pre : SAT.Clause) (l : SAT.Literal) (tail : Word) :
    let w := query p v pre.length a.length (a ++ (fields pre ++ (SAT.encodeLiteral l ++ tail)))
    ∃ t out, t ≤ 8*(w.length+1) ∧ Exec program program.start (bank w 0 0 0) t
      (decide (conflict v p pre l),out) := by
  let inside := fields pre ++ (SAT.encodeLiteral l ++ tail)
  let src := a ++ inside
  let raw := SAT.writeNat v ++ (SAT.writeNat pre.length ++ (SAT.writeNat a.length ++ src))
  have sg : Exec sign sign.start (bank (p::raw) 0 0 0) 2 (p,bank raw 0 0 0) := by
    cases p
    · exact .next (q':=1) (congrArg (fun r => Sum.inr ((1 : Fin 3),r)) (put0 _ raw 0 0 0)) (.halt rfl)
    · exact .next (q':=2) (congrArg (fun r => Sum.inr ((2 : Fin 3),r)) (put0 _ raw 0 0 0)) (.halt rfl)
  obtain ⟨t,out,ht,run⟩ := scan_run v p pre l tail
  have pl := exec_seq _ _ (header_run v pre.length a.length src) (exec_seq _ _ (skip_run a inside v pre.length) run)
  have ok : Exec (if p then pipeline true else pipeline false) (if p then pipeline true else pipeline false).start
      (bank raw 0 0 0) ((2*v+4+(2*pre.length+4+(2*a.length+4)))+(3*a.length+2+t))
      (decide (conflict v p pre l),out) := by cases p <;> exact pl
  have all := exec_choose sign (pipeline true) (pipeline false) sg ok
  refine ⟨_,out,?_,all⟩
  simp only [query,List.length_cons,List.length_append,SATBounds.writeNat_length]
  omega

private noncomputable def labels : Encoding Label :=
  let e := (Fintype.equivFin Label).trans (finCongr (show Fintype.card Label = Fintype.card Label-1+1 by
    have := Fintype.card_pos_iff.mpr (⟨Label.sign⟩ : Nonempty Label)
    omega))
  ⟨_,e,e.symm,e.symm_apply_apply⟩

private def headerEncoding := StackParse.readUnaryEncoding.sum (StackParse.readUnaryEncoding.sum StackParse.readUnaryEncoding)
private noncomputable def scanEncoding := StackControl.chooseEncoding
  (Encoding.bool.sum (StackControl.chooseEncoding labels Encoding.unit)) (labels.sum Encoding.unit)
noncomputable def encoding := StackControl.chooseEncoding (Encoding.fin 2)
  (headerEncoding.sum ((Encoding.bool.sum Encoding.bool).sum scanEncoding))

noncomputable def machine := StackProgram.compile program encoding

theorem tape_run (p : Bool) (v : ℕ) (a : Word) (pre : SAT.Clause) (l : SAT.Literal) (tail : Word) :
    let w := query p v pre.length a.length (a ++ (fields pre ++ (SAT.encodeLiteral l ++ tail)))
    ∃ t tape, t ≤ 2000*(w.length+1)^2 ∧ Complexity.runInput (StackCompile.compile machine) t w =
      some (decide (conflict v p pre l),tape) := by
  let w := query p v pre.length a.length (a ++ (fields pre ++ (SAT.encodeLiteral l ++ tail)))
  obtain ⟨u,out,hu,hr⟩ := query_run p v a pre l tail
  change u ≤ 8*(w.length+1) at hu
  have init : (StackMachine.initial machine w).registers = bank w 0 0 0 := by
    funext i; fin_cases i <;> rfl
  have run : StackMachine.runInput machine u w = some (decide (conflict v p pre l),out) := by
    change StackMachine.run machine u ⟨machine.start,(StackMachine.initial machine w).registers⟩ = _
    rw [init]
    exact compile_exec _ hr
  obtain ⟨t,tape,ht,ok,_⟩ := StackCompile.simulate machine u w _ run
  refine ⟨t,tape,ht.trans ?_,ok⟩
  change 2*w.length+2*3+9+u*(4*((3+1)*(w.length+u+1)+1)+13) ≤ 2000*(w.length+1)^2
  calc
    _ ≤ 2*w.length+2*3+9+8*(w.length+1)*(4*((3+1)*(w.length+8*(w.length+1)+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueQueryMachine
