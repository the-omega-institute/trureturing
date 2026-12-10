/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueOrdinalInput
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueOrdinalInput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parse only the sign, source variable name and global occurrence ordinal. Save the first two fields in reverse, and start the directory writer on a separate copy of the original source. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRecordReader

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueOrdinalInput
open Complexity StackProgram KleinOctantSATFirstTrueRecordReader
open KleinOctantSATClauseConflictGraph (Occ positions)
open KleinOctantSATClauseFreeVariables (Var)
open KleinOctantSATFirstTrueAddressSweep (directory)
open StackMachine (Registers set)
set_option autoImplicit false

def variableField (b : Bool) (v : ℕ) := b :: SAT.writeNat v
def packet (b : Bool) (v i : ℕ) (src : Word) := variableField b v ++ (SAT.writeNat i ++ src)

private def bit : Program 2 (Fin 5) where
  start := 0
  code q := if q=0 then .pop 0 4 1 2 else if q=1 then .push 1 false 3
    else if q=2 then .push 1 true 3 else .halt (decide (q=3))

private theorem bit_run (b : Bool) (w : Word) : Exec bit 0 (bank (b::w) [] 0) 3 (true,bank w [b] 0) := by
  cases b
  · exact .next (congrArg (fun r => Sum.inr ((1 : Fin 5),r)) (put0 ..))
      (.next (congrArg (fun r => Sum.inr ((3 : Fin 5),r)) (put1 ..)) (.halt rfl))
  · exact .next (congrArg (fun r => Sum.inr ((2 : Fin 5),r)) (put0 ..))
      (.next (congrArg (fun r => Sum.inr ((3 : Fin 5),r)) (put1 ..)) (.halt rfl))

private def header := seq bit (seq (field true) (StackParse.readUnary (k:=2) 0 2))
private theorem parse (b : Bool) (v i : ℕ) (src : Word) : Exec header header.start
    (bank (packet b v i src) [] 0) (3+(2*v+3+(2*i+4))) (true,bank src (variableField b v).reverse i) := by
  let tail := SAT.writeNat i ++ src
  let buf := (SAT.writeNat v).reverse ++ [b]
  have read := StackParse.exec_readUnary_encoded (k:=2) 0 2 (by decide) i src (bank tail buf 0) rfl
  change Exec _ _ _ (0+2*i+4) (true,set (set (bank tail buf 0) 0 src) 2 (KleinOctantSATAxisCycleWriter.unary i)) at read
  rw [put0,put2] at read
  have all := exec_seq _ _ (bit_run b (SAT.writeNat v ++ tail)) (exec_seq _ _ (copy_run v tail [b] 0) read)
  change Exec (seq bit _) (.inl 0) _ _ _
  simpa only [packet,variableField,List.cons_append,List.append_assoc,List.reverse_cons,buf,tail,Nat.zero_add] using all

def headerSlot (j : Fin 3) : Fin 13 := ⟨j.val,by omega⟩
def workSlot (j : Fin 9) : Fin 13 := ⟨4+j.val,by omega⟩
def selectSlot : Fin 3 → Fin 13 := ![4,1,2]
def initial (w : Word) : Registers 12 := fun j => if j=0 then w else []
def prepare := seq (StackFrame.lift headerSlot header)
  (seq (StackWords.copy (k:=12) 0 4 3) (StackFrame.lift workSlot KleinOctantSATFirstTrueAddressMachine.program))
def encoding := ((Encoding.fin 4).sum ((Encoding.fin 4).sum StackParse.readUnaryEncoding)).sum
  (StackWords.copyMapEncoding.sum KleinOctantSATFirstTrueAddressMachine.encoding)

private theorem directory_exec (f : SAT.CNF) : let L := (SAT.encode f).length
    ∃ u out, u ≤ 185*(L+1)^2 ∧ (directory f).length ≤ L+185*(L+1)^2 ∧
      Exec KleinOctantSATFirstTrueAddressMachine.program KleinOctantSATFirstTrueAddressMachine.program.start
        (KleinOctantSATFirstTrueAddressFields.state (SAT.encode f) [] 0 0 0 0 0) u (true,out) ∧ out 0=directory f := by
  let w := SAT.encode f
  obtain ⟨t,out,ht,run,ho⟩ := KleinOctantSATFirstTrueAddressMachine.stack_run f
  have len := StackMachine.runInput_length_le _ t w (true,out) run 0
  change (out 0).length ≤ w.length+t at len
  rw [ho] at len
  let p := KleinOctantSATFirstTrueAddressMachine.program
  let e := KleinOctantSATFirstTrueAddressMachine.encoding
  let r := KleinOctantSATFirstTrueAddressFields.state w [] 0 0 0 0 0
  have init : (StackMachine.initial (compile p e) w).registers = r := by
    funext j; fin_cases j <;> rfl
  change StackMachine.run (compile p e) t ⟨e.encode p.start,(StackMachine.initial (compile p e) w).registers⟩ = _ at run
  rw [init,compile_run] at run
  obtain ⟨u,hu,ex⟩ := run_exists_exec p t p.start r _ run
  exact ⟨u,out,hu.trans ht,len.trans (Nat.add_le_add_left ht _),ex,ho⟩

theorem prepare_run (f : SAT.CNF) (b : Bool) (v i : ℕ) :
    let w := SAT.encode f
    let L := w.length
    ∃ t mid, t ≤ 2*v+2*i+5*L+16+185*(L+1)^2 ∧ (directory f).length ≤ L+185*(L+1)^2 ∧
      Exec prepare prepare.start (initial (packet b v i w)) t (true,mid) ∧ mid 0=w ∧ mid 3=[] ∧
      StackFrame.pull selectSlot mid=bank (directory f) (variableField b v).reverse i := by
  let w := SAT.encode f
  let s := initial (packet b v i w)
  have init : StackFrame.pull headerSlot s = bank (packet b v i w) [] 0 := by funext j; fin_cases j <;> rfl
  obtain ⟨h,ex,hp,hf⟩ := StackFrame.exec_lift headerSlot (by decide +revert) _ (parse b v i w) s init
  have at0 : h 0=w := congrFun hp 0
  have at1 : h 1=(variableField b v).reverse := congrFun hp 1
  have at2 : h 2=KleinOctantSATAxisCycleWriter.unary i := congrFun hp 2
  have empty (j : Fin 13) (hj : 3 ≤ j.val) : h j=[] := by
    rw [hf j (by intro a eq; have := congrArg Fin.val eq; change j.val=a.val at this; omega)]
    change (if j=0 then _ else []) = []
    simp [show j≠0 by intro eq; subst j; contradiction]
  have cp := StackWords.exec_copy (k:=12) 0 4 3 (by decide) (by decide) (by decide) h (empty 3 (by decide))
  let saved := set h 4 w
  rw [at0,empty 4 (by decide),List.length_nil,Nat.zero_add] at cp
  have work : StackFrame.pull workSlot saved=KleinOctantSATFirstTrueAddressFields.state w [] 0 0 0 0 0 := by
    funext j
    fin_cases j <;> first | rfl | exact empty _ (by decide)
  obtain ⟨u,out,hu,hl,run,ho⟩ := directory_exec f
  obtain ⟨mid,wr,wp,wf⟩ := StackFrame.exec_lift workSlot (by decide +revert) _ run saved work
  have keep (j : Fin 13) (lt : j.val<4) : mid j=h j := by
    rw [wf j (by intro a eq; have := congrArg Fin.val eq; change j.val=4+a.val at this; omega)]
    change set h 4 w j=h j
    simp [StackMachine.set,show j≠4 by intro eq; subst j; contradiction]
  have pull : StackFrame.pull selectSlot mid=bank (directory f) (variableField b v).reverse i := by
    funext j; fin_cases j
    · exact (congrFun wp 0).trans ho
    · exact (keep 1 (by decide)).trans at1
    · exact (keep 2 (by decide)).trans at2
  refine ⟨_,mid,?_,hl,exec_seq _ _ ex (exec_seq _ _ cp wr),(keep 0 (by decide)).trans at0,
    (keep 3 (by decide)).trans (empty 3 (by decide)),pull⟩
  dsimp only [w]
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueOrdinalInput
