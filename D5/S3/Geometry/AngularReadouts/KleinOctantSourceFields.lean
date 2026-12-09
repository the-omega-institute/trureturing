/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSourceFields
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSourceFields
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-stack scan splits the two unary source dimensions from the literal occurrence bits. Both projections are polynomial-time binary transducers on arbitrary words. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryFrame
import D5.S0.Computability.BinaryMachine.StackCompile
import D5.S0.Computability.BinaryMachine.StackParse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.EquivFin

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSourceFields
set_option autoImplicit false
open Complexity StackProgram
open StackMachine (Registers)

/-- Stop immediately after the second zero, or at the end of the word. -/
def cut (second : Bool) : Word → Word × Word
  | [] => ([],[])
  | true::xs => let p := cut second xs; (true::p.1,p.2)
  | false::xs => if second then ([false],xs) else
      let p := cut true xs; (false::p.1,p.2)

theorem cut_join (xs : Word) (b : Bool) : (cut b xs).1++(cut b xs).2=xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => cases x <;> cases b <;> simp [cut,ih]

private theorem cut_ones (k : ℕ) (s : Bool) (xs : Word) :
    cut s (List.replicate k true++xs)=(List.replicate k true++(cut s xs).1,(cut s xs).2) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,cut,ih]

theorem cut_encoded (c n : ℕ) (data : Word) :
    cut false (SAT.writeNat c++(SAT.writeNat n++data))=(SAT.writeNat c++SAT.writeNat n,data) := by
  simp only [StackParse.writeNat_eq,List.append_assoc,List.singleton_append,cut_ones,cut,
    Bool.false_eq_true,ite_false,ite_true]

def project (header : Bool) (xs : Word) := if header then (cut false xs).1 else (cut false xs).2

inductive Label where
  | scan (second : Bool) | save (second bit : Bool) | last | done
  deriving DecidableEq, Fintype

def scan : Program 1 Label where
  start := .scan false
  code
    | .scan phase => .pop 0 .done (if phase then .last else .save true false) (.save phase true)
    | .save phase x => .push 1 x (.scan phase)
    | .last => .push 1 false .done
    | .done => .halt true

def regs (xs saved : Word) : Registers 1 := fun j => if j=0 then xs else saved

private theorem popReg (x : Bool) (xs saved : Word) :
    StackMachine.set (regs (x::xs) saved) 0 xs=regs xs saved := by funext j; fin_cases j <;> rfl
private theorem pushReg (xs saved : Word) (b : Bool) :
    StackMachine.set (regs xs saved) 1 (b::saved)=regs xs (b::saved) := by funext j; fin_cases j <;> rfl

private theorem read_step (phase : Bool) (x : Bool) (xs saved : Word) :
    StackProgram.step scan (.scan phase) (regs (x::xs) saved)=
      .inr ((if x then .save phase true else if phase then .last else .save true false),regs xs saved) := by
  cases phase <;> cases x <;> exact congrArg (fun r => Sum.inr (_,r)) (popReg _ _ _)

theorem scan_exec (xs saved : Word) (phase : Bool) : ∃ t, t≤2*xs.length+2 ∧
    Exec scan (.scan phase) (regs xs saved) t
      (true,regs (cut phase xs).2 ((cut phase xs).1.reverse++saved)) := by
  induction xs generalizing phase saved with
  | nil =>
    refine ⟨2,by decide,.next (q':=.done) (r':=regs [] saved) ?_ (.halt rfl)⟩
    change Sum.inr (_,StackMachine.set (regs [] saved) 0 [])=_
    congr 2
    funext j; fin_cases j <;> rfl
  | cons x xs ih =>
    cases x with
    | true =>
      obtain ⟨t,lim,run⟩ := ih (true::saved) phase
      refine ⟨t+1+1,by simp; omega,.next (read_step phase true xs saved) (.next (q':=.scan phase) (r':=regs xs (true::saved)) ?_ ?_)⟩
      · exact congrArg (fun r => Sum.inr (_,r)) (pushReg xs saved true)
      · simpa [cut] using run
    | false =>
      cases phase with
      | true =>
        refine ⟨3,by simp; omega,.next (read_step true false xs saved) (.next (q':=.done) (r':=regs xs (false::saved)) ?_ (.halt rfl))⟩
        exact congrArg (fun r => Sum.inr (_,r)) (pushReg xs saved false)
      | false =>
        obtain ⟨t,lim,run⟩ := ih (false::saved) true
        refine ⟨t+1+1,by simp; omega,.next (read_step false false xs saved) (.next (q':=.scan true) (r':=regs xs (false::saved)) ?_ ?_)⟩
        · exact congrArg (fun r => Sum.inr (_,r)) (pushReg xs saved false)
        · simpa [cut] using run

private def finish := seq (StackWords.clear (k:=1) 0) (StackWords.transfer 1 0)
private noncomputable def encoding : Encoding Label :=
  let eq := Fintype.equivFinOfCardEq (α:=Label) (show Fintype.card Label=7+1 by decide)
  ⟨7,eq,eq.symm,eq.symm_apply_apply⟩

noncomputable def machine (header : Bool) : StackMachine.Machine :=
  if header then compile (seq scan finish) (encoding.sum (Encoding.bool.sum (Encoding.fin 3)))
  else compile scan encoding

theorem run_stack (header : Bool) (xs : Word) : ∃ t out, t≤4*xs.length+6 ∧
    StackMachine.runInput (machine header) t xs=some (true,out) ∧ out 0=project header xs := by
  obtain ⟨t,lim,h⟩ := scan_exec xs [] false
  simp only [List.append_nil] at h
  cases header with
  | false => exact ⟨t,_,by omega,compile_exec _ h,rfl⟩
  | true =>
    let p := (cut false xs).1
    let d := (cut false xs).2
    let r := regs d p.reverse
    have clear := StackWords.exec_clear (k:=1) 0 r
    let mid := StackMachine.set r 0 []
    have reverse := StackWords.exec_transfer (k:=1) 1 0 (by decide) mid
    have done := exec_seq _ _ h (exec_seq _ _ clear reverse)
    refine ⟨_,_,?_,compile_exec _ done,?_⟩
    · change t+(d.length+2+(2*p.reverse.length+2))≤_
      rw [List.length_reverse]
      have len := congrArg List.length (cut_join xs false)
      change (p++d).length=xs.length at len
      rw [List.length_append] at len
      omega
    · change (p.reverse.reverse++[])=p
      simp

theorem polytime (header : Bool) : PolyTime (project header) := by
  apply StackCompile.polyTime_of_stack (machine header) (fun n => 4*n+6) _ (run_stack header)
  exact ⟨6,1,by intro n; simp [powerBound_eq]; omega⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSourceFields
