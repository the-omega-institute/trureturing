/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantLiteralListGuard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantLiteralListGuard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two nested, counted stack loops validate the exact upstream SAT file grammar on arbitrary words. The three-stack scan charges linear time, including malformed and trailing data. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantListScanner

namespace D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListGuard
set_option autoImplicit false
open Complexity StackProgram KleinOctantListScanner
open StackMachine (Registers set)

def state (xs : Word) (rows lits : ℕ) : Registers 2 := fun j =>
  if j=0 then xs else List.replicate (if j=1 then rows else lits) true

private theorem set0 (xs : Word) (r l : ℕ) (w : Word) : set (state xs r l) 0 w=state w r l := by
  funext j; fin_cases j <;> rfl
private theorem set1 (xs : Word) (r l v : ℕ) : set (state xs r l) 1 (List.replicate v true)=state xs v l := by
  funext j; fin_cases j <;> rfl
private theorem set2 (xs : Word) (r l v : ℕ) : set (state xs r l) 2 (List.replicate v true)=state xs r v := by
  funext j; fin_cases j <;> rfl

def clause := listProgram 2 literal
def formula := listProgram 1 clause

theorem clause_run (r : ℕ) (xs : Word) :
    Scans clause (state xs r 0) (SAT.readClause xs) (fun ys => state ys r 0) (10*xs.length+4) := by
  apply list_run SAT.readLiteral literal 2 (fun l ys => state ys r l) (fun _ _ => rfl) (fun _ _ _ => set2 ..)
  · intro l ys
    exact literal_run (fun w => state w r l) (fun _ => rfl) (fun _ => set0 ..) ys
  · decide
  · intro; rfl
  · exact fun _ _ => set0 ..

theorem formula_run (xs : Word) :
    Scans formula (state xs 0 0) (SAT.readCNF xs) (fun ys => state ys 0 0) (10*xs.length+4) := by
  apply list_run SAT.readClause clause 1 (fun r ys => state ys r 0) (fun _ _ => rfl) (fun _ _ _ => set1 ..)
  · exact clause_run
  · decide
  · intro; rfl
  · exact fun _ _ => set0 ..

private def eof : Program 2 (Fin 3) where
  start := 0
  code i := if i=0 then .peek 0 1 2 2 else .halt (decide (i=1))

private theorem eof_run (xs : Word) : Exec eof eof.start (state xs 0 0) 2 (xs.isEmpty,state xs 0 0) := by
  cases xs with
  | nil => exact .next (q':=1) rfl (.halt rfl)
  | cons b xs => cases b <;> exact .next (q':=2) rfl (.halt rfl)

def validator := seq formula eof

def encoding := (StackParse.readUnaryEncoding.sum (Encoding.bool.sum
  (StackParse.readUnaryEncoding.sum (Encoding.bool.sum (Encoding.fin 3))))).sum (Encoding.fin 2)

theorem exec_validate (xs : Word) : ∃ t regs, t≤10*xs.length+6 ∧
    Exec validator validator.start (state xs 0 0) t ((SAT.decode xs).isSome,regs) := by
  obtain ⟨t,⟨b,regs⟩,lim,run,ok⟩ := formula_run xs
  cases h : SAT.readCNF xs with
  | none =>
    rw [h] at ok lim
    change b=false at ok
    subst b
    refine ⟨t,regs,?_,?_⟩
    · change t+10*0≤_ at lim; omega
    · simp only [SAT.decode,h,Option.isSome_none]
      exact exec_seq_failure _ eof run
  | some p =>
    obtain ⟨f,ys⟩ := p
    rw [h] at lim ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
    have e := exec_seq _ _ run (eof_run ys)
    refine ⟨t+2,state ys 0 0,?_,?_⟩
    · change t+10*ys.length≤_ at lim; omega
    · cases ys <;> simp only [SAT.decode,h] <;> exact e

def machine := StackProgram.compile validator encoding

theorem run_validator (xs : Word) : ∃ t regs, t≤10*xs.length+6 ∧
    StackMachine.runInput machine t xs=some ((SAT.decode xs).isSome,regs) := by
  obtain ⟨t,r,lim,run⟩ := exec_validate xs
  refine ⟨t,r,lim,?_⟩
  have start : (StackMachine.initial machine xs).registers=state xs 0 0 := by funext j; fin_cases j <;> rfl
  unfold StackMachine.runInput
  change StackMachine.run machine t ⟨machine.start,(StackMachine.initial machine xs).registers⟩=_
  rw [start]
  exact compile_exec _ run


end D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListGuard
