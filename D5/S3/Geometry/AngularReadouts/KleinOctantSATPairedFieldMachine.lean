/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedFieldMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedFieldMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A three-stack field comparison reads a unary vertex index and restores its target exactly, in time linear in the consumed field even when the target is much larger. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedRowCheck

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFieldMachine
open Complexity StackProgram
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers set)
set_option autoImplicit false

def state (input : Word) (target saved : ℕ) : Registers 2 := ![input,unary target,unary saved]

private def scan : Program 2 (Fin 7) where
  start := 0
  code i := match i with
    | 0 => .pop 0 6 3 1
    | 1 => .pop 1 4 2 2
    | 2 => .push 2 true 0
    | 3 => .peek 1 5 6 6
    | 4 => .pop 0 6 6 4
    | 5 => .halt true
    | _ => .halt false

private theorem set_input (w t : Word) (q s : ℕ) : set (state w q s) 0 t=state t q s := by
  funext j; fin_cases j <;> rfl
private theorem set_target (w : Word) (q s q' : ℕ) : set (state w q s) 1 (unary q')=state w q' s := by
  funext j; fin_cases j <;> rfl
private theorem set_saved (w : Word) (q s s' : ℕ) : set (state w q s) 2 (unary s')=state w q s' := by
  funext j; fin_cases j <;> rfl

private theorem drain (x s : ℕ) (tail : Word) :
    Exec scan 4 (state (SAT.writeNat x++tail) 0 s) (x+2) (false,state tail 0 s) := by
  induction x with
  | zero =>
    exact .next (congrArg (fun r => Sum.inr ((6 : Fin 7),r)) (set_input ..)) (.halt rfl)
  | succ x ih =>
    exact .next (congrArg (fun r => Sum.inr ((4 : Fin 7),r)) (set_input ..)) ih

private theorem scan_run (x q s : ℕ) (tail : Word) :
    Exec scan 0 (state (SAT.writeNat x++tail) q s) (x+2*min x q+3)
      (decide (x=q),state tail (q-x) (s+min x q)) := by
  induction x generalizing q s with
  | zero =>
    simp only [Nat.zero_min,Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Nat.add_zero]
    have pop : step scan 0 (state (SAT.writeNat 0++tail) q s)=.inr (3,state tail q s) :=
      congrArg (fun r => Sum.inr ((3 : Fin 7),r)) (set_input ..)
    cases q with
    | zero => exact .next pop (.next rfl (.halt rfl))
    | succ q => exact .next pop (.next rfl (.halt rfl))
  | succ x ih =>
    let w := SAT.writeNat x++tail
    have pop : step scan 0 (state (SAT.writeNat (x+1)++tail) q s)=.inr (1,state w q s) :=
      congrArg (fun r => Sum.inr ((1 : Fin 7),r)) (set_input ..)
    cases q with
    | zero =>
      have empty : step scan 1 (state w 0 s)=.inr (4,state w 0 s) :=
        congrArg (fun r => Sum.inr ((4 : Fin 7),r)) (set_target w 0 s 0)
      have done' := Exec.next pop (Exec.next empty (drain x s tail))
      simpa using done'
    | succ q =>
      have dec : step scan 1 (state w (q+1) s)=.inr (2,state w q s) :=
        congrArg (fun r => Sum.inr ((2 : Fin 7),r)) (set_target w (q+1) s q)
      have inc : step scan 2 (state w q s)=.inr (0,state w q (s+1)) :=
        congrArg (fun r => Sum.inr ((0 : Fin 7),r)) (set_saved w q s (s+1))
      have done' := Exec.next pop (Exec.next dec (Exec.next inc (ih q (s+1))))
      simpa only [Nat.succ_min_succ,Nat.succ_sub_succ_eq_sub,Nat.succ_inj,
        show s+(min x q+1)=s+1+min x q by omega,
        show (x+1)+2*(min x q+1)+3=x+2*min x q+3+1+1+1 by omega] using done'

private def restore (b : Bool) := seq (StackWords.transfer (k:=2) 2 1) (stop 2 b)
def field := StackControl.choose scan (restore true) (restore false)
def encoding := StackControl.chooseEncoding (Encoding.fin 6) ((Encoding.fin 3).sum Encoding.unit)

private theorem restore_run (q s : ℕ) (w : Word) (b : Bool) :
    Exec (restore b) (restore b).start (state w q s) (2*s+2+1) (b,state w (s+q) 0) := by
  have move := StackWords.exec_transfer (k:=2) 2 1 (by decide) (state w q s)
  have eq : set (set (state w q s) 2 []) 1 (((state w q s) 2).reverse++state w q s 1)=state w (s+q) 0 := by
    change set (set (state w q s) 2 (unary 0)) 1 ((List.replicate s true).reverse++List.replicate q true)=_
    rw [set_saved,List.reverse_replicate,← List.replicate_add]
    exact set_target ..
  rw [eq,show (state w q s 2).length=s from List.length_replicate] at move
  exact exec_seq _ _ move (exec_stop 2 b _)

/-- The returned Boolean tests equality. In both cases the next field and the target are ready to reuse. -/
theorem field_run (x q : ℕ) (tail : Word) :
    Exec field field.start (state (SAT.writeNat x++tail) q 0) (x+4*min x q+6)
      (decide (x=q),state tail q 0) := by
  have first := scan_run x q 0 tail
  rw [Nat.zero_add] at first
  have last := restore_run (q-x) (min x q) tail (decide (x=q))
  have recover : min x q+(q-x)=q := by omega
  rw [recover] at last
  have branch : (if decide (x=q) then restore true else restore false)=restore (decide (x=q)) := by
    cases decide (x=q) <;> rfl
  have run := StackControl.exec_choose scan (restore true) (restore false) first (branch ▸ last)
  rw [show x+2*min x q+3+(2*min x q+2+1)=x+4*min x q+6 by omega] at run
  exact run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedFieldMachine
