/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCursorStack
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCursorStack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed Boolean stack program reads a bit stream of moves, copies, complements and constants. Each command preserves the source word and takes at most five primitive instructions. -/
import D5.S0.Computability.BinaryMachine.StackPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCursorStack
set_option autoImplicit false

open Complexity StackProgram
open StackMachine (Registers)
inductive OpCode where
  | emit (b : Bool)
  | read (invert : Bool)
  | move (leftward : Bool)
  deriving DecidableEq, Repr, Fintype

structure Cursor where
  left : List Bool
  right : List Bool
  output : List Bool
  deriving DecidableEq, Repr

def Cursor.step (s : Cursor) : OpCode → Cursor
  | .emit b => {s with output := b::s.output}
  | .read f => {s with output := (s.right.headD false != f)::s.output}
  | .move false => match s.right with
    | [] => s
    | b::bs => ⟨b::s.left,bs,s.output⟩
  | .move true => match s.left with
    | [] => s
    | b::bs => ⟨bs,b::s.right,s.output⟩

def select : Bool → Bool → Bool → OpCode
  | false,_,b => .emit b
  | true,false,b => .read b
  | true,true,b => .move b

def bits : OpCode → List Bool
  | .emit b => [false,false,b]
  | .read f => [true,false,f]
  | .move d => [true,true,d]

def execute : List Bool → Cursor → Cursor
  | a::b::v::rest,s => execute rest (s.step (select a b v))
  | _,s => s

def script (ops : List OpCode) := ops.flatMap bits

theorem execute_script (ops : List OpCode) (tail : List Bool) (s : Cursor) :
    execute (script ops++tail) s=execute tail (ops.foldl Cursor.step s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons x xs ih => cases x <;> apply ih

theorem source_preserved (ops : List OpCode) (s : Cursor) :
    let t := ops.foldl Cursor.step s
    t.left.reverse++t.right=s.left.reverse++s.right := by
  have one (q : Cursor) (op : OpCode) :
      (q.step op).left.reverse++(q.step op).right=q.left.reverse++q.right := by
    cases op with
    | emit => rfl
    | read => rfl
    | move d =>
      cases d with
      | false => cases e : q.right <;> simp [Cursor.step,e,List.append_assoc]
      | true => cases e : q.left <;> simp [Cursor.step,e,List.append_assoc]
  induction ops generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih (s.step x)).trans (one s x)

def regs (cmd : List Bool) (s : Cursor) : Registers 6 := fun j =>
  if j=0 then s.right else if j=1 then cmd else if j=3 then s.output else if j=4 then s.left else []

inductive Label where
  | start | second (a : Bool) | third (a b : Bool) | act (op : OpCode)
  | save (leftward b : Bool) | write (b : Bool) | done
  deriving DecidableEq, Fintype

def program : Program 6 Label where
  start := .start
  code
    | .start => .pop 1 .done (.second false) (.second true)
    | .second a => .pop 1 .done (.third a false) (.third a true)
    | .third a b => .pop 1 .done (.act (select a b false)) (.act (select a b true))
    | .act (.emit b) => .push 3 b .start
    | .act (.read inv) => .peek 0 (.write inv) (.write inv) (.write (!inv))
    | .act (.move false) => .pop 0 .start (.save false false) (.save false true)
    | .act (.move true) => .pop 4 .start (.save true false) (.save true true)
    | .save dir b => .push (if dir then 0 else 4) b .start
    | .write b => .push 3 b .start
    | .done => .halt true

private theorem setCmd (s : Cursor) (xs ys : List Bool) :
    StackMachine.set (regs xs s) 1 ys=regs ys s := by funext j; fin_cases j <;> rfl

private theorem decode (a b v : Bool) (xs : List Bool) (s : Cursor) :
    StackProgram.step program .start (regs (a::b::v::xs) s)=.inr (.second a,regs (b::v::xs) s) ∧
    StackProgram.step program (.second a) (regs (b::v::xs) s)=.inr (.third a b,regs (v::xs) s) ∧
    StackProgram.step program (.third a b) (regs (v::xs) s)=.inr (.act (select a b v),regs xs s) := by
  cases a <;> cases b <;> cases v <;>
    simp only [StackProgram.step,program,show ∀ ys, regs ys s 1=ys from fun _ => rfl,
      StackMachine.branch,List.tail_cons,setCmd,and_self]

private def cost (s : Cursor) : OpCode → ℕ
  | .emit _ => 1
  | .read _ => 2
  | .move false => if s.right.isEmpty then 1 else 2
  | .move true => if s.left.isEmpty then 1 else 2

private theorem action (xs : List Bool) (s : Cursor) (op : OpCode) {t result}
    (next : Exec program .start (regs xs (s.step op)) t result) :
    Exec program (.act op) (regs xs s) (t+cost s op) result := by
  have saveOut (q : Cursor) (b : Bool) : StackMachine.set (regs xs q) 3 (b::q.output)=
      regs xs {q with output := b::q.output} := by funext j; fin_cases j <;> rfl
  cases s with
  | mk l r o =>
    cases op with
    | emit b => exact .next (congrArg (fun q => Sum.inr (Label.start,q)) (saveOut ⟨l,r,o⟩ b)) next
    | read inv =>
      apply Exec.next (q':=.write (r.headD false != inv)) (r':=regs xs ⟨l,r,o⟩) ?_
        (.next (p:=program) (q:=.write (r.headD false != inv)) (q':=.start) (congrArg (fun q => Sum.inr (Label.start,q)) (saveOut ⟨l,r,o⟩ (r.headD false != inv))) next)
      cases r with
      | nil => cases inv <;> rfl
      | cons b bs => cases b <;> cases inv <;> rfl
    | move dir =>
      cases dir with
      | false =>
        cases r with
        | nil =>
          apply Exec.next (r':=regs xs ⟨l,[],o⟩) ?_ next
          apply congrArg (fun q => Sum.inr (Label.start,q))
          funext j; fin_cases j <;> rfl
        | cons b bs =>
          apply Exec.next (q':=.save false b) (r':=regs xs ⟨l,bs,o⟩) ?_ (.next ?_ next)
          · cases b <;> apply congrArg (fun q => Sum.inr (_,q)) <;> funext j <;> fin_cases j <;> rfl
          · apply congrArg (fun q => Sum.inr (Label.start,q)); funext j; fin_cases j <;> rfl
      | true =>
        cases l with
        | nil =>
          apply Exec.next (r':=regs xs ⟨[],r,o⟩) ?_ next
          apply congrArg (fun q => Sum.inr (Label.start,q))
          funext j; fin_cases j <;> rfl
        | cons b bs =>
          apply Exec.next (q':=.save true b) (r':=regs xs ⟨bs,r,o⟩) ?_ (.next ?_ next)
          · cases b <;> apply congrArg (fun q => Sum.inr (_,q)) <;> funext j <;> fin_cases j <;> rfl
          · apply congrArg (fun q => Sum.inr (Label.start,q)); funext j; fin_cases j <;> rfl

theorem exec_program (xs : List Bool) (s : Cursor) :
    ∃ t, t≤2*xs.length+2 ∧ Exec program .start (regs xs s) t (true,regs [] (execute xs s)) := by
  induction xs,s using execute.induct with
  | case1 a b v xs s ih =>
    obtain ⟨t,lim,run⟩ := ih
    have d := decode a b v xs s
    have e := Exec.next d.1 (.next d.2.1 (.next d.2.2 (action xs s (select a b v) run)))
    refine ⟨_,?_,e⟩
    have small (op) : cost s op≤2 := by cases op with
      | emit => exact Nat.le_succ _
      | read => exact le_rfl
      | move dir => cases dir <;> simp only [cost] <;> split <;> decide
    have := small (select a b v)
    simp only [List.length_cons]
    omega
  | case2 xs s short =>
    cases xs with
    | nil =>
      refine ⟨2,by decide,.next (q':=.done) (r':=regs [] s) ?_ (.halt rfl)⟩
      exact congrArg (fun q => Sum.inr (Label.done,q)) (setCmd s [] [])
    | cons a xs =>
      cases xs with
      | nil =>
        refine ⟨3,by change 3≤4; decide,.next (q':=.second a) (r':=regs [] s) ?_ (.next (q':=.done) (r':=regs [] s) ?_ (.halt rfl))⟩
        · cases a <;> exact congrArg (fun q => Sum.inr (_,q)) (setCmd s _ [])
        · exact congrArg (fun q => Sum.inr (_,q)) (setCmd s [] [])
      | cons b xs =>
        cases xs with
        | nil =>
          refine ⟨4,by change 4≤6; decide,.next (q':=.second a) (r':=regs [b] s) ?_ (.next (q':=.third a b) (r':=regs [] s) ?_
            (.next (q':=.done) (r':=regs [] s) ?_ (.halt rfl)))⟩
          · cases a <;> exact congrArg (fun q => Sum.inr (_,q)) (setCmd s _ [b])
          · cases b <;> exact congrArg (fun q => Sum.inr (_,q)) (setCmd s _ [])
          · exact congrArg (fun q => Sum.inr (_,q)) (setCmd s [] [])
        | cons v xs => exact (short a b v xs rfl).elim


end D5.S3.Geometry.AngularReadouts.KleinOctantCursorStack
