/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRouteEmitter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRouteEmitter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed three-stack instruction graph emits constant and indexed cursor commands one binary digit at a time. A query takes exactly ten steps per unit of its address plus six steps and restores the unary counter. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCursorRouting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRouteEmitter
set_option autoImplicit false
open Complexity StackProgram KleinOctantCursorStack KleinOctantCursorRouting
open KleinOctantPermissionWires KleinOctantBinaryCNF
open StackMachine (Registers)

inductive Piece where
  | literal (b : Bool) | move (back : Bool) | read
  deriving DecidableEq, Fintype
inductive Label where
  | count (back : Bool) | save (back bit : Bool)
  | first (p : Piece) | second (p : Piece) | third (p : Piece) | done
  deriving DecidableEq, Fintype

def opcode (invert : Bool) : Piece → OpCode
  | .literal b => .emit b
  | .move d => .move d
  | .read => .read invert

private def next : Piece → Label
  | .literal _ => .done
  | .move d => .count d
  | .read => .count true

def emitter (invert : Bool) : Program 2 Label where
  start := .count false
  code
    | .count d => .pop (if d then 1 else 0) (if d then .done else .first .read) (.save d false) (.save d true)
    | .save d b => .push (if d then 0 else 1) b (.first (.move d))
    | .first p => .push 2 (match p with | .literal _ => false | _ => true) (.second p)
    | .second p => .push 2 (match p with | .move _ => true | _ => false) (.third p)
    | .third p => .push 2 (match p with | .literal b | .move b => b | .read => invert) (next p)
    | .done => .halt true

def regs (addr scratch out : Word) : Registers 2 := fun j => if j=0 then addr else if j=1 then scratch else out

private theorem set0 (a s out v : Word) : StackMachine.set (regs a s out) 0 v=regs v s out := by
  funext j; fin_cases j <;> rfl
private theorem set1 (a s out v : Word) : StackMachine.set (regs a s out) 1 v=regs a v out := by
  funext j; fin_cases j <;> rfl
private theorem set2 (a s out v : Word) : StackMachine.set (regs a s out) 2 v=regs a s v := by
  funext j; fin_cases j <;> rfl

private theorem triple {v : Bool} {dest : Bool × Registers 2} {t : ℕ} (p : Piece) (a s o : Word)
    (h : Exec (emitter v) (next p) (regs a s ((bits (opcode v p)).reverse++o)) t dest) :
    Exec (emitter v) (.first p) (regs a s o) (t+3) dest := by
  let x := match p with | .literal _ => false | _ => true
  let y := match p with | .move _ => true | _ => false
  refine .next (q':=.second p) (r':=regs a s (x::o)) ?_
    (.next (q':=.third p) (r':=regs a s (y::x::o)) ?_ (.next ?_ h))
  all_goals cases p <;> exact congrArg (fun r => Sum.inr (_,r)) (set2 _ _ _ _)

private theorem returning (v : Bool) (s a o : Word) :
    Exec (emitter v) (.count true) (regs a s o) (5*s.length+2)
      (true,regs (s.reverse++a) [] ((script (List.replicate s.length (.move true))).reverse++o)) := by
  induction s generalizing a o with
  | nil =>
    refine .next (q':=.done) (r':=regs a [] o) ?_ (.halt rfl)
    exact congrArg (fun r => Sum.inr (_,r)) (set1 a [] o [])
  | cons x xs ih =>
    have h := ih (x::a) ((bits (.move true)).reverse++o)
    have h' := triple (.move true) (x::a) xs o h
    have save : StackProgram.step (emitter v) (.save true x) (regs a xs o)=.inr (.first (.move true),regs (x::a) xs o) :=
      congrArg (fun r => Sum.inr (_,r)) (set0 _ _ _ _)
    have pop : StackProgram.step (emitter v) (.count true) (regs a (x::xs) o)=.inr (.save true x,regs a xs o) := by
      cases x <;> exact congrArg (fun r => Sum.inr (_,r)) (set1 _ _ _ _)
    simpa [script,List.replicate_succ,Nat.mul_add,Nat.add_assoc,List.append_assoc] using Exec.next pop (Exec.next save h')

private theorem outward (v : Bool) (a s o : Word) :
    Exec (emitter v) (.count false) (regs a s o) (10*a.length+5*s.length+6)
      (true,regs (s.reverse++a) [] ((script (List.replicate a.length (.move false) ++
        (.read v :: List.replicate (a.length+s.length) (.move true)))).reverse++o)) := by
  induction a generalizing s o with
  | nil =>
    have h := returning v s [] ((bits (.read v)).reverse++o)
    have h' := triple .read [] s o h
    have pop : StackProgram.step (emitter v) (.count false) (regs [] s o)=.inr (.first .read,regs [] s o) :=
      congrArg (fun r => Sum.inr (_,r)) (set0 [] s o [])
    simpa [script,List.append_assoc,Nat.add_assoc] using Exec.next pop h'
  | cons x xs ih =>
    have h := ih (x::s) ((bits (.move false)).reverse++o)
    have h' := triple (.move false) xs (x::s) o h
    have save : StackProgram.step (emitter v) (.save false x) (regs xs s o)=.inr (.first (.move false),regs xs (x::s) o) :=
      congrArg (fun r => Sum.inr (_,r)) (set1 _ _ _ _)
    have pop : StackProgram.step (emitter v) (.count false) (regs (x::xs) s o)=.inr (.save false x,regs xs s o) := by
      cases x <;> exact congrArg (fun r => Sum.inr (_,r)) (set0 _ _ _ _)
    have size : (xs.length+1)+s.length=xs.length+(s.length+1) := by omega
    have time : 10*(xs.length+1)+5*s.length+6=(10*xs.length+5*(s.length+1)+6)+3+1+1 := by omega
    simpa only [List.length_cons,time,size,List.replicate_succ,List.cons_append,script,List.flatMap_cons,
      List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using Exec.next pop (Exec.next save h')

theorem emit_seek (v : Bool) (addr out : Word) : Exec (emitter v) (.count false) (regs addr [] out)
    (10*addr.length+6) (true,regs addr [] ((script (seek addr.length v)).reverse++out)) := by
  simpa [seek] using outward v addr [] out

theorem emit_literal (b v : Bool) (addr out : Word) : Exec (emitter v) (.first (.literal b)) (regs addr [] out)
    4 (true,regs addr [] ((bits (.emit b)).reverse++out)) := triple (.literal b) addr [] out (.halt rfl)

/-- A constant wire needs no address counter. A varying wire uses its row-major source address. -/
def offset {c n : ℕ} (w : Wire c n) : Option ℕ :=
  if w.low=w.high then none else w.address.map (fun x => (index x).val)

private theorem route_eq {c n : ℕ} (w : Wire c n) : route w=
    match offset w with | none => [.emit w.low] | some z => seek z w.low := by
  unfold offset route
  split
  · rfl
  · cases w.address <;> rfl

def entry (z : Option ℕ) (low : Bool) : Label := if z.isSome then .count false else .first (.literal low)
def cost (z : Option ℕ) : ℕ := z.elim 4 (fun k => 10*k+6)

/-- Once the selected address is present, literal and queried wires both append the exact
binary command word used by the geometric schedule and leave the counter intact. -/
theorem emit_wire {c n : ℕ} (w : Wire c n) (out : Word) :
    let z := offset w
    let addr := List.replicate (z.getD 0) true
    Exec (emitter w.low) (entry z w.low) (regs addr [] out) (cost z)
      (true,regs addr [] ((script (route w)).reverse++out)) := by
  dsimp only
  rw [route_eq]
  cases hz : offset w with
  | none => simpa [script,cost,entry] using emit_literal w.low w.low [] out
  | some k =>
    simpa [entry,cost] using emit_seek w.low (List.replicate k true) out


end D5.S3.Geometry.AngularReadouts.KleinOctantRouteEmitter
