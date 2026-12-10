/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueAddressFields
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueAddressFields
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read unary fields and emit the column and clause body offset for each occurrence. Stack 3 holds the row offset, 4 the column and 5 the number of consumed literal bits in this row. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCycleWriter
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceAddress

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressFields
open Complexity StackProgram
open KleinOctantSATAxisCycleWriter (unary field field_run)
open StackMachine (Registers set)
set_option autoImplicit false

def state (w out : Word) (base col used left rows : ℕ) : Registers 8 :=
  ![w,out,[],unary base,unary col,unary used,unary left,unary rows,[]]

/-- A header accumulates its unary ticks in both the offset and the loop counter. -/
def header (counter : Fin 9) : Program 8 (Fin 6) where
  start := 0
  code q := if q=0 then .pop 0 5 3 1 else if q=1 then .push counter true 2
    else if q=2 then .push 3 true 0 else if q=3 then .push 3 true 4 else .halt (decide (q=4))

private theorem header_frame (counter : Fin 9) (mk : Word → ℕ → ℕ → Registers 8)
    (get : ∀ w b c, mk w b c 0 = w)
    (popInput : ∀ x w b c, set (mk (x::w) b c) 0 w = mk w b c)
    (bump : ∀ w b c, set (mk w b c) 3 (true::(mk w b c 3)) = mk w (b+1) c)
    (count : ∀ w b c, set (mk w b c) counter (true::(mk w b c counter)) = mk w b (c+1))
    (n b c : ℕ) (w : Word) : Exec (header counter) 0 (mk (SAT.writeNat n ++ w) b c) (3*n+3)
      (true,mk w (b+n+1) (c+n)) := by
  induction n generalizing b c with
  | zero =>
    have st : StackProgram.step (header counter) 0 (mk (false::w) b c) = .inr (3,mk w b c) := by
      simp [StackProgram.step,header,get,popInput,StackMachine.branch]
    exact .next st (.next (congrArg (fun r => Sum.inr ((4 : Fin 6),r)) (bump w b c)) (.halt rfl))
  | succ n ih =>
    let rest := SAT.writeNat n ++ w
    have st : StackProgram.step (header counter) 0 (mk (true::rest) b c) = .inr (1,mk rest b c) := by
      simp [StackProgram.step,header,get,popInput,StackMachine.branch]
    have put : StackProgram.step (header counter) 1 (mk rest b c) = .inr (2,mk rest b (c+1)) :=
      congrArg (fun r => Sum.inr (_,r)) (count rest b c)
    have off : StackProgram.step (header counter) 2 (mk rest b (c+1)) = .inr (0,mk rest (b+1) (c+1)) :=
      congrArg (fun r => Sum.inr (_,r)) (bump rest b (c+1))
    simpa only [rest,SAT.writeNat,List.cons_append,Nat.succ_add,Nat.add_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_zero] using
      Exec.next st (.next put (.next off (ih (b+1) (c+1))))

theorem clause_header (n b rows : ℕ) (w out : Word) : Exec (header 6) 0
    (state (SAT.writeNat n ++ w) out b 0 0 0 rows) (3*n+3) (true,state w out (b+n+1) 0 0 n rows) := by
  simpa only [Nat.zero_add] using header_frame 6 (fun s u c => state s out u 0 0 c rows) (fun _ _ _ => rfl)
    (by intros; funext j; fin_cases j <;> rfl) (by intros; funext j; fin_cases j <;> rfl)
    (by intros; funext j; fin_cases j <;> rfl) n b 0 w

theorem formula_header (n : ℕ) (w : Word) : Exec (header 7) 0
    (state (SAT.writeNat n ++ w) [] 0 0 0 0 0) (3*n+3) (true,state w [] (n+1) 0 0 0 n) := by
  simpa only [Nat.zero_add] using header_frame 7 (fun s u c => state s [] u 0 0 0 c) (fun _ _ _ => rfl)
    (by intros; funext j; fin_cases j <;> rfl) (by intros; funext j; fin_cases j <;> rfl)
    (by intros; funext j; fin_cases j <;> rfl) n 0 0 w

/-- Charge both the sign and the complete unary variable name to the physical cursor. -/
def consume : Program 8 (Fin 7) where
  start := 0
  code q := if q=0 then .pop 0 6 1 1 else if q=1 then .push 5 true 2
    else if q=2 then .pop 0 6 4 3 else if q=3 then .push 5 true 2
    else if q=4 then .push 5 true 5 else .halt (decide (q=5))

private theorem number_run (w out : Word) (b c u n m v : ℕ) : Exec consume 2
    (state (SAT.writeNat v ++ w) out b c u n m) (2*v+3) (true,state w out b c (u+v+1) n m) := by
  have tick (k) (s : Word) : set (state s out b c k n m) 5 (true::unary k) = state s out b c (k+1) n m := by
    funext j; fin_cases j <;> rfl
  have drop (k) (bit : Bool) (s : Word) : set (state (bit::s) out b c k n m) 0 s = state s out b c k n m := by
    funext j; fin_cases j <;> rfl
  induction v generalizing u with
  | zero =>
    have st : StackProgram.step consume 2 (state (false::w) out b c u n m) = .inr (4,state w out b c u n m) :=
      congrArg (fun r => Sum.inr ((4 : Fin 7),r)) (drop u false w)
    exact .next st (.next (congrArg (fun r => Sum.inr ((5 : Fin 7),r)) (tick u w)) (.halt rfl))
  | succ v ih =>
    let rest := SAT.writeNat v ++ w
    have st : StackProgram.step consume 2 (state (true::rest) out b c u n m) = .inr (3,state rest out b c u n m) :=
      congrArg (fun r => Sum.inr ((3 : Fin 7),r)) (drop u true rest)
    have put : StackProgram.step consume 3 (state rest out b c u n m) = .inr (2,state rest out b c (u+1) n m) :=
      congrArg (fun r => Sum.inr ((2 : Fin 7),r)) (tick u rest)
    simpa only [rest,SAT.writeNat,List.cons_append,Nat.succ_add,Nat.add_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_zero] using Exec.next st (.next put (ih (u+1)))

private theorem consume_run (l : SAT.Literal) (w out : Word) (b c u n m : ℕ) : Exec consume 0
    (state (SAT.encodeLiteral l ++ w) out b c u n m) (2*l.var+5)
    (true,state w out b c (u+(SAT.encodeLiteral l).length) n m) := by
  let rest := SAT.writeNat l.var ++ w
  have drop : set (state (l.positive::rest) out b c u n m) 0 rest = state rest out b c u n m := by
    funext j; fin_cases j <;> rfl
  have st : StackProgram.step consume 0 (state (SAT.encodeLiteral l ++ w) out b c u n m) =
      .inr (1,state rest out b c u n m) := by
    rcases l with ⟨v,p⟩; cases p <;> exact congrArg (fun r => Sum.inr ((1 : Fin 7),r)) drop
  have inc : StackProgram.step consume 1 (state rest out b c u n m) = .inr (2,state rest out b c (u+1) n m) := by
    change Sum.inr (_,set _ 5 _) = _
    congr 2; funext j; fin_cases j <;> rfl
  simpa only [SATBounds.encodeLiteral_length,Nat.succ_add,Nat.add_succ] using
    Exec.next st (.next inc (number_run w out b c (u+1) n m l.var))

def record (col base : ℕ) := SAT.writeNat col ++ SAT.writeNat base
def emit := seq (field 4) (seq (field 3) (seq consume (push 4 true)))

theorem emit_run (l : SAT.Literal) (w out : Word) (b c u n m : ℕ) :
    Exec emit emit.start (state (SAT.encodeLiteral l ++ w) out b c u n m)
      (5*c+5*b+2*l.var+19)
      (true,state w ((record c b).reverse++out) b (c+1) (u+(SAT.encodeLiteral l).length) n m) := by
  let src := SAT.encodeLiteral l ++ w
  let a := (SAT.writeNat c).reverse ++ out
  let z := (SAT.writeNat b).reverse ++ a
  have update (o o' : Word) : set (state src o b c u n m) 1 o' = state src o' b c u n m := by
    funext j; fin_cases j <;> rfl
  have one := field_run 4 (state src out b c u n m) c (by decide) (by decide) rfl rfl
  have two := field_run 3 (state src a b c u n m) b (by decide) (by decide) rfl rfl
  rw [update] at one two
  have bump := exec_push (k:=8) 4 true (state w z b c (u+(SAT.encodeLiteral l).length) n m)
  have bumped : set (state w z b c (u+(SAT.encodeLiteral l).length) n m) 4 (true::unary c) =
      state w z b (c+1) (u+(SAT.encodeLiteral l).length) n m := by funext j; fin_cases j <;> rfl
  rw [show state w z b c (u+(SAT.encodeLiteral l).length) n m 4=unary c from rfl,bumped] at bump
  have e := exec_seq _ _ one (exec_seq _ _ two (exec_seq _ _ (consume_run l w z b c u n m) bump))
  rw [show 5*c+5*b+2*l.var+19=(5*c+6)+(5*b+6+(2*l.var+5+2)) by omega]
  change Exec (seq _ _) (.inl (field 4).start) _ _ _
  simpa only [src,z,a,record,List.reverse_append,List.append_assoc] using e

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueAddressFields
