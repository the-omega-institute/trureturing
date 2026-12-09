/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantLinearCounters
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantLinearCounters
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed lists of grid counters and natural literals compile to finite programs that accumulate unary lengths without changing the loop frame. The cost is linear in the number and lengths of the terms. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantQueryCellStack

namespace D5.S3.Geometry.AngularReadouts.KleinOctantLinearCounters
set_option autoImplicit false
open Complexity StackProgram KleinOctantAddressStack KleinOctantQueryCellStack
open StackMachine (Registers)

structure Code where
  Label : Type
  prog : Program 12 Label
  enc : Encoding Label

def Code.thenDo (a b : Code) : Code := ⟨_,seq a.prog b.prog,a.enc.sum b.enc⟩
def Code.halt (b : Bool) : Code := ⟨_,stop 12 b,Encoding.unit⟩
def Code.branch (test yes no : Code) : Code :=
  ⟨_,StackControl.choose test.prog (StackControl.widenLeft yes.prog) (StackControl.widenRight no.prog),
    StackControl.chooseEncoding test.enc (yes.enc.sum no.enc)⟩

inductive Field where
  | rows | vars | row | coord | place
  deriving DecidableEq
def Field.slot : Field → Fin 13
  | .rows => 12 | .vars => 7 | .row => 0 | .coord => 2 | .place => 4

structure Position where
  c : ℕ
  n : ℕ
  r : ℕ
  u : ℕ
  x : ℕ
  v : ℕ
  h : ℕ
  w : ℕ
def Field.value (s : Position) : Field → ℕ
  | .rows => s.c | .vars => s.n | .row => s.r | .coord => s.x | .place => s.h

inductive Term where
  | source (f : Field)
  | literal (v : ℕ)
def Term.value (s : Position) : Term → ℕ
  | .source f => f.value s | .literal v => v

def total (s : Position) (ts : List Term) := (ts.map (Term.value s)).sum

/-- Registers 8 and 9 hold the two sums, and register 10 holds a temporary copy. -/
def memory (s : Position) (out : Word) (a b tmp : ℕ) : Registers 12 :=
  StackMachine.set (StackMachine.set (state s.c s.n s.r s.u s.x s.v s.h s.w a out) 9 (unary b)) 10 (unary tmp)

theorem memory_zero (s : Position) (out : Word) :
    memory s out 0 0 0=state s.c s.n s.r s.u s.x s.v s.h s.w 0 out := by funext j; fin_cases j <;> rfl

private theorem read_field (s : Position) (out : Word) (a b t : ℕ) (f : Field) :
    memory s out a b t f.slot=unary (f.value s) := by cases f <;> rfl

theorem set_left (s : Position) (out : Word) (a b t v : ℕ) :
    StackMachine.set (memory s out a b t) 8 (unary v)=memory s out v b t := by
  funext i; fin_cases i <;> rfl
theorem set_right (s : Position) (out : Word) (a b t v : ℕ) :
    StackMachine.set (memory s out a b t) 9 (unary v)=memory s out a v t := by
  funext i; fin_cases i <;> rfl
private theorem set_tmp (s : Position) (out : Word) (a b t v : ℕ) :
    StackMachine.set (memory s out a b t) 10 (unary v)=memory s out a b v := by
  funext i; fin_cases i <;> rfl

private def dest (right : Bool) : Fin 13 := if right then 9 else 8
private def single (right : Bool) : Term → Code
  | .literal v => ⟨_,StackControl.write (dest right) (unary v),StackControl.writeEncoding _⟩
  | .source f =>
    ⟨_,seq (StackWords.copy f.slot 10 11) (StackWords.transfer 10 (dest right)),
      StackWords.copyMapEncoding.sum (Encoding.fin 3)⟩

private theorem single_exec (s : Position) (out : Word) (right : Bool) (term : Term) (a b : ℕ) :
    let v := term.value s
    ∃ t, t≤7*v+8 ∧ Exec (single right term).prog (single right term).prog.start (memory s out a b 0) t
      (true,memory s out (if right then a else v+a) (if right then v+b else b) 0) := by
  dsimp only
  cases term with
  | literal v =>
    have e := StackControl.exec_write (k:=12) (dest right) (unary v) (memory s out a b 0)
    cases right <;> refine ⟨2*v+1,by change _≤7*v+8; omega,?_⟩
    · change Exec _ _ _ (2*(unary v).length+1) (true,StackMachine.set _ 8 (unary v++unary a)) at e
      rw [List.length_replicate,List.replicate_append_replicate,set_left] at e
      exact e
    · change Exec _ _ _ (2*(unary v).length+1) (true,StackMachine.set _ 9 (unary v++unary b)) at e
      rw [List.length_replicate,List.replicate_append_replicate,set_right] at e
      exact e
  | source f =>
    let v := f.value s
    have cp := StackWords.exec_copy (k:=12) f.slot 10 11 (by cases f <;> decide) (by cases f <;> decide) (by decide)
      (memory s out a b 0) (by rfl)
    rw [read_field] at cp
    change Exec _ _ _ (0+5*(unary v).length+6) (true,StackMachine.set _ 10 (unary v)) at cp
    rw [set_tmp,List.length_replicate,Nat.zero_add] at cp
    have tr := StackWords.exec_transfer (k:=12) 10 (dest right) (by cases right <;> decide) (memory s out a b v)
    cases right <;> refine ⟨5*v+6+(2*v+2),by change _≤7*v+8; omega,?_⟩
    · change Exec _ _ _ (2*(unary v).length+2) (true,StackMachine.set (StackMachine.set _ 10 (unary 0)) 8 ((unary v).reverse++unary a)) at tr
      rw [set_tmp,List.length_replicate,List.reverse_replicate,List.replicate_append_replicate,set_left] at tr
      exact exec_seq _ _ cp tr
    · change Exec _ _ _ (2*(unary v).length+2) (true,StackMachine.set (StackMachine.set _ 10 (unary 0)) 9 ((unary v).reverse++unary b)) at tr
      rw [set_tmp,List.length_replicate,List.reverse_replicate,List.replicate_append_replicate,set_right] at tr
      exact exec_seq _ _ cp tr

def accumulate (right : Bool) : List Term → Code
  | [] => Code.halt true
  | t::ts => (single right t).thenDo (accumulate right ts)

theorem sum_exec (s : Position) (out : Word) (right : Bool) (ts : List Term) (a b : ℕ) :
    ∃ t, t≤7*total s ts+8*ts.length+1 ∧
      Exec (accumulate right ts).prog (accumulate right ts).prog.start (memory s out a b 0) t
        (true,memory s out (if right then a else total s ts+a) (if right then total s ts+b else b) 0) := by
  induction ts generalizing a b with
  | nil =>
    refine ⟨1,by simp [total],?_⟩
    simp only [total,List.map_nil,List.sum_nil,Nat.zero_add,ite_self]
    exact exec_stop 12 true (memory s out a b 0)
  | cons v vs ih =>
    obtain ⟨t,lim,run⟩ := single_exec s out right v a b
    obtain ⟨u,lim',rest⟩ := ih (if right then a else v.value s+a) (if right then v.value s+b else b)
    have e := exec_seq _ _ run rest
    refine ⟨t+u,?_,?_⟩
    · change t+u≤7*(v.value s+total s vs)+8*(vs.length+1)+1; omega
    · have plus : total s (v::vs)=v.value s+total s vs := rfl
      rw [plus]
      cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e ⊢
      · rwa [show v.value s+total s vs+a=total s vs+(v.value s+a) by omega]
      · rwa [show v.value s+total s vs+b=total s vs+(v.value s+b) by omega]


end D5.S3.Geometry.AngularReadouts.KleinOctantLinearCounters
