/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPositionTests
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPositionTests
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Comparisons and parity checks of fixed affine sums compile to finite, frame-preserving position tests. Their cost is linear in the term values, and branching composes the tests on the same registers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantLinearCounters

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPositionTests
set_option autoImplicit false
open Complexity StackProgram KleinOctantAddressStack KleinOctantQueryCellStack KleinOctantLinearCounters

private def cancel := whileCounter (k:=12) 8 (pop 9)

private theorem cancel_exec (s : Position) (out : Word) (a b : ℕ) :
    Exec cancel cancel.start (memory s out a b 0) (3*a+2) (true,memory s out 0 (b-a) 0) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.sub_zero]
    exact exec_whileCounter_done (k:=12) 8 (pop 9) (memory s out 0 b 0) rfl
  | succ a ih =>
    have p := exec_pop (k:=12) 9 (memory s out a b 0)
    change Exec _ _ _ _ (true,StackMachine.set _ 9 (unary b).tail) at p
    rw [List.tail_replicate,set_right] at p
    have h := exec_whileCounter_next (k:=12) 8 (pop 9) (r:=memory s out (a+1) b 0) (b:=true) (tail:=unary a)
      (by change unary (a+1)=_; exact List.replicate_succ) (by rw [set_left]; exact p) (ih (b-1))
    rw [show b-1-a=b-(a+1) by omega] at h
    convert h using 1 <;> first | rfl | omega

private def scan (parity : Bool) : Program 12 (Bool × Bool) where
  start := (false,parity)
  code := fun (done,b) => if done then .halt b else
    let next := (false,if parity then !b else true)
    .pop 9 (true,b) next next

private def result (parity : Bool) (n : ℕ) (b : Bool) :=
  if parity then if n%2=0 then b else !b else b || decide (0<n)

private theorem scan_exec (s : Position) (out : Word) (p b : Bool) (n : ℕ) :
    Exec (scan p) (false,b) (memory s out 0 n 0) (n+2) (result p n b,memory s out 0 0 0) := by
  induction n generalizing b with
  | zero =>
    have eq : result p 0 b=b := by cases p <;> simp [result]
    rw [eq]
    refine .next (q':=(true,b)) (r':=memory s out 0 0 0) ?_ (.halt rfl)
    exact congrArg (fun r => Sum.inr (_,r)) (set_right s out 0 0 0 0)
  | succ n ih =>
    let next := if p then !b else true
    have run := ih next
    have eq : result p n next=result p (n+1) b := by
      by_cases even : n%2=0
      · have odd : (n+1)%2≠0 := by omega
        cases p <;> cases b <;> simp [result,next,even,odd]
      · have succEven : (n+1)%2=0 := by omega
        cases p <;> cases b <;> simp [result,next,even,succEven]
    rw [eq] at run
    refine .next (q':=(false,next)) (r':=memory s out 0 n 0) ?_ run
    simp only [StackProgram.step,scan,Bool.false_eq_true,ite_false]
    change Sum.inr (StackMachine.branch (unary (n+1)) (true,b) (false,next) (false,next),
      StackMachine.set _ 9 (unary (n+1)).tail)=_
    rw [List.tail_replicate,Nat.add_one_sub_one,set_right]
    rfl

private def compareCode (a b : List Term) := (accumulate false a).thenDo <| (accumulate true b).thenDo <|
  (⟨_,cancel,Encoding.bool.sum Encoding.bool⟩ : Code).thenDo ⟨_,scan false,Encoding.bool.prod Encoding.bool⟩

private def parityCode (a : List Term) := (accumulate true a).thenDo ⟨_,scan true,Encoding.bool.prod Encoding.bool⟩

inductive Test where
  | literal (b : Bool)
  | lt (lhs rhs : List Term)
  | even (terms : List Term)
  | cond (test yes no : Test)

def Test.eval (s : Position) : Test → Bool
  | .literal b => b
  | .lt a b => decide (total s a<total s b)
  | .even a => decide (total s a%2=0)
  | .cond p a b => if p.eval s then a.eval s else b.eval s

def Test.code : Test → Code
  | .literal b => Code.halt b
  | .lt a b => compareCode a b
  | .even a => parityCode a
  | .cond p a b => p.code.branch a.code b.code

def Test.bound (s : Position) : Test → ℕ
  | .literal _ => 1
  | .lt a b => 10*(total s a+total s b)+8*(a.length+b.length)+6
  | .even a => 8*total s a+8*a.length+3
  | .cond p a b => p.bound s + max (a.bound s) (b.bound s)

theorem branch_exec (p a b : Code) {start mid final : StackMachine.Registers 12} {t u : ℕ} {v d : Bool}
    (test : Exec p.prog p.prog.start start t (v,mid))
    (next : Exec (if v then a else b).prog (if v then a else b).prog.start mid u (d,final)) :
    Exec (p.branch a b).prog (p.branch a b).prog.start start (t+u) (d,final) := by
  cases v with
  | true => exact StackControl.exec_choose _ _ _ test (StackControl.exec_widenLeft _ next)
  | false => exact StackControl.exec_choose _ _ _ test (StackControl.exec_widenRight _ next)

theorem eval_exec (s : Position) (out : Word) (p : Test) : ∃ t, t≤p.bound s ∧
    Exec p.code.prog p.code.prog.start (memory s out 0 0 0) t (p.eval s,memory s out 0 0 0) := by
  induction p with
  | literal b => exact ⟨1,by rfl,exec_stop 12 b _⟩
  | lt a b =>
    let A := total s a
    let B := total s b
    obtain ⟨t,lim,la⟩ := sum_exec s out false a 0 0
    obtain ⟨u,lim',rb⟩ := sum_exec s out true b A 0
    simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at la rb
    have sc := scan_exec s out false false (B-A)
    have res : result false (B-A) false=decide (A<B) := by simp [result]
    rw [res] at sc
    have e := exec_seq _ _ la (exec_seq _ _ rb (exec_seq _ _ (cancel_exec s out A B) sc))
    refine ⟨_,?_,e⟩
    change _≤10*(A+B)+8*(a.length+b.length)+6
    change t≤7*A+8*a.length+1 at lim
    change u≤7*B+8*b.length+1 at lim'
    omega
  | even a =>
    obtain ⟨t,lim,run⟩ := sum_exec s out true a 0 0
    simp only [ite_true,Nat.add_zero] at run
    have sc := scan_exec s out true true (total s a)
    have res : result true (total s a) true=decide (total s a%2=0) := by simp [result]
    rw [res] at sc
    refine ⟨_,?_,exec_seq _ _ run sc⟩
    change _≤8*total s a+8*a.length+3
    omega
  | cond p a b hp ha hb =>
    obtain ⟨t,lim,run⟩ := hp
    cases v : p.eval s with
    | true =>
      rw [v] at run
      obtain ⟨u,lim',next⟩ := ha
      have e := branch_exec p.code a.code b.code run next
      refine ⟨t+u,?_,?_⟩
      · exact Nat.add_le_add lim (lim'.trans (Nat.le_max_left ..))
      · rw [Test.eval,v]; exact e
    | false =>
      rw [v] at run
      obtain ⟨u,lim',next⟩ := hb
      have e := branch_exec p.code a.code b.code run next
      refine ⟨t+u,?_,?_⟩
      · exact Nat.add_le_add lim (lim'.trans (Nat.le_max_right ..))
      · rw [Test.eval,v]; exact e

/-- Syntactic constant for bounding any fixed position test in unary input lengths. -/
private def mass (terms : List Term) : ℕ := (terms.map (fun t => match t with
  | .source _ => 1 | .literal v => v)).sum

def scale : Test → ℕ
  | .literal _ => 1
  | .lt a b => 10*(mass a+mass b)+8*(a.length+b.length)+6
  | .even a => 8*mass a+8*a.length+3
  | .cond p a b => scale p+max (scale a) (scale b)

theorem bound_le (s : Position) (B : ℕ) (pos : 1≤B) (inputs : ∀ f : Field, f.value s≤B) (p : Test) :
    p.bound s≤ scale p*B := by
  have terms (ts : List Term) : total s ts≤ mass ts*B := by
    induction ts with
    | nil => simp [total,mass]
    | cons t ts ih =>
      cases t with
      | source f =>
        change f.value s+total s ts≤(1+mass ts)*B
        simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_le_add (inputs f) ih
      | literal v =>
        change v+total s ts≤(v+mass ts)*B
        rw [Nat.add_mul]
        exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left v pos) ih
  have fixed (v : ℕ) : v≤v*B := by simpa using Nat.mul_le_mul_left v pos
  induction p with
  | literal => simpa [Test.bound,scale] using pos
  | lt a b =>
    simp only [Test.bound,scale,Nat.add_mul,Nat.mul_assoc]
    have a' := terms a
    have b' := terms b
    have l := fixed a.length
    have m := fixed b.length
    have k := fixed 6
    omega
  | even a =>
    simp only [Test.bound,scale,Nat.add_mul,Nat.mul_assoc]
    have h := terms a
    have l := fixed a.length
    have k := fixed 3
    omega
  | cond p a b hp ha hb =>
    simp only [Test.bound,scale,Nat.add_mul]
    exact Nat.add_le_add hp (max_le (ha.trans (Nat.mul_le_mul_right B (le_max_left ..)))
      (hb.trans (Nat.mul_le_mul_right B (le_max_right ..))))


end D5.S3.Geometry.AngularReadouts.KleinOctantPositionTests
