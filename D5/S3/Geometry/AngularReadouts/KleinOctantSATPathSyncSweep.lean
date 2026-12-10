/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathSyncSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathSyncSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Emit both synchronization paths for each original vertex, then join them to the counted input-edge sweep. Prove the complete path pass on arbitrary tails and output buffers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathInputSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathSyncSweep
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATPathStreamWriter (writer output)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (Registers set)
set_option autoImplicit false

private def leg := seq (writer .legs) (StackControl.write (k:=8) 4 (unary 2))
private def legEncoding := (KleinOctantSATPathStreamWriter.encoding .legs).sum (StackControl.writeEncoding (unary 2))
def body := seq leg (seq leg (seq (push (k:=8) 3 true) (push 5 true)))
def sweep := whileCounter 6 body
def encoding := Encoding.bool.sum (legEncoding.sum (legEncoding.sum (Encoding.bool.sum Encoding.bool)))

private theorem leg_run (w out : Word) (i k j n v z : ℕ) :
    Exec leg leg.start (state w out i k j n v z) (5*i+20*k+5*j+43+5)
      (true,state w ((output .legs i k j).reverse++out) i (k+2) j n v z) := by
  let buf := (output .legs i k j).reverse++out
  let mid := state w buf i k j n v z
  have emit := KleinOctantSATPathInputSweep.emit_run w out i k j n v z
  have inc := StackControl.exec_write (k:=8) 4 (unary 2) mid
  have end' : set mid 4 (unary 2++mid 4)=state w buf i (k+2) j n v z := by funext q; fin_cases q <;> rfl
  rw [end'] at inc
  exact exec_seq _ _ emit inc

def pairBits (i k j : ℕ) := output .legs i k j++output .legs i (k+2) j
def pairTime (i k j : ℕ) := 10*i+40*k+10*j+140

theorem body_run (w out : Word) (i k j n v z : ℕ) :
    Exec body body.start (state w out i k j n v z) (pairTime i k j)
      (true,state w ((pairBits i k j).reverse++out) (i+1) (k+4) (j+1) n v z) := by
  let o := (output .legs i k j).reverse++out
  let buf := (output .legs i (k+2) j).reverse++o
  let r := state w buf i (k+4) j n v z
  let s := state w buf (i+1) (k+4) j n v z
  have left := exec_push (k:=8) 3 true r
  have right := exec_push (k:=8) 5 true s
  have rs : set r 3 (true::r 3)=s := by funext q; fin_cases q <;> rfl
  have end' : set s 5 (true::s 5)=state w buf (i+1) (k+4) (j+1) n v z := by funext q; fin_cases q <;> rfl
  rw [rs] at left
  rw [end'] at right
  have h := exec_seq _ _ (leg_run w out i k j n v z) (exec_seq _ _ (leg_run w o i (k+2) j n v z)
    (exec_seq _ _ left right))
  rw [show 5*i+20*k+5*j+43+5+(5*i+20*(k+2)+5*j+43+5+(2+2))=pairTime i k j by unfold pairTime; omega] at h
  simp only [pairBits,List.reverse_append,List.append_assoc]
  exact h

def payload (i k j : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => pairBits i k j++payload (i+1) (k+4) (j+1) n

def time (i k j : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 => pairTime i k j+time (i+1) (k+4) (j+1) n+1

theorem sweep_run (w out : Word) (i k j n v z : ℕ) :
    Exec sweep sweep.start (state w out i k j n v z) (time i k j n)
      (true,state w ((payload i k j n).reverse++out) (i+n) (k+4*n) (j+n) 0 v z) := by
  induction n generalizing i k j out with
  | zero =>
    simp [time,payload]
    exact exec_whileCounter_done 6 body _ rfl
  | succ n ih =>
    let r := state w out i k j (n+1) v z
    have pop : set r 6 (unary n)=state w out i k j n v z := by funext q; fin_cases q <;> rfl
    have one := body_run w out i k j n v z
    rw [←pop] at one
    have run := exec_whileCounter_next 6 body (show r 6=true::unary n from List.replicate_succ ..) one
      (ih ((pairBits i k j).reverse++out) (i+1) (k+4) (j+1))
    simp only [time,payload,List.reverse_append,List.append_assoc,
      show i+(n+1)=i+1+n by omega,show k+4*(n+1)=k+4+4*n by omega,show j+(n+1)=j+1+n by omega]
    exact run

theorem exact_time (i k j n : ℕ) : time i k j n=n*(10*i+40*k+10*j+51)+90*n^2+2 := by
  induction n generalizing i k j with
  | zero => simp [time]
  | succ n ih => rw [time,ih,pairTime]; ring

/-- Registers 7 and 8 retain the vertex count and saved source information. -/
private def prepare := seq (StackWords.copy (k:=8) 7 5 2) (StackWords.copy 7 6 2)
def pass := seq KleinOctantSATPathInputSweep.sweep (seq prepare sweep)
def passEncoding := KleinOctantSATPathInputSweep.encoding.sum
  ((StackWords.copyMapEncoding.sum StackWords.copyMapEncoding).sum encoding)

private theorem prepare_run (w out : Word) (k v z : ℕ) :
    Exec prepare prepare.start (state w out 0 k 0 0 v z) (10*v+12) (true,state w out 0 k v v v z) := by
  let r := state w out 0 k 0 0 v z
  let s := state w out 0 k v 0 v z
  have a := StackWords.exec_copy (k:=8) 7 5 2 (by decide) (by decide) (by decide) r rfl
  have b := StackWords.exec_copy (k:=8) 7 6 2 (by decide) (by decide) (by decide) s rfl
  have rs : set r 5 (r 7)=s := by funext q; fin_cases q <;> rfl
  have end' : set s 6 (s 7)=state w out 0 k v v v z := by funext q; fin_cases q <;> rfl
  rw [rs,show (r 5).length=0 by rfl,show (r 7).length=v from List.length_replicate,Nat.zero_add] at a
  rw [end',show (s 6).length=0 by rfl,show (s 7).length=v from List.length_replicate,Nat.zero_add] at b
  rw [show 10*v+12=5*v+6+(5*v+6) by omega]
  exact exec_seq _ _ a b

def pathBits (v : ℕ) (es : List (ℕ × ℕ)) :=
  KleinOctantSATPathInputSweep.payload v (2*v) es++payload 0 (2*v+2*es.length) v v

def passTime (v : ℕ) (es : List (ℕ × ℕ)) :=
  KleinOctantSATPathInputSweep.time v (2*v) es+(10*v+12+time 0 (2*v+2*es.length) v v)

theorem pass_run (es : List (ℕ × ℕ)) (v saved : ℕ) (tail out : Word) :
    Exec pass pass.start (state (es.flatMap edgeBits++tail) out 0 (2*v) 0 es.length v saved) (passTime v es)
      (true,state tail ((pathBits v es).reverse++out) v (2*v+2*es.length+4*v) (v+v) 0 v saved) := by
  let w := (KleinOctantSATPathInputSweep.payload v (2*v) es).reverse++out
  have h := exec_seq _ _ (KleinOctantSATPathInputSweep.sweep_run v (2*v) saved es tail out)
    (exec_seq _ _ (prepare_run tail w (2*v+2*es.length) v saved) (sweep_run ..))
  rw [Nat.zero_add] at h
  simp only [pathBits,List.reverse_append,List.append_assoc]
  exact h

theorem compiled_run (es : List (ℕ × ℕ)) (v saved : ℕ) (tail out : Word) :
    StackMachine.run (compile pass passEncoding) (passTime v es)
      ⟨passEncoding.encode pass.start,state (es.flatMap edgeBits++tail) out 0 (2*v) 0 es.length v saved⟩=
      some (true,state tail ((pathBits v es).reverse++out) v (2*v+2*es.length+4*v) (v+v) 0 v saved) :=
  compile_exec passEncoding (pass_run es v saved tail out)

theorem pass_bound (v : ℕ) (es : List (ℕ × ℕ)) (h : ∀ e∈es, e.1<v ∧ e.2<v) :
    passTime v es ≤ 180*(v+es.length+1)^2 := by
  have original := KleinOctantSATPathInputSweep.time_bound v (2*v) es h
  rw [passTime,exact_time]
  nlinarith only [original,Nat.zero_le v,Nat.zero_le es.length,Nat.zero_le (es.length^2),Nat.zero_le (v*es.length)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathSyncSweep
