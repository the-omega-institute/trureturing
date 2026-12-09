/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantLiteralMark
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantLiteralMark
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed four-stack routine consumes a signed unary literal and sets precisely its physical incidence bit. It restores the earlier row bits and clears both work stacks in linear time in the encoded literal. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListGuard

namespace D5.S3.Geometry.AngularReadouts.KleinOctantLiteralMark
set_option autoImplicit false
open Complexity StackProgram
open StackMachine (Registers set)

def buffers (xs row tmp : Word) (n : ℕ) : Registers 3 := fun j =>
  if j=0 then xs else if j=1 then row else if j=2 then tmp else List.replicate n true

private theorem set0 (xs row tmp v : Word) (n : ℕ) :
    set (buffers xs row tmp n) 0 v=buffers v row tmp n := by funext j; fin_cases j <;> rfl
private theorem set1 (xs row tmp v : Word) (n : ℕ) :
    set (buffers xs row tmp n) 1 v=buffers xs v tmp n := by funext j; fin_cases j <;> rfl
private theorem set2 (xs row tmp v : Word) (n : ℕ) :
    set (buffers xs row tmp n) 2 v=buffers xs row v n := by funext j; fin_cases j <;> rfl
private theorem set3 (xs row tmp : Word) (n m : ℕ) :
    set (buffers xs row tmp n) 3 (List.replicate m true)=buffers xs row tmp m := by funext j; fin_cases j <;> rfl

private def move (on : Bool) : Program 3 (Fin 4) where
  start := if on then 0 else 3
  code i := if i=0 then .pop 1 3 1 2 else if i=3 then .halt true else .push 2 (decide (i=2)) 3

private theorem moving (xs row tmp : Word) (n : ℕ) (b : Bool) :
    Exec (move true) (move true).start (buffers xs (b::row) tmp n) 3 (true,buffers xs row (b::tmp) n) := by
  cases b
  · exact .next (congrArg (fun r => Sum.inr ((1 : Fin 4),r)) (set1 xs (false::row) tmp row n))
      (.next (congrArg (fun r => Sum.inr ((3 : Fin 4),r)) (set2 xs row tmp (false::tmp) n)) (.halt rfl))
  · exact .next (congrArg (fun r => Sum.inr ((2 : Fin 4),r)) (set1 xs (true::row) tmp row n))
      (.next (congrArg (fun r => Sum.inr ((3 : Fin 4),r)) (set2 xs row tmp (true::tmp) n)) (.halt rfl))

private def twice := seq (move true) (move true)
private def seek := whileCounter (k:=3) 3 twice

private theorem seeking (xs : Word) (n : ℕ) (pre tail tmp : Word) (sz : pre.length=2*n) :
    Exec seek seek.start (buffers xs (pre++tail) tmp n) (7*n+2)
      (true,buffers xs tail (pre.reverse++tmp) 0) := by
  induction n generalizing pre tmp with
  | zero =>
    have z : pre=[] := List.length_eq_zero_iff.mp (by omega)
    subst pre
    exact exec_whileCounter_done 3 twice (buffers xs tail tmp 0) rfl
  | succ n ih =>
    obtain _|⟨a,pre⟩ := pre
    · simp at sz
    obtain _|⟨b,pre⟩ := pre
    · simp at sz; omega
    have len : pre.length=2*n := by simp only [List.length_cons] at sz; omega
    have pair := exec_seq _ _ (moving xs (b::pre++tail) tmp n a) (moving xs (pre++tail) (a::tmp) n b)
    have e := exec_whileCounter_next (k:=3) 3 twice
      (r:=buffers xs ((a::b::pre)++tail) tmp (n+1)) (b:=true) (tail:=List.replicate n true)
      (by apply List.replicate_succ) (by rw [set3]; exact pair) (ih pre (b::a::tmp) len)
    rw [show 7*(n+1)+2=6+(7*n+2)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact e

private def changeBit := seq (pop (k:=3) 1) (push 1 true)
private def edit (p : Bool) := seq (StackParse.readUnary (k:=3) 0 3)
  (seq seek (seq (move p) (seq changeBit (StackWords.transfer 2 1))))

private def sign : Program 3 (Fin 3) where
  start := 0
  code i := if i=0 then .pop 0 1 1 2 else .halt (decide (i=2))

def marker := StackControl.choose sign (edit true) (edit false)
def encoding := StackControl.chooseEncoding (Encoding.fin 2) (StackParse.readUnaryEncoding.sum
  ((Encoding.bool.sum ((Encoding.fin 3).sum (Encoding.fin 3))).sum
    ((Encoding.fin 3).sum ((Encoding.bool.sum Encoding.bool).sum (Encoding.fin 3)))))

private theorem sign_run (xs row : Word) (p : Bool) :
    Exec sign sign.start (buffers (p::xs) row [] 0) 2 (p,buffers xs row [] 0) := by
  cases p
  · exact .next (congrArg (fun r => Sum.inr ((1 : Fin 3),r)) (set0 (false::xs) row [] xs 0)) (.halt rfl)
  · exact .next (congrArg (fun r => Sum.inr ((2 : Fin 3),r)) (set0 (true::xs) row [] xs 0)) (.halt rfl)

private def extra (p bit : Bool) : Word := if p then [bit] else []
def steps (j : ℕ) (p : Bool) := 13*j+15+(if p then 4 else 0)

theorem mark_split (xs pre tail : Word) (j : ℕ) (p keep old : Bool) (len : pre.length=2*j) :
    Exec marker marker.start
      (buffers (SAT.encodeLiteral ⟨j,p⟩++xs) (pre++(extra p keep++old::tail)) [] 0) (steps j p)
      (true,buffers xs (pre++(extra p keep++true::tail)) [] 0) := by
  let remaining := extra p keep++old::tail
  let row := pre++remaining
  let input := SAT.writeNat j++xs
  have signRead := sign_run input row p
  have read := StackParse.exec_readUnary_encoded (k:=3) 0 3 (by decide) j xs (buffers input row [] 0) rfl
  rw [set0,set3,show (buffers input row [] 0 3).length=0 from rfl,Nat.zero_add] at read
  have seeked := seeking xs j pre remaining [] len
  rw [List.append_nil] at seeked
  let backed := (extra p keep).reverse++pre.reverse
  have moveLast : Exec (move p) (move p).start (buffers xs remaining pre.reverse 0) (if p then 3 else 1)
      (true,buffers xs (old::tail) backed 0) := by
    cases p
    · exact .halt rfl
    · exact moving xs (old::tail) pre.reverse 0 keep
  have remove := exec_pop (k:=3) 1 (buffers xs (old::tail) backed 0)
  change Exec _ _ _ 2 (true,set _ 1 tail) at remove
  rw [set1] at remove
  have insert := exec_push (k:=3) 1 true (buffers xs tail backed 0)
  change Exec _ _ _ 2 (true,set _ 1 (true::tail)) at insert
  rw [set1] at insert
  have restore := StackWords.exec_transfer (k:=3) 2 1 (by decide) (buffers xs (true::tail) backed 0)
  change Exec _ _ _ (2*backed.length+2) (true,set (set _ 2 []) 1 (backed.reverse++true::tail)) at restore
  rw [set2,set1] at restore
  have final : backed.reverse++true::tail=pre++(extra p keep++true::tail) := by simp [backed]
  rw [final] at restore
  have run := exec_seq _ _ read (exec_seq _ _ seeked (exec_seq _ _ moveLast (exec_seq _ _ (exec_seq _ _ remove insert) restore)))
  have go : Exec (if p then edit true else edit false) (if p then edit true else edit false).start
      (buffers input row [] 0) (2*j+4+(7*j+2+((if p then 3 else 1)+(4+(2*backed.length+2)))))
      (true,buffers xs (pre++(extra p keep++true::tail)) [] 0) := by cases p <;> exact run
  have e := StackControl.exec_choose sign (edit true) (edit false) signRead go
  have time : steps j p=2+(2*j+4+(7*j+2+((if p then 3 else 1)+(4+(2*backed.length+2))))) := by
    cases p <;> simp [steps,backed,extra,len] <;> omega
  rw [time]
  exact e


end D5.S3.Geometry.AngularReadouts.KleinOctantLiteralMark
