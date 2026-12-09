/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantAddressStack
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantAddressStack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed stack program computes the physical source address from unary row, height and variable counters, restoring its workspace. The cost includes copying, unary multiplication and saturated subtraction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantScheduleCell
import D5.S0.Computability.BinaryMachine.StackPower

namespace D5.S3.Geometry.AngularReadouts.KleinOctantAddressStack
set_option autoImplicit false
open Complexity StackProgram KleinOctantScheduleCell
open StackMachine (Registers)
abbrev unary (v : ℕ) := List.replicate v true

/-- Input row, bit position and number of variables, followed by the accumulator and work counters. -/
def bank (r h n a b k : ℕ) : Registers 6 := ![unary r,unary h,unary n,unary a,unary b,unary k,[]]

private theorem setA (r h n a b k v : ℕ) : StackMachine.set (bank r h n a b k) 3 (unary v)=bank r h n v b k := by
  funext i; fin_cases i <;> rfl
private theorem setB (r h n a b k v : ℕ) : StackMachine.set (bank r h n a b k) 4 (unary v)=bank r h n a v k := by
  funext i; fin_cases i <;> rfl
private theorem setK (r h n a b k v : ℕ) : StackMachine.set (bank r h n a b k) 5 (unary v)=bank r h n a b v := by
  funext i; fin_cases i <;> rfl

private def popTwo := seq (pop (k:=6) 4) (pop 4)
private def subtractTwice := whileCounter (k:=6) 5 popTwo

private theorem popOnce (r h n a b k : ℕ) :
    Exec (pop (k:=6) 4) false (bank r h n a b k) 2 (true,bank r h n a (b-1) k) := by
  have e := exec_pop (k:=6) 4 (bank r h n a b k)
  change Exec _ _ _ _ (true,StackMachine.set _ 4 (unary b).tail) at e
  simpa only [unary,List.tail_replicate,setB] using e

private theorem subtract_exec (r h n a b k : ℕ) :
    Exec subtractTwice subtractTwice.start (bank r h n a b k) (5*k+2) (true,bank r h n a (b-2*k) 0) := by
  induction k generalizing b with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero]
    exact exec_whileCounter_done (k:=6) 5 popTwo (bank r h n a b 0) (by rfl)
  | succ k ih =>
    have p := exec_seq _ _ (popOnce r h n a b k) (popOnce r h n a (b-1) k)
    have e := exec_whileCounter_next (k:=6) 5 popTwo (r:=bank r h n a b (k+1)) (b:=true) (tail:=unary k)
      (by change unary (k+1)=_; exact List.replicate_succ) (by rw [setK]; exact p) (ih (b-1-1))
    rw [show b-1-1-2*k=b-2*(k+1) by omega] at e
    convert e using 1 <;> first | rfl | omega

private def twice := seq (StackWords.copy (k:=6) 3 4 6) (StackWords.transfer 4 3)
private def addOffset := seq (StackWords.copy (k:=6) 1 4 6) (seq (StackWords.copy 0 5 6)
  (seq subtractTwice (StackWords.transfer 4 3)))

def calculate := seq (StackWords.copy (k:=6) 0 3 6) (seq StackPower.multiply (seq twice addOffset))

private theorem copyRow (r h n : ℕ) : Exec (StackWords.copy (k:=6) 0 3 6) (.inl false)
    (bank r h n 0 0 0) (5*r+6) (true,bank r h n r 0 0) := by
  have e := StackWords.exec_copy (k:=6) 0 3 6 (by decide) (by decide) (by decide) (bank r h n 0 0 0) (by rfl)
  change Exec _ _ _ (0+5*(unary r).length+6) (true,StackMachine.set _ 3 (unary r)) at e
  simpa only [List.length_replicate,Nat.zero_add,setA] using e

private theorem product_exec (r h n : ℕ) : Exec StackPower.multiply StackPower.multiply.start (bank r h n r 0 0)
    (r*(11*n+9)+8) (true,bank r h n (r*n) 0 0) := by
  simpa only [setA] using StackPower.exec_multiply (bank r h n r 0 0) r n rfl rfl rfl rfl rfl

private theorem addWork (r h n a b k : ℕ) : Exec (StackWords.transfer (k:=6) 4 3) 0
    (bank r h n a b k) (2*b+2) (true,bank r h n (b+a) 0 k) := by
  have e := StackWords.exec_transfer (k:=6) 4 3 (by decide) (bank r h n a b k)
  change Exec _ _ _ (2*(unary b).length+2) (true,StackMachine.set (StackMachine.set _ 4 (unary 0)) 3
    ((unary b).reverse++unary a)) at e
  simpa only [unary,List.length_replicate,List.reverse_replicate,List.replicate_append_replicate,setB,setA] using e

private theorem twice_exec (r h n a : ℕ) :
    Exec twice twice.start (bank r h n a 0 0) (7*a+8) (true,bank r h n (a+a) 0 0) := by
  have cp := StackWords.exec_copy (k:=6) 3 4 6 (by decide) (by decide) (by decide) (bank r h n a 0 0) (by rfl)
  change Exec _ _ _ (0+5*(unary a).length+6) (true,StackMachine.set _ 4 (unary a)) at cp
  rw [setB,List.length_replicate] at cp
  have e := exec_seq _ _ cp (addWork r h n a a 0)
  convert e using 1 <;> first | rfl | omega

private theorem offset_exec (r h n a : ℕ) : Exec addOffset addOffset.start (bank r h n a 0 0)
    (5*h+10*r+2*(h-2*r)+16) (true,bank r h n ((h-2*r)+a) 0 0) := by
  have ch := StackWords.exec_copy (k:=6) 1 4 6 (by decide) (by decide) (by decide) (bank r h n a 0 0) (by rfl)
  change Exec _ _ _ (0+5*(unary h).length+6) (true,StackMachine.set _ 4 (unary h)) at ch
  rw [setB,List.length_replicate] at ch
  have cr := StackWords.exec_copy (k:=6) 0 5 6 (by decide) (by decide) (by decide) (bank r h n a h 0) (by rfl)
  change Exec _ _ _ (0+5*(unary r).length+6) (true,StackMachine.set _ 5 (unary r)) at cr
  rw [setK,List.length_replicate] at cr
  have e := exec_seq _ _ ch (exec_seq _ _ cr (exec_seq _ _ (subtract_exec r h n a h r) (addWork r h n a (h-2*r) 0)))
  convert e using 1 <;> first | rfl | omega

def ticks (n r h : ℕ) := 18*r*n+24*r+5*h+2*(h-2*r)+38

theorem exec_calculate (n r h : ℕ) : Exec calculate calculate.start (bank r h n 0 0 0)
    (ticks n r h) (true,bank r h n (address n r h) 0 0) := by
  have e := exec_seq _ _ (copyRow r h n) (exec_seq _ _ (product_exec r h n)
    (exec_seq _ _ (twice_exec r h n (r*n)) (offset_exec r h n (r*n+r*n))))
  have addr : address n r h=(h-2*r)+(r*n+r*n) := by unfold address; ring
  rw [addr]
  convert e using 1 <;> first | rfl | (unfold ticks; ring)


end D5.S3.Geometry.AngularReadouts.KleinOctantAddressStack
