/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowFrame
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Run each verified row in a frame preserving the directory cursor, the raw formula, the occurrence offset and the remaining-name count. Charge restoration and cursor advancement. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATVariableRowCost
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectoryMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowFrame
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATFirstTrueConflictSuffix (cut)
open KleinOctantSATFirstTrueVariableRows (row)
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (Registers set)
set_option autoImplicit false

def extend (r : Registers 8) (dir src : Word) (k n : ℕ) : Registers 12 :=
  fun i => if h : i.val<9 then r ⟨i.val,h⟩ else
    if i.val=9 then dir else if i.val=10 then src else if i.val=11 then unary k else unary n
abbrev bank (w out dir src : Word) (x j v k n : ℕ) := extend (state w out x j v 0 0 0) dir src k n
def slot (i : Fin 9) : Fin 13 := ⟨i.val,by omega⟩

theorem framed {L : Type} {p : Program 8 L} {q : L} {r s : Registers 8} {t : ℕ} {b : Bool}
    (h : Exec p q r t (b,s)) (dir src : Word) (k n : ℕ) :
    Exec (StackFrame.lift slot p) q (extend r dir src k n) t (b,extend s dir src k n) := by
  have inj : Function.Injective slot := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=13)) e)
  have view : StackFrame.pull slot (extend r dir src k n)=r := by
    funext i; simp [StackFrame.pull,extend,slot,i.isLt]
  obtain ⟨out,ex,post,keep⟩ := StackFrame.exec_lift slot inj p h _ view
  have eq : out=extend s dir src k n := by
    funext i
    by_cases hi : i.val<9
    · simpa [StackFrame.pull,slot,extend,hi] using congrFun post (⟨i.val,hi⟩ : Fin 9)
    · have outside (j : Fin 9) : i≠slot j := fun eq => hi (eq ▸ j.isLt)
      simpa only [extend,dite_eq_right hi] using keep i outside
  exact eq ▸ ex

private def prepare := seq (StackWords.copy (k:=12) 10 0 2) (StackWords.copy 11 4 2)
def visit (b : Bool) := seq prepare (seq (StackFrame.lift slot (KleinOctantSATVariableRowWriter.writer b)) (push 3 true))
def encoding (b : Bool) := (StackWords.copyMapEncoding.sum StackWords.copyMapEncoding).sum
  ((KleinOctantSATVariableRowWriter.encoding b).sum Encoding.bool)
def ticks (f : CNF) (x j v : ℕ) (b : Bool) :=
  5*(encode f).length+6+(j+5*cut f+6)+(KleinOctantSATVariableRowWriter.ticks f x v b+2)

theorem run (f : CNF) (x j v n : ℕ) (b : Bool) (dir out : Word) :
    let w := encode f
    let k := cut f
    Exec (visit b) (visit b).start (bank [] out dir w x j v k n) (ticks f x j v b)
      (true,bank [] (((row f x v b).flatMap edgeBits).reverse++out) dir w (x+1) (k+f.flatten.length) v k n) := by
  let w := encode f
  let k := cut f
  let r := bank [] out dir w x j v k n
  let s := bank w out dir w x j v k n
  have cp := StackWords.exec_copy (k:=12) 10 0 2 (by decide) (by decide) (by decide) r rfl
  have a : set r 0 (r 10)=s := by funext i; fin_cases i <;> rfl
  rw [a,show (r 0).length=0 by rfl,Nat.zero_add] at cp
  have off := StackWords.exec_copy (k:=12) 11 4 2 (by decide) (by decide) (by decide) s rfl
  have o : set s 4 (s 11)=bank w out dir w x k v k n := by funext i; fin_cases i <;> rfl
  rw [o,show (s 4).length=j from List.length_replicate,show (s 11).length=k from List.length_replicate] at off
  have emit := framed (KleinOctantSATVariableRowWriter.run f x v b [] out) dir w k n
  simp only [List.append_nil] at emit
  let buf := ((row f x v b).flatMap edgeBits).reverse++out
  let last := bank [] buf dir w x (k+f.flatten.length) v k n
  have inc := exec_push (k:=12) 3 true last
  have eq : set last 3 (true::last 3)=bank [] buf dir w (x+1) (k+f.flatten.length) v k n := by
    funext i; fin_cases i <;> rfl
  rw [eq] at inc
  exact exec_seq _ _ (exec_seq _ _ cp off) (exec_seq _ _ emit inc)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowFrame
