/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATDirectoryRowSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read each directory field once and execute both signs of the identified variable in canonical order. The loop accounts for all copies, cleared names and remaining counters. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowSweep
open Complexity StackProgram
open SAT (CNF encode writeNat)
open KleinOctantSATDirectoryRowFrame (bank visit)
open KleinOctantSATFirstTrueConflictSuffix (cut)
open KleinOctantSATFirstTrueVariableRows (row)
open KleinOctantSATFirstTrueNameDirectory (fields)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFormulaGraphWords (edgeBits)
open StackMachine (set)
set_option autoImplicit false

def pair (f : CNF) (x v : ℕ) := row f x v false++row f (x+1) v true
def rows (f : CNF) (x : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | v::vs => pair f x v++rows f (x+2) vs
abbrev width (f : CNF) := cut f+f.flatten.length
private def entry := seq (StackParse.readUnary (k:=12) 9 5) (seq (visit false) (seq (visit true) (StackWords.clear 5)))
def writer := whileCounter 12 entry
def encoding := Encoding.bool.sum (StackParse.readUnaryEncoding.sum ((KleinOctantSATDirectoryRowFrame.encoding false).sum
  ((KleinOctantSATDirectoryRowFrame.encoding true).sum Encoding.bool)))
def entryTime (f : CNF) (x j v : ℕ) := 2*v+4+(KleinOctantSATDirectoryRowFrame.ticks f x j v false+
  (KleinOctantSATDirectoryRowFrame.ticks f (x+1) (width f) v true+(v+2)))
def ticks (f : CNF) (x j : ℕ) : List ℕ → ℕ
  | [] => 2
  | v::vs => entryTime f x j v+ticks f (x+2) (width f) vs+1

private theorem entry_run (f : CNF) (x j v n : ℕ) (tail out : Word) :
    let w := encode f; let k := cut f
    Exec entry entry.start (bank [] out (writeNat v++tail) w x j 0 k n) (entryTime f x j v)
      (true,bank [] (((pair f x v).flatMap edgeBits).reverse++out) tail w (x+2) (width f) 0 k n) := by
  let w := encode f
  let k := cut f
  let r := bank [] out (writeNat v++tail) w x j 0 k n
  have h := StackParse.exec_readUnary_encoded (k:=12) 9 5 (by decide) v tail r rfl
  have eq : set (set r 9 tail) 5 (List.replicate v true)=bank [] out tail w x j v k n := by
    funext i; fin_cases i <;> rfl
  rw [eq,show (r 5).length=0 by rfl,Nat.zero_add] at h
  let o := ((row f x v false).flatMap edgeBits).reverse++out
  let p := ((row f (x+1) v true).flatMap edgeBits).reverse++o
  let s := bank [] p tail w (x+2) (width f) v k n
  have clear := StackWords.exec_clear (k:=12) 5 s
  have end' : set s 5 []=bank [] p tail w (x+2) (width f) 0 k n := by funext i; fin_cases i <;> rfl
  rw [end',show (s 5).length=v from List.length_replicate] at clear
  simp only [pair,List.flatMap_append,List.reverse_append,List.append_assoc]
  exact exec_seq _ _ h (exec_seq _ _ (KleinOctantSATDirectoryRowFrame.run f x j v n false tail out)
    (exec_seq _ _ (KleinOctantSATDirectoryRowFrame.run f (x+1) (width f) v n true tail o) clear))

theorem run (f : CNF) (vs : List ℕ) (x j : ℕ) (tail out : Word) :
    let w := encode f; let k := cut f
    Exec writer writer.start (bank [] out (fields vs++tail) w x j 0 k vs.length) (ticks f x j vs)
      (true,bank [] (((rows f x vs).flatMap edgeBits).reverse++out) tail w (x+2*vs.length)
        (if vs.isEmpty then j else width f) 0 k 0) := by
  induction vs generalizing x j out with
  | nil =>
    simp [fields,ticks,rows]
    exact exec_whileCounter_done 12 entry _ rfl
  | cons v vs ih =>
    let dir := fields vs++tail
    let w := encode f
    let k := cut f
    let r := bank [] out (writeNat v++dir) w x j 0 k (vs.length+1)
    have pop : set r 12 (unary vs.length)=bank [] out (writeNat v++dir) w x j 0 k vs.length := by
      funext i; fin_cases i <;> rfl
    have ex := entry_run f x j v vs.length dir out
    dsimp only at ex
    rw [←pop] at ex
    have loop := exec_whileCounter_next 12 entry (show r 12=true::unary vs.length from List.replicate_succ ..) ex
      (ih (x+2) (width f) _)
    simp only [ite_self] at loop
    simp only [fields,List.flatMap_cons,List.append_assoc,List.length_cons,rows,List.flatMap_append,List.reverse_append,
      List.isEmpty_cons,Bool.false_eq_true,ite_false,ticks,show x+2*(vs.length+1)=x+2+2*vs.length by omega]
    exact loop

end D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowSweep
