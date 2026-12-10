/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePrefixMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePrefixMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scan a retained prefix word in bit operations. One pass over a copy counts both polarities of a unary variable and the records, restores the target, and realizes the edge counter probe. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRowCounter
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueLiteralProbe
import D5.S0.Computability.BinaryMachine.StackControl
import D5.S0.Computability.BinaryMachine.StackFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixMachine
open Complexity StackProgram StackControl
open SAT (Clause Literal encodeLiteral writeValues)
open StackMachine (Registers set)
open KleinOctantSATFirstTrueLiteralProbe (unary)
set_option autoImplicit false

abbrev fields := SAT.writeValues SAT.encodeLiteral
def bank (w : Word) (v neg pos size : ℕ) (saved : Word) : Registers 6 :=
  ![w,unary v,[],unary neg,unary pos,unary size,saved]

private def slot : Fin 4 → Fin 7 := ![0,1,5,2]
private def compareSign (b : Bool) := StackFrame.lift slot (KleinOctantSATFirstTrueLiteralProbe.probe b)
private def mark (b hit : Bool) : Program 6 (Fin 3) where
  start := 0
  code i := match i with
    | 0 => .push 5 true 1
    | 1 => if hit then .push (if b then 4 else 3) true 2 else .goto 2
    | _ => .halt true
private def signed (b : Bool) := choose (compareSign b) (mark b true) (mark b false)
private def record := peekCase (k:=6) 0 (stop 6 false) (signed false) (signed true)
def sweep := loop record
def program := seq (StackWords.copy (k:=6) 6 0 2) sweep

private def isLiteral (v : ℕ) (b : Bool) (l : Literal) := decide (l=⟨v,b⟩)
private theorem compare_run (l : Literal) (v n p s : ℕ) (tail saved : Word) : ∃ t ≤ 5*l.var+5,
    Exec (compareSign l.positive) (compareSign l.positive).start
      (bank (encodeLiteral l++tail) v n p s saved) t (decide (l.var=v),bank tail v n p s saved) := by
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueLiteralProbe.literal_run l.positive v s l tail
  let input := bank (encodeLiteral l++tail) v n p s saved
  have view : StackFrame.pull slot input=KleinOctantSATFirstTrueLiteralProbe.bank (encodeLiteral l++tail) v s 0 := by
    funext i; fin_cases i <;> rfl
  obtain ⟨out,run,post,frame⟩ := StackFrame.exec_lift slot (by decide +revert) _ h input view
  have result : out=bank tail v n p s saved := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact congrFun post 1
    · exact congrFun post 3
    · exact frame _ (by decide)
    · exact frame _ (by decide)
    · exact congrFun post 2
    · exact frame _ (by decide)
  have eq : (l=⟨v,l.positive⟩) ↔ l.var=v := by cases l; simp
  simp only [eq,result] at run
  exact ⟨t,ht,run⟩

private theorem mark_run (l : Literal) (v n p s : ℕ) (w saved : Word) :
    Exec (mark l.positive (decide (l.var=v))) 0 (bank w v n p s saved) 3
      (true,bank w v (n+(isLiteral v false l).toNat) (p+(isLiteral v true l).toNat) (s+1) saved) := by
  rcases l with ⟨j,b⟩
  have inc : set (bank w v n p s saved) 5 (true::unary s)=bank w v n p (s+1) saved := by
    funext i; fin_cases i <;> rfl
  have neg : set (bank w v n p (s+1) saved) 3 (true::unary n)=bank w v (n+1) p (s+1) saved := by
    funext i; fin_cases i <;> rfl
  have pos : set (bank w v n p (s+1) saved) 4 (true::unary p)=bank w v n (p+1) (s+1) saved := by
    funext i; fin_cases i <;> rfl
  have first (sign hit : Bool) : step (mark sign hit) 0 (bank w v n p s saved)=
      .inr (1,bank w v n p (s+1) saved) := congrArg (fun r => Sum.inr (1,r)) inc
  cases b <;> by_cases h : j=v <;> simp [isLiteral,h] <;> apply Exec.next (first ..)
  · exact .next (congrArg (fun r => Sum.inr (2,r)) neg) (.halt rfl)
  · exact .next rfl (.halt rfl)
  · exact .next (congrArg (fun r => Sum.inr (2,r)) pos) (.halt rfl)
  · exact .next rfl (.halt rfl)

private theorem record_run (l : Literal) (v n p s : ℕ) (tail saved : Word) : ∃ t ≤ 5*l.var+9,
    Exec record record.start (bank (encodeLiteral l++tail) v n p s saved) t
      (true,bank tail v (n+(isLiteral v false l).toNat) (p+(isLiteral v true l).toNat) (s+1) saved) := by
  obtain ⟨t,ht,h⟩ := compare_run l v n p s tail saved
  let hit := decide (l.var=v)
  have branch : (if hit then mark l.positive true else mark l.positive false)=mark l.positive hit := by cases hit <;> rfl
  have marked := exec_choose _ _ _ h (by rw [show decide (l.var=v)=hit from rfl,branch]; exact mark_run ..)
  refine ⟨t+3+1,by omega,?_⟩
  rcases l with ⟨j,b⟩
  cases b
  · exact exec_peekCase_zero _ _ _ _ rfl marked
  · exact exec_peekCase_one _ _ _ _ rfl marked

private theorem all_run (xs : Clause) (v n p s : ℕ) (saved : Word) : ∃ t ≤ 5*(fields xs).length+2,
    LoopExec record (bank (fields xs) v n p s saved) t
      (bank [] v (n+xs.count ⟨v,false⟩) (p+xs.count ⟨v,true⟩) (s+xs.length) saved) := by
  induction xs generalizing n p s with
  | nil => exact ⟨2,by decide, .exit (exec_peekCase_empty _ _ _ _ rfl (exec_stop ..))⟩
  | cons l xs ih =>
    obtain ⟨t,ht,h⟩ := record_run l v n p s (fields xs) saved
    obtain ⟨u,hu,rest⟩ := ih (n+(isLiteral v false l).toNat) (p+(isLiteral v true l).toNat) (s+1)
    refine ⟨t+u,?_,?_⟩
    · change u ≤ 5*(writeValues encodeLiteral xs).length+2 at hu
      simp only [fields,writeValues,List.length_append,SATBounds.encodeLiteral_length]
      omega
    · have inc (b : Bool) : (l::xs).count ⟨v,b⟩ = (isLiteral v b l).toNat + xs.count ⟨v,b⟩ := by
        by_cases eq : l=⟨v,b⟩ <;> simp [isLiteral,eq,Nat.add_comm]
      change LoopExec record (bank (encodeLiteral l++fields xs) v n p s saved) _ _
      simpa only [inc,List.length_cons,Nat.add_assoc,Nat.add_comm 1 xs.length] using LoopExec.next h rest

theorem sweep_run (xs : Clause) (v : ℕ) (saved : Word) : ∃ t ≤ 5*(fields xs).length+2,
    Exec sweep sweep.start (bank (fields xs) v 0 0 0 saved) t
      (true,bank [] v (xs.count ⟨v,false⟩) (xs.count ⟨v,true⟩) xs.length saved) := by
  obtain ⟨t,ht,h⟩ := all_run xs v 0 0 0 saved
  simp only [Nat.zero_add] at h
  exact ⟨t,ht,loop_exec _ h⟩

/-- The original encoded prefix and unary target are available in the same registers on return. -/
theorem program_run (xs : Clause) (v : ℕ) : ∃ t ≤ 10*(fields xs).length+8,
    Exec program program.start (bank [] v 0 0 0 (fields xs)) t
      (true,bank [] v (xs.count ⟨v,false⟩) (xs.count ⟨v,true⟩) xs.length (fields xs)) := by
  let w := fields xs
  let r := bank [] v 0 0 0 w
  have copy := StackWords.exec_copy (k:=6) 6 0 2 (by decide) (by decide) (by decide) r rfl
  have mid : set r 0 (r 6)=bank w v 0 0 0 w := by funext i; fin_cases i <;> rfl
  rw [mid] at copy
  change Exec _ _ r (0+5*w.length+6) _ at copy
  rw [Nat.zero_add] at copy
  obtain ⟨t,ht,h⟩ := sweep_run xs v w
  exact ⟨5*w.length+6+t,by dsimp [w]; omega,exec_seq _ _ copy h⟩

def readout (r : Registers 6) (sign : Bool) : KleinOctantSATFirstTrueRowCounter.Probe :=
  ⟨(r 5).length,!(r (if sign then 4 else 3)).isEmpty,!(r (if sign then 3 else 4)).isEmpty⟩

theorem realizes_probe (xs : Clause) (l : Literal) : ∃ t out, t ≤ 10*(fields xs).length+8 ∧
    Exec program program.start (bank [] l.var 0 0 0 (fields xs)) t (true,out) ∧
    readout out l.positive=KleinOctantSATFirstTrueRowCounter.probe l xs ∧ out 6=fields xs ∧ out 1=unary l.var := by
  obtain ⟨t,ht,h⟩ := program_run xs l.var
  refine ⟨t,_,ht,h,?_,rfl,rfl⟩
  rw [KleinOctantSATFirstTrueRowCounter.probe_spec]
  rcases l with ⟨v,b⟩
  cases b <;> simp [readout,bank,unary,KleinOctantSATFirstTrueColumnCount.flip,List.count_eq_zero]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixMachine
