/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSourceStack
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSourceStack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-stack finite control scans a dense literal matrix, requires two occurrence bits per variable, rejects empty clauses and enforces the exact end of input. -/
import D5.S0.Computability.BinaryMachine.StackProgram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Convert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSourceStack
set_option autoImplicit false

open Complexity.StackMachine (Registers branch)
open Complexity.StackProgram

/-- The two width counters swap roles after each clause. -/
def active (reverse : Bool) : Fin 4 := if reverse then 3 else 2
def state (rev : Bool) (xs : List Bool) (rows left right : ℕ) : Registers 3 := fun j =>
  if j=0 then xs else if j=1 then List.replicate rows true else
  if j=active rev then List.replicate left true else List.replicate right true

inductive Label where
  | row (rev : Bool)
  | col (rev seen : Bool)
  | first (rev seen : Bool)
  | second (rev seen : Bool)
  | mark (rev seen : Bool)
  | eof
  | halt (b : Bool)
  deriving DecidableEq, Fintype

def body : Program 3 Label where
  start := .row false
  code
    | .row r => .pop 1 .eof (.col r false) (.col r false)
    | .col r b => .pop (active r) (if b then .row (!r) else .halt false) (.first r b) (.first r b)
    | .first r b => .pop 0 (.halt false) (.second r b) (.second r true)
    | .second r b => .pop 0 (.halt false) (.mark r b) (.mark r true)
    | .mark r b => .push (active (!r)) true (.col r b)
    | .eof => .peek 0 (.halt true) (.halt false) (.halt false)
    | .halt b => .halt b

def rowRead : ℕ → Bool → List Bool → Option (List Bool)
  | 0,seen,xs => if seen then some xs else none
  | n+1,seen,a::b::xs => rowRead n (seen || a || b) xs
  | _+1,_,_ => none

def legal : ℕ → ℕ → List Bool → Bool
  | 0,_,xs => xs.isEmpty
  | c+1,n,xs => match rowRead n false xs with
    | none => false
    | some tail => legal c n tail

theorem rowLength {n : ℕ} {seen : Bool} {xs ys : List Bool} (h : rowRead n seen xs=some ys) :
    xs.length=n*2+ys.length := by
  induction n generalizing xs seen with
  | zero => cases seen <;> simp_all [rowRead]
  | succ n ih =>
    rcases xs with _|⟨a,_|⟨b,xs⟩⟩ <;> simp only [rowRead] at h
    · contradiction
    · contradiction
    · have := ih h
      simp only [List.length_cons]
      omega

private theorem swap (r : Bool) (xs : List Bool) (c n : ℕ) :
    state r xs c 0 n=state (!r) xs c n 0 := by
  funext j
  fin_cases j <;> cases r <;> rfl

private theorem setRows (r : Bool) (xs : List Bool) (c n k v : ℕ) :
    Complexity.StackMachine.set (state r xs c n k) 1 (List.replicate v true)=state r xs v n k := by
  funext j; fin_cases j <;> cases r <;> rfl

private theorem setActive (r : Bool) (xs : List Bool) (c n k v : ℕ) :
    Complexity.StackMachine.set (state r xs c n k) (active r) (List.replicate v true)=state r xs c v k := by
  funext j; fin_cases j <;> cases r <;> rfl

private theorem setOther (r : Bool) (xs : List Bool) (c n k : ℕ) :
    Complexity.StackMachine.set (state r xs c n k) (active (!r)) (true::List.replicate k true)=
    state r xs c n (k+1) := by
  funext j; fin_cases j <;> cases r <;> simp [active,state,Complexity.StackMachine.set,List.replicate_succ]

private theorem setInput (r : Bool) (xs ys : List Bool) (c n k : ℕ) :
    Complexity.StackMachine.set (state r xs c n k) 0 ys=state r ys c n k := by
  funext j; fin_cases j <;> cases r <;> rfl

private theorem width (r : Bool) (xs : List Bool) (c n k : ℕ) :
    state r xs c n k (active r)=List.replicate n true := by cases r <;> rfl
private theorem spare (r : Bool) (xs : List Bool) (c n k : ℕ) :
    state r xs c n k (active (!r))=List.replicate k true := by cases r <;> rfl

private theorem rowStep (r : Bool) (xs : List Bool) (c n : ℕ) :
    step body (.row r) (state r xs (c+1) n 0)=.inr (.col r false,state r xs c n 0) := by
  simp only [step,body,show state r xs (c+1) n 0 1=List.replicate (c+1) true from rfl,
    List.replicate_succ,branch,List.tail_cons,setRows]

private theorem colStep (r seen : Bool) (xs : List Bool) (c n k : ℕ) :
    step body (.col r seen) (state r xs c (n+1) k)=.inr (.first r seen,state r xs c n k) := by
  simp only [step,body,width,List.replicate_succ,branch,List.tail_cons,setActive]

private theorem nextBit (r seen a : Bool) (xs : List Bool) (c n k : ℕ) :
    step body (.first r seen) (state r (a::xs) c n k)=.inr (.second r (seen || a),state r xs c n k) ∧
    step body (.second r seen) (state r (a::xs) c n k)=.inr (.mark r (seen || a),state r xs c n k) := by
  cases a <;> simp [step,body,show ∀ ys, state r ys c n k 0=ys from fun _ => rfl,branch,setInput]

private theorem markStep (r seen : Bool) (xs : List Bool) (c n k : ℕ) :
    step body (.mark r seen) (state r xs c n k)=.inr (.col r seen,state r xs c n (k+1)) := by
  simp only [step,body,spare,setOther]

/-- Count the primitive pops and pushes up to the next row or the first rejection. -/
private theorem columns (r seen : Bool) (xs : List Bool) (c n k : ℕ) :
    match rowRead n seen xs with
    | none => ∃ t out, t≤2*xs.length+3 ∧ Exec body (.col r seen) (state r xs c n k) t (false,out)
    | some tail => ∀ t result, Exec body (.row (!r)) (state (!r) tail c (k+n) 0) t result →
        Exec body (.col r seen) (state r xs c n k) (t+4*n+1) result := by
  induction n generalizing seen xs k with
  | zero =>
    cases seen with
    | false =>
      refine ⟨2,_,by omega,.next (q':=.halt false) (r':=state r xs c 0 k) ?_ (.halt rfl)⟩
      simp [step,body,width,branch]
      exact setActive r xs c 0 k 0
    | true =>
      intro t result h
      apply Exec.next (q':=.row (!r)) (r':=state (!r) xs c k 0) _ (by simpa using h)
      simp [step,body,width,branch,←swap r xs c k]
      exact setActive r xs c 0 k 0
  | succ n ih =>
    cases xs with
    | nil =>
      refine ⟨3,Complexity.StackMachine.set (state r [] c n k) 0 [],by omega,.next (colStep ..) (.next (q':=.halt false) ?_ (.halt rfl))⟩
      rfl
    | cons a xs =>
      cases xs with
      | nil =>
        refine ⟨4,Complexity.StackMachine.set (state r [] c n k) 0 [],by change 4 ≤ 5; decide,.next (colStep ..) (.next (nextBit ..).1 (.next (q':=.halt false) ?_ (.halt rfl)))⟩
        rfl
      | cons b xs =>
        have rest := ih (seen || a || b) xs (k+1)
        simp only [rowRead]
        cases e : rowRead n (seen || a || b) xs with
        | none =>
          rw [e] at rest
          obtain ⟨t,out,ht,h⟩ := rest
          refine ⟨t+4,out,by simp only [List.length_cons]; omega,.next (colStep ..) (.next (nextBit ..).1 (.next (nextBit ..).2 (.next (markStep ..) h)))⟩
        | some tail =>
          rw [e] at rest
          intro t result h
          have hn : k+(n+1)=k+1+n := by omega
          rw [hn] at h
          have full := Exec.next (colStep r seen (a::b::xs) c n k)
            (.next (nextBit ..).1 (.next (nextBit ..).2 (.next (markStep ..) (rest t result h))))
          convert full using 1

theorem exec_body (r : Bool) (xs : List Bool) (c n : ℕ) :
    ∃ t out, t≤2*xs.length+2*c+3 ∧ Exec body (.row r) (state r xs c n 0) t (legal c n xs,out) := by
  induction c generalizing r xs with
  | zero =>
    refine ⟨3,state r xs 0 n 0,by omega,.next (q':=.eof) (r':=state r xs 0 n 0) ?_ (.next (q':=.halt xs.isEmpty) (r':=state r xs 0 n 0) ?_ (.halt rfl))⟩
    · exact congrArg (fun s => Sum.inr (Label.eof,s)) (setRows r xs 0 n 0 0)
    · cases xs with
      | nil => rfl
      | cons a xs => cases a <;> rfl
  | succ c ih =>
    have cols := columns r false xs c n 0
    cases e : rowRead n false xs with
    | none =>
      rw [e] at cols
      obtain ⟨t,out,lim,h⟩ := cols
      refine ⟨t+1,out,?_,?_⟩
      · omega
      · simpa only [legal,e] using Exec.next (rowStep ..) h
    | some tail =>
      rw [e] at cols
      obtain ⟨t,out,lim,h⟩ := ih (!r) tail
      have next := Exec.next (rowStep ..) (cols t _ (by simpa using h))
      refine ⟨t+4*n+1+1,out,?_,?_⟩
      · have len := rowLength e
        omega
      · simpa only [legal,e] using next


end D5.S3.Geometry.AngularReadouts.KleinOctantSourceStack
