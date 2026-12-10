/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityRetagMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityRetagMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Saturate the length of a unary field in finite control. On its terminator pop two buffered bits precisely at length four. Count every input read, buffered bit, truncation and final reversal, including an unterminated last field. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityWordReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityRetagMachine
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATMajorityDirectory (retag scan)
set_option autoImplicit false

def state (src out : Word) : Registers 1 := fun i => if i=0 then src else out
private def phase (n : ℕ) : Fin 6 := ⟨min n 5,by omega⟩
private def next (p : Fin 6) : Fin 6 := phase (p.val+1)
private theorem succ_phase (n : ℕ) : next (phase n)=phase (n+1) := by
  apply Fin.ext; change min (min n 5+1) 5=min (n+1) 5; omega

def reader : Program 1 (Fin 6 × Fin 6) where
  start := (0,0)
  code q := match q with
    | (p,0) => .pop 0 (p,5) (if p=4 then (p,2) else (p,4)) (p,1)
    | (p,1) => .push 1 true (next p,0)
    | (p,2) => .pop 1 (p,3) (p,3) (p,3)
    | (p,3) => .pop 1 (p,4) (p,4) (p,4)
    | (_,4) => .push 1 false (0,0)
    | (_,_) => .halt true
def writer := seq reader (StackWords.transfer (k:=1) 1 0)
def encoding := ((Encoding.fin 5).prod (Encoding.fin 5)).sum (Encoding.fin 3)

def ticks (p : ℕ) : Word → ℕ
  | [] => 2
  | true::w => ticks (p+1) w+2
  | false::w => ticks 0 w+(if p=4 then 4 else 2)

private theorem left (src dst w : Word) : set (state src dst) 0 w=state w dst := by
  funext i; fin_cases i <;> rfl
private theorem right (src dst w : Word) : set (state src dst) 1 w=state src w := by
  funext i; fin_cases i <;> rfl
private theorem unary (n : ℕ) : SAT.writeNat n=List.replicate n true++[false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SAT.writeNat,List.replicate_succ,ih]

private theorem walk (xs out : Word) (p : ℕ) : Exec reader (phase p,0)
    (state xs (List.replicate p true++out)) (ticks p xs)
    (true,state [] ((scan p xs).reverse++out)) := by
  induction xs generalizing p out with
  | nil =>
    let v := List.replicate p true++out
    have pop : step reader (phase p,0) (state [] v)=.inr ((phase p,5),state [] v) :=
      congrArg (fun r => Sum.inr ((phase p,(5:Fin 6)),r)) (left [] v [])
    simpa only [scan,ticks,List.reverse_replicate] using Exec.next pop (Exec.halt rfl)
  | cons bit xs ih =>
    let pref := List.replicate p true++out
    cases bit with
    | true =>
      have pop : step reader (phase p,0) (state (true::xs) pref)=.inr ((phase p,1),state xs pref) :=
        congrArg (fun r => Sum.inr ((phase p,(1:Fin 6)),r)) (left _ _ _)
      have push : step reader (phase p,1) (state xs pref)=.inr ((phase (p+1),0),state xs (true::pref)) := by
        rw [←succ_phase]
        exact congrArg (fun r => Sum.inr ((next (phase p),(0:Fin 6)),r)) (right _ _ _)
      have h := ih out (p+1)
      rw [List.replicate_succ] at h
      exact .next pop (.next push h)
    | false =>
      let v := List.replicate (retag p) true++out
      have emit : step reader (phase p,4) (state xs v)=.inr ((0,0),state xs (false::v)) :=
        congrArg (fun r => Sum.inr (((0:Fin 6),(0:Fin 6)),r)) (right _ _ _)
      have tail := ih (false::v) 0
      have res : (scan p (false::xs)).reverse++out=(scan 0 xs).reverse++false::v := by
        simp [scan,unary,v,List.append_assoc]
      rw [res]
      by_cases h : p=4
      · subst p
        have pop : step reader (phase 4,0) (state (false::xs) pref)=.inr ((phase 4,2),state xs pref) :=
          congrArg (fun r => Sum.inr ((phase 4,(2:Fin 6)),r)) (left _ _ _)
        have first : step reader (phase 4,2) (state xs pref)=.inr ((phase 4,3),state xs (true::v)) :=
          congrArg (fun r => Sum.inr ((phase 4,(3:Fin 6)),r)) (right _ _ _)
        have second : step reader (phase 4,3) (state xs (true::v))=.inr ((phase 4,4),state xs v) :=
          congrArg (fun r => Sum.inr ((phase 4,(4:Fin 6)),r)) (right _ _ _)
        exact .next pop (.next first (.next second (.next emit tail)))
      · have ne : phase p≠4 := by
          intro eq; have h' := congrArg (Fin.val (n:=6)) eq; change min p 5=4 at h'; omega
        have pop : step reader (phase p,0) (state (false::xs) pref)=.inr ((phase p,4),state xs pref) := by
          change Sum.inr ((if phase p=4 then _ else _),set _ 0 xs)=_
          rw [ite_eq_right ne,left]
        have eq : pref=v := by simp [pref,v,retag,h]
        rw [eq] at pop
        simp only [ticks,ite_eq_right h]
        change Exec reader _ (state (false::xs) pref) _ _
        rw [eq]
        exact .next pop (.next emit tail)

theorem length_balance (p : ℕ) (w : Word) : ticks p w+(scan p w).length=3*w.length+p+2 := by
  induction w generalizing p with
  | nil => simp [ticks,scan,Nat.add_comm]
  | cons b w ih =>
    cases b with
    | true => have h := ih (p+1); simp only [ticks,scan,List.length_cons]; omega
    | false =>
      have h := ih 0
      simp only [ticks,scan,List.length_append,SATBounds.writeNat_length,List.length_cons,retag]
      split_ifs <;> omega

theorem run (w : Word) : Exec writer writer.start (state w []) (3*w.length+(scan 0 w).length+4)
    (true,state (scan 0 w) []) := by
  let bits := scan 0 w
  have first := walk w [] 0
  simp only [List.replicate_zero,List.append_nil] at first
  have last := StackWords.exec_transfer (k:=1) 1 0 (by decide) (state [] bits.reverse)
  rw [right,left] at last
  have eq : (state [] bits.reverse 1).reverse++state [] bits.reverse 0=bits := by
    change bits.reverse.reverse++[]=bits; simp
  rw [eq,show (state [] bits.reverse 1).length=bits.length from List.length_reverse] at last
  have h := exec_seq _ _ first last
  have balance := length_balance 0 w
  change Exec writer writer.start _ _ _ at h
  convert h using 1
  dsimp [bits] at *
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityRetagMachine
