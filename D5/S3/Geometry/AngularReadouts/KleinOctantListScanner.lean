/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantListScanner
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantListScanner
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite stack programs consume a signed unary literal and count arbitrary items in a unary-length-prefixed list. Consumed bits pay for all loop and header overhead, including premature EOF. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantListCodec

namespace D5.S3.Geometry.AngularReadouts.KleinOctantListScanner
set_option autoImplicit false
open Complexity StackProgram
open StackMachine (Registers set)

private abbrev Unary (n : ℕ) := List.replicate n true

def suffixLength {α : Type} : Option (α × Word) → ℕ
  | none => 0
  | some (_,tail) => tail.length

def agrees {α : Type} (frame : Word → Registers 2) : Option (α × Word) → Bool × Registers 2 → Prop
  | none, pair => pair.1=false
  | some (_,tail), pair => pair=(true,frame tail)

/-- Remaining input is credited only when the parser succeeds. -/
def Scans {α L : Type} (p : Program 2 L) (r : Registers 2) (ans : Option (α × Word))
    (frame : Word → Registers 2) (budget : ℕ) :=
  ∃ t pair, t+10*suffixLength ans≤budget ∧ Exec p p.start r t pair ∧ agrees frame ans pair

def literal : Program 2 (Fin 4) where
  start := 0
  code i := if i=0 then .pop 0 2 1 1 else if i=1 then .pop 0 2 3 1 else .halt (decide (i=3))

private theorem unary_run (frame : Word → Registers 2) (at0 : ∀ xs, frame xs 0=xs)
    (pop0 : ∀ xs, set (frame xs) 0 xs.tail=frame xs.tail) (xs : Word) :
    ∃ t pair, t+10*suffixLength (SAT.readNat xs)≤10*xs.length+2 ∧
      Exec literal 1 (frame xs) t pair ∧ agrees frame (SAT.readNat xs) pair := by
  have tick (s : Word) : step literal 1 (frame s)=.inr (StackMachine.branch s 2 3 1,frame s.tail) := by
    simp [StackProgram.step,literal,at0,pop0]
  induction xs with
  | nil => exact ⟨2,_,by decide,.next (tick []) (.halt rfl),rfl⟩
  | cons b xs ih =>
    cases b with
    | false =>
      exact ⟨2,_,by change 2+10*xs.length≤10*(xs.length+1)+2; omega,
        .next (tick (false::xs)) (.halt rfl),rfl⟩
    | true =>
      obtain ⟨t,pair,lim,run,res⟩ := ih
      refine ⟨t+1,pair,?_,.next (tick (true::xs)) run,?_⟩
      all_goals cases h : SAT.readNat xs with
      | none => simp [SAT.readNat,h,suffixLength,agrees] at *; omega
      | some q =>
        obtain ⟨v,tail⟩ := q
        simp [SAT.readNat,h,suffixLength,agrees] at *; omega

theorem literal_run (frame : Word → Registers 2) (at0 : ∀ xs, frame xs 0=xs)
    (pop0 : ∀ xs, set (frame xs) 0 xs.tail=frame xs.tail) (xs : Word) :
    Scans literal (frame xs) (SAT.readLiteral xs) frame (10*xs.length+4) := by
  have tick (s : Word) : step literal 0 (frame s)=.inr (StackMachine.branch s 2 1 1,frame s.tail) := by
    simp [StackProgram.step,literal,at0,pop0]
  cases xs with
  | nil => exact ⟨2,_,by decide,.next (tick []) (.halt rfl),rfl⟩
  | cons b xs =>
    obtain ⟨t,pair,lim,run,res⟩ := unary_run frame at0 pop0 xs
    have st : step literal 0 (frame (b::xs))=.inr (1,frame xs) := by cases b <;> exact tick _
    refine ⟨t+1,pair,?_,.next st run,?_⟩
    all_goals cases h : SAT.readNat xs with
    | none => simp [SAT.readLiteral,h,suffixLength,agrees] at *; omega
    | some q =>
      obtain ⟨v,tail⟩ := q
      simp [SAT.readLiteral,h,suffixLength,agrees] at *; omega

section List
variable {α L : Type} (parse : SAT.Parser α) (item : Program 2 L) (j : Fin 3)
  (frame : ℕ → Word → Registers 2)
  (count : ∀ n xs, frame n xs j=Unary n)
  (put : ∀ n xs m, set (frame n xs) j (Unary m)=frame m xs)
  (each : ∀ n xs, Scans item (frame n xs) (parse xs) (frame n) (10*xs.length+4))

include count put each

private theorem many_run (n : ℕ) (xs : Word) :
    Scans (whileCounter j item) (frame n xs) (SAT.readMany parse n xs) (frame 0)
      (10*xs.length+5*n+2) := by
  induction n generalizing xs with
  | zero => exact ⟨2,_,by change 2+10*xs.length≤10*xs.length+5*0+2; omega,
      exec_whileCounter_done j item _ (count 0 xs),rfl⟩
  | succ n ih =>
    have ctr : frame (n+1) xs j=true::Unary n := (count ..).trans List.replicate_succ
    obtain ⟨t,⟨b,mid⟩,lim,run,res⟩ := each n xs
    cases h : parse xs with
    | none =>
      rw [h] at res lim
      change b=false at res
      subst b
      have e := exec_whileCounter_failure j item ctr (by rw [put]; exact run)
      simp only [SAT.readMany,h] 
      exact ⟨_,_,by change _+10*0≤_; change t+10*0≤_ at lim; omega,e,rfl⟩
    | some q =>
      obtain ⟨v,ys⟩ := q
      rw [h] at res lim
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj res
      obtain ⟨s,final,bound,tail,ok⟩ := ih ys
      have e := exec_whileCounter_next j item ctr (by rw [put]; exact run) tail
      refine ⟨_,final,?_,e,?_⟩
      all_goals cases h' : SAT.readMany parse n ys with
      | none => simp [SAT.readMany,h,h',suffixLength,agrees] at *; omega
      | some q =>
        obtain ⟨vs,zs⟩ := q
        simp [SAT.readMany,h,h',suffixLength,agrees] at *; omega

def listProgram {A : Type} (reg : Fin 3) (body : Program 2 A) :=
  seq (StackParse.readUnary 0 reg) (whileCounter reg body)

theorem list_run (disj : (0 : Fin 3)≠j) (src : ∀ xs, frame 0 xs 0=xs)
    (input : ∀ xs ys, set (frame 0 xs) 0 ys=frame 0 ys) (xs : Word) :
    Scans (listProgram j item) (frame 0 xs) (SAT.readList parse xs) (frame 0) (10*xs.length+4) := by
  cases h : SAT.readNat xs with
  | none =>
    have r := StackParse.exec_readUnary_malformed (k:=2) 0 j disj xs.length (frame 0 xs)
      ((src xs).trans (StackParse.readNat_none_eq h))
    have e := exec_seq_failure _ (whileCounter j item) r
    simp only [SAT.readList,h]
    refine ⟨_,_,?_,e,rfl⟩
    rw [count]
    change 0+2*xs.length+4+10*0≤_
    omega
  | some q =>
    obtain ⟨n,ys⟩ := q
    have repr := SAT.readNat_eq_some h
    have size : xs.length=n+1+ys.length := by rw [repr]; simp
    have r := StackParse.exec_readUnary_encoded (k:=2) 0 j disj n ys (frame 0 xs) ((src xs).trans repr)
    rw [input,put,count] at r
    obtain ⟨t,pair,lim,run,res⟩ := many_run parse item j frame count put each n ys
    have e := exec_seq _ _ r run
    simp only [SAT.readList,h]
    refine ⟨_,pair,?_,e,res⟩
    change 0+2*n+4+t+10*suffixLength (SAT.readMany parse n ys)≤_
    omega

end List


end D5.S3.Geometry.AngularReadouts.KleinOctantListScanner
