/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchMalformed
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchMalformed
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a raw directory with a missing, unterminated or excess unary field the compiled scan returns the balancing bit. Bound its time by the two input lengths plus three primitive instructions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchBallot

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchMalformed
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATSignedBranchScan
set_option autoImplicit false

def complete : ℕ → Word → Bool
  | 0,w => w.isEmpty
  | n+1,w => (SAT.readNat w).any fun p => complete n p.2

theorem complete_iff (n : ℕ) (w : Word) : complete n w=true ↔
    ∃ ks,SAT.readMany SAT.readNat n w=some (ks,[]) := by
  induction n generalizing w with
  | zero => cases w <;> simp [complete,SAT.readMany]
  | succ n ih =>
    cases h : SAT.readNat w with
    | none => simp [complete,SAT.readMany,h]
    | some p =>
      obtain ⟨k,rest⟩ := p
      simp only [complete,h,Option.any_some,ih,SAT.readMany]
      cases hr : SAT.readMany SAT.readNat n rest with
      | none => simp [hr]
      | some p => obtain ⟨xs,t⟩ := p; simp [hr]

private theorem dir_set (cs ws x : Word) : set (state cs ws) 1 x=state cs x := by
  funext i; fin_cases i <;> rfl
private theorem cert_set (cs ws x : Word) : set (state cs ws) 0 x=state x ws := by
  funext i; fin_cases i <;> rfl

private theorem truncated (tie : Bool) (s : Sign) (j : Fin 4) (c : Fin 3) (cs : Word) (n : ℕ)
    (k : Fin 4) : Exec (program tie) (field s j c k) (state cs (List.replicate n true))
      (n+2) (tie,state cs []) := by
  induction n generalizing k with
  | zero => exact .next (congrArg (fun r => Sum.inr (stop tie,r)) (dir_set cs [] [])) (.halt rfl)
  | succ n ih =>
    rw [List.replicate_succ]
    exact .next (congrArg (fun r => Sum.inr (_,r)) (dir_set _ _ _)) (ih (clip (k.val+1)))

private def Balanced (tie : Bool) (q : Label) (cs w : Word) :=
  ∃ t R,t≤cs.length+w.length+3 ∧ Exec (program tie) q (state cs w) t (tie,R)

private theorem skip (tie : Bool) (s : Sign) (j : Fin 4) (c : Fin 3) (cs w : Word) (n : ℕ)
    (bad : complete (n+1) w=false)
    (cont : ∀ k rest,complete n rest=false → Balanced tie (afterField s j c (clip k)) cs rest) :
    Balanced tie (field s j c 0) cs w := by
  cases h : SAT.readNat w with
  | none =>
    have run := truncated tie s j c cs w.length 0
    rw [←StackParse.readNat_none_eq h] at run
    exact ⟨_,_,by omega,run⟩
  | some p =>
    obtain ⟨k,rest⟩ := p
    obtain ⟨t,R,lim,run⟩ := cont k rest (by simpa [complete,h] using bad)
    have back := read_field tie s j c k 0 cs rest (by simpa using run)
    obtain rfl := SAT.readNat_eq_some h
    refine ⟨_,_,?_,back⟩
    simp only [List.length_append,SATBounds.writeNat_length]; omega

private theorem empty_cert (s : Sign) (tie b : Bool) (rest : Word) :
    Balanced tie (first s) [] (b::rest) := by
  let ws := b::rest
  have pop : step (program tie) (eof s) (state [] ws)=.inr (stop tie,state [] rest) := by
    cases b <;> exact congrArg (fun r => Sum.inr (stop tie,r)) (dir_set _ _ _)
  exact ⟨3,_,by simp, .next (congrArg (fun r => Sum.inr (eof s,r)) (cert_set [] ws []))
    (.next pop (.halt rfl))⟩

theorem malformed (tie : Bool) (s : Sign) (js : List (Fin 4)) (w : Word)
    (bad : complete (3*js.length) w=false) :
    ∃ t R,t≤2*js.length+w.length+3 ∧
      Exec (program tie) (first s) (state (js.flatMap bits) w) t (tie,R) := by
  induction js generalizing w s with
  | nil =>
    cases w with
    | nil => simp [complete] at bad
    | cons b rest => simpa [Balanced] using empty_cert s tie b rest
  | cons j js ih =>
    let cs := js.flatMap bits
    have len : cs.length=2*js.length := by
      dsimp [cs]
      have sz (i : Fin 4) : (bits i).length=2 := by fin_cases i <;> rfl
      simp [List.length_flatMap,sz,Nat.mul_comm]
    let init := if j=3 then (0 : Sign) else s
    have bad' : complete (3*js.length+2+1) w=false := by simpa [Nat.mul_add] using bad
    have start : Balanced tie (field init j 0 0) cs w := by
      apply skip tie init j 0 cs w _ bad'
      intro a tail no
      change Balanced tie (field _ j 1 0) cs tail
      apply skip tie _ j 1 cs tail _ no
      intro b rest no'
      change Balanced tie (field _ j 2 0) cs rest
      apply skip tie _ j 2 cs rest _ no'
      intro c rem badRem
      change Balanced tie (first _) cs rem
      simpa only [Balanced,len] using ih _ rem badRem
    obtain ⟨t,R,lim,run⟩ := start
    have two := read_digit tie s j cs w run
    refine ⟨_,_,?_,two⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchMalformed
