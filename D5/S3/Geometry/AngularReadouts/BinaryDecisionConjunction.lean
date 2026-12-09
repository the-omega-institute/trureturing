/- GID: D5/S3/Geometry/AngularReadouts/BinaryDecisionConjunction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryDecisionConjunction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Single-tape polynomial-time tests on a common binary word can be combined by any fixed two-bit truth table. A halting decision becomes one output bit in two extra instructions. -/
import D5.S3.Geometry.AngularReadouts.FiniteControlBitScan
import D5.S0.Computability.BinaryMachine.DecisionComposition
import D5.S0.Computability.BinaryMachine.TransducerPair
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod

namespace D5.S3.Geometry.AngularReadouts.BinaryDecisionConjunction
set_option autoImplicit false

open Complexity

private abbrev Total (M : Machine) := M.states+1+3
private def old (M : Machine) (q : Fin (M.states+1)) : Fin (Total M) := finSumFinEquiv (.inl q)
private def exitState (M : Machine) (q : Fin 3) : Fin (Total M) := finSumFinEquiv (.inr q)

private def writer (M : Machine) : Machine where
  states := M.states+3
  start := old M M.start
  code q a := match (@finSumFinEquiv (M.states+1) 3).symm q with
    | .inl s => match M.code s a with
      | .halt b => .step .blank .left (exitState M (if b then 1 else 0))
      | .step v d t => .step v d (old M t)
    | .inr k => if k=2 then .halt true else .step (.bit (decide (k=1))) .stay (exitState M 2)

private def finalTape (b : Bool) (t : Tape) := ((t.write .blank).move .left).write (.bit b)
private theorem final_out (b : Bool) (t : Tape) : (finalTape b t).output=[b] := by
  obtain ⟨l,r⟩ := t
  cases l <;> rfl

private theorem exit_run (M : Machine) (b : Bool) (fuel : ℕ) (t : Tape) :
    run (writer M) (fuel+2) ⟨exitState M (if b then 1 else 0),(t.write .blank).move .left⟩=
      some (true,finalTape b t) := by
  cases b <;> simp [run,writer,exitState,finalTape,Tape.move]

private theorem write_run (M : Machine) (fuel : ℕ) (q : Fin (M.states+1)) (t out : Tape) (b : Bool)
    (hr : run M fuel ⟨q,t⟩=some (b,out)) :
    run (writer M) (fuel+2) ⟨old M q,t⟩=some (true,finalTape b out) := by
  induction fuel generalizing q t with
  | zero => simp [run] at hr
  | succ n ih =>
    cases h : M.code q t.read with
    | halt v =>
      simp only [run,h,Option.some.injEq,Prod.mk.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      rw [show n+1+2=(n+2)+1 by omega,run]
      simpa only [writer,old,Equiv.symm_apply_apply,h] using exit_run M v n t
    | step a d s =>
      simp only [run,h] at hr
      rw [show n+1+2=(n+2)+1 by omega,run]
      simpa only [writer,old,Equiv.symm_apply_apply,h] using ih s _ hr

theorem bit_output {f : Word → Bool} (hf : InP (fun xs => f xs=true)) :
    PolyTime (fun xs => [f xs]) := by
  obtain ⟨M,⟨c,k,time⟩,correct⟩ := hf
  obtain ⟨C,K,lim⟩ := (PolynomialBound.power c k).add (PolynomialBound.constant 2)
  refine ⟨writer M,C,K,fun xs => ?_⟩
  obtain ⟨t,b,out,ht,run⟩ := time xs
  have hb : b=f xs := by
    cases eq : f xs with
    | true =>
      obtain ⟨u,tape,h⟩ := (correct xs).1 eq
      exact congrArg Prod.fst (run_deterministic _ _ run h)
    | false =>
      cases b
      · rfl
      · exact Bool.noConfusion (eq.symm.trans ((correct xs).2 ⟨t,out,run⟩))
  exact ⟨t+2,finalTape b out,(Nat.add_le_add_right ht 2).trans (lim xs.length),
    write_run M t M.start _ _ b run,by rw [final_out,hb]⟩

/-- Both predicates see the entire original word. The resulting decider is total on all bitstrings. -/
theorem combine (op : Bool → Bool → Bool) {f g : Word → Bool}
    (hf : InP (fun xs => f xs=true)) (hg : InP (fun xs => g xs=true)) :
    InP (fun xs => op (f xs) (g xs)=true) := by
  let update (q : Bool × Bool) (v : Bool) := (q.2,v)
  let finish (q : Bool × Bool) := op q.1 q.2
  obtain ⟨M,time,correct⟩ := FiniteControlBitScan.in_p (false,false) update finish
  obtain ⟨N,bound,accept⟩ := DecisionComposition.preprocess
    (TransducerPair.polyTime_pair (bit_output hf) (bit_output hg)) M time
  refine ⟨N,bound,fun xs => ?_⟩
  rw [accept,←correct]
  rfl


end D5.S3.Geometry.AngularReadouts.BinaryDecisionConjunction
