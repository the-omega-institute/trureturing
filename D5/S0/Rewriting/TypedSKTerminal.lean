/- GID: D5/S0/Rewriting/TypedSKTerminal
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKTerminal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shared SK word network returns the original context and the unique selected normal form. -/

import D5.S0.Rewriting.TypedSKSharedPass
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKTerminal

open D5.S0.Computability
open TypedSK (Term Ty HasType)
open TypedSKCodec (encodeInput decodeInput decodeInput_encodeInput)
open TypedSK.Normalization (advance step?)
open TypedSKSharedLoop (network load budget loop_run Observation)

private theorem unique {n m : Nat} {t u v : Term}
    (left : advance n t = some u) (stopLeft : step? u = none)
    (right : advance m t = some v) (stopRight : step? v = none) : u = v := by
  induction n generalizing m t with
  | zero =>
    have eq : t = u := Option.some.inj left
    subst t
    cases m with
    | zero => exact Option.some.inj right
    | succ m => rw [advance, stopLeft] at right; cases right
  | succ n ih =>
    cases m with
    | zero =>
      have eq : t = v := Option.some.inj right
      subst t
      rw [advance, stopRight] at left
      cases left
    | succ m =>
      rw [advance] at left right
      cases h : step? t with
      | none => rw [h] at left; cases left
      | some w =>
        rw [h] at left right
        exact ih left right

/-- The input format used in replay is the five-register home tape, with
the original bits on register zero and the four other registers empty. -/
def Home (word : List Bool) : Prop :=
  load word = ⟨Fin.castLE network.fits network.start,
    WordNetwork.encodeTape (Complexity.StackEncoding.homeTape (stacks := 4)
      (fun j : Fin 5 => if j = 0 then word else []))⟩

private theorem home (word : List Bool) : Home word := by
  have h : network.start = 0 := TypedSKSharedLoop.certificate.startZero
  unfold Home
  rw [h]
  rfl

def observe (Γ : List Ty) (t : Term) (fuel : Nat) : Observation :=
  WordNetwork.run network fuel (load (encodeInput Γ t))

private theorem retains (Γ : List Ty) (t : Term) {k fuel : Nat} (h : k ≤ fuel)
    {result : WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape)}
    (done : observe Γ t k = some result) : observe Γ t fuel = some result := by
  have before := (loop_run k (encodeInput Γ t)).1
  have after := (loop_run fuel (encodeInput Γ t)).1
  change observe Γ t k = _ at before
  change observe Γ t fuel = _ at after
  rw [done] at before
  rw [after]
  cases hs : Complexity.run TypedSKSharedLoop.original k
      (TypedSKSharedLoop.source (encodeInput Γ t)) with
  | none => rw [hs] at before; cases before
  | some out =>
    rw [hs] at before
    rw [Complexity.run_mono TypedSKSharedLoop.original h _ out hs]
    exact before.symm

/-- Extract the first actual observation from a sufficient budget. The
induction only inspects the earlier bounded run on the same configuration. -/
private theorem threshold {α : Type} (trace : Nat → Option α)
    (stable : ∀ {k fuel} {r : α}, k ≤ fuel → trace k = some r → trace fuel = some r)
    (bound : Nat) (out : α) (done : trace bound = some out) :
    ∃ time, time ≤ bound ∧ ∀ fuel, trace fuel = if time ≤ fuel then some out else none := by
  induction bound with
  | zero =>
    exact ⟨0, Nat.le_refl _, fun fuel => by
      rw [if_pos (Nat.zero_le _)]
      exact stable (Nat.zero_le _) done⟩
  | succ bound ih =>
    cases hs : trace bound with
    | none =>
      refine ⟨bound + 1, Nat.le_refl _, ?_⟩
      intro fuel
      by_cases h : bound + 1 ≤ fuel
      · rw [if_pos h]
        exact stable h done
      · rw [if_neg h]
        cases low : trace fuel with
        | none => rfl
        | some value =>
          have bad := stable (fuel := bound) (by omega) low
          rw [hs] at bad
          cases bad
    | some old =>
      have same : old = out := Option.some.inj ((stable (Nat.le_succ bound) hs).symm.trans done)
      subst old
      obtain ⟨time, le, exactRun⟩ := ih hs
      exact ⟨time, Nat.le_trans le (Nat.le_succ _), exactRun⟩

/-- The result includes the complete physical tape, the decoded object and
the exact fuel threshold. The upper bound is the usual stack simulation
budget for the realized stack run. -/
def Terminal (Γ : List Ty) (t : Term) (a : Ty) (trace : Nat → Observation) : Prop :=
  ∃ (steps : Nat) (u : Term) (stackTime time : Nat) (tape : Complexity.Tape),
    advance steps t = some u ∧ step? u = none ∧ HasType Γ u a ∧
    (∀ m v, advance m t = some v → step? v = none → v = u) ∧
    0 < stackTime ∧ 0 < time ∧ time ≤ budget (encodeInput Γ t) stackTime ∧
    tape.output = encodeInput Γ u ∧ decodeInput tape.output = some (Γ, u) ∧
    ∀ fuel, trace fuel =
      if time ≤ fuel then some (.inr (true, WordNetwork.encodeTape tape)) else none

def Correct (Γ : List Ty) (t : Term) (trace : Nat → Observation) : Prop :=
  Home (encodeInput Γ t) ∧ ∀ a, HasType Γ t a → Terminal Γ t a trace

/-- For the actual network, a well-typed source has a successful, readable
halt at a positive physical fuel threshold. The original context and the
unique normal form selected by the source strategy are both present. -/
theorem terminal_run (Γ : List Ty) (t : Term) : Correct Γ t (observe Γ t) := by
  refine ⟨home _, ?_⟩
  intro a typed
  obtain ⟨steps, u, path, normal, ht, stackTime, positive, complete⟩ :=
    (TypedSKSharedPass.pass_run Γ t).2 a typed
  have stack := complete stackTime
  rw [if_pos (Nat.le_refl _)] at stack
  let input := encodeInput Γ t
  let bound := budget input stackTime
  obtain ⟨tape, done, output⟩ := (loop_run bound input).2 stackTime
    (true, TypedSKRootRewrite.slots (encodeInput Γ u) [] [] [] []) stack (Nat.le_refl _)
  have result : tape.output = encodeInput Γ u := output
  obtain ⟨time, upper, exactRun⟩ := threshold (observe Γ t)
    (fun h hs => retains Γ t h hs) bound (.inr (true, WordNetwork.encodeTape tape)) done
  have pos : 0 < time := by
    cases time with
    | zero =>
      have impossible := exactRun 0
      rw [if_pos (Nat.le_refl _)] at impossible
      change (none : Observation) = some _ at impossible
      cases impossible
    | succ n => omega
  have decoded : decodeInput tape.output = some (Γ, u) :=
    (congrArg decodeInput result).trans (decodeInput_encodeInput Γ u)
  exact ⟨steps, u, stackTime, time, tape, path, normal, ht,
    fun _ _ hv stop => unique hv stop path normal, positive, pos, upper, result, decoded, exactRun⟩

end D5.S0.Rewriting.TypedSKTerminal
