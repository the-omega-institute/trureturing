/- GID: D5/S0/Rewriting/TypedSKNormalizerReplay
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKNormalizerReplay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read the selected normal form through the same finite word-network replay as proof acceptance. -/

import D5.S0.Rewriting.TypedSKProofAcceptance
import D5.S0.Rewriting.TypedSKTerminal

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKNormalizerReplay

open D5.S0.Computability
open TypedSK (Ty Term HasType)
open TypedSKCodec (Bits encodeInput)
open TypedSK.Normalization (advance step?)
open TypedSKProofAcceptance (Target ReadError readRun)

/-- Use the physical entry of the fixed normalizer in verifier replay. -/
def target : Target 3596 := ⟨TypedSKSharedLoop.network, .registers 4⟩

def replay (Γ : List Ty) (t : Term) (fuel : Nat) : Except ReadError (Bool × Bits) :=
  readRun target fuel (encodeInput Γ t)

def Correct (Γ : List Ty) (t : Term) (read : Nat → Except ReadError (Bool × Bits)) : Prop :=
  ∀ a, HasType Γ t a →
    ∃ steps u time, advance steps t = some u ∧ step? u = none ∧ HasType Γ u a ∧
      (∀ m v, advance m t = some v → step? v = none → v = u) ∧
      0 < time ∧ ∀ fuel, read fuel =
        if time ≤ fuel then .ok (true, encodeInput Γ u) else .error .fuel

/-- All verifier fuel values observe the selected normal form at the same
physical threshold. The returned frame contains the original context. -/
theorem complete_replay (Γ : List Ty) (t : Term) : Correct Γ t (replay Γ t) := by
  obtain ⟨home, correct⟩ := TypedSKTerminal.terminal_run Γ t
  have entry : target.initial (encodeInput Γ t) =
      TypedSKSharedLoop.load (encodeInput Γ t) := home.symm
  intro a typed
  obtain ⟨steps, u, _, time, tape, path, normal, ht, unique, _, positive, _, output, _, exactRun⟩ :=
    correct a typed
  refine ⟨steps, u, time, path, normal, ht, unique, positive, ?_⟩
  intro fuel
  unfold replay readRun
  rw [entry]
  by_cases enough : time ≤ fuel
  · have observed := exactRun fuel
    rw [if_pos enough] at observed ⊢
    change WordNetwork.run target.program fuel
      (TypedSKSharedLoop.load (encodeInput Γ t)) =
      some (.inr (true, WordNetwork.encodeTape tape)) at observed
    rw [observed]
    change ((match WordNetwork.decodeTape (WordNetwork.encodeTape tape) with
      | none => Except.error ReadError.unreadableTape
      | some decoded => Except.ok (true, decoded.output)) : Except ReadError (Bool × Bits)) =
      Except.ok (true, encodeInput Γ u)
    rw [WordNetwork.decode_encode_tape]
    change Except.ok (true, tape.output) = .ok (true, encodeInput Γ u)
    rw [output]
  · have observed := exactRun fuel
    rw [if_neg enough] at observed ⊢
    change WordNetwork.run target.program fuel
      (TypedSKSharedLoop.load (encodeInput Γ t)) = none at observed
    rw [observed] <;> rfl

end D5.S0.Rewriting.TypedSKNormalizerReplay
