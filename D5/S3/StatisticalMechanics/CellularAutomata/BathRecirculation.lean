/- GID: D5/S3/StatisticalMechanics/CellularAutomata/BathRecirculation
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/BathRecirculation
   mirror-E: none(waiver:symbolic-bit-routing)
   anchors: []
   utility: none
   digest: At the first ring wrap, the first outgoing chunk determines exactly how the gate update differs from an external clamp. -/

import D5.S3.StatisticalMechanics.CellularAutomata.UniformBathRows

/-!
# First bath recirculation

At step seventeen the learner reads the chunk written at step one. Comparing
its gate output with the same step from the same state with an externally
specified input isolates the effect of recirculation on every selected row.
-/

namespace BathRecirculation

open UniformBathRows

set_option autoImplicit false

/-- A continuously clamped external bath acts only on the gate tables here. -/
def clampGates (law g : Gates) (e bath : BitVec 3) : Gates :=
  fun a => (learn (bitAt (law a) (slot e a)) (slot e a) (g a) (lane bath a)).1

private theorem chunk_push_below_top (r : BitVec 48) (b : BitVec 3) (i : Nat) (hi : i < 15) :
    chunk (push r b) i = chunk r (i + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have below : 3 * i + j < 45 := by omega
  simp only [chunk, push, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  simp [below, show 3 + (3 * i + j) = 3 * (i + 1) + j by omega]

private theorem top_chunk_after_shifts (law : Gates) (st : State) (n : Nat) (hn : n ≤ 15) :
    chunk (run law st n).ring (15 - n) = outgoing st.ring := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change chunk (push _ _) (15 - (n + 1)) = _
    rw [chunk_push_below_top _ _ _ (by omega), show 15 - (n + 1) + 1 = 15 - n by omega]
    exact ih (by omega)

private theorem run_shift (law : Gates) (st : State) (n : Nat) :
    run law st (n + 1) = run law (run law st 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step law (run law st (n + 1)) = step law (run law (run law st 1) n)
    rw [ih]

private theorem flash_xor (s : BitVec 2) (x y : BitVec 1) :
    flash s (x ^^^ y) = flash s x ^^^ flash s y := by
  decide +revert +kernel

/-- Compare the gate state at the first recirculating step with an update on the same
    pre-step state that instead supplies an external chunk `bath`. Only the selected row
    on each axis can differ, by the lane-wise XOR of the returned and externally supplied
    chunks. The returned chunk is the one placed at the top of the ring at tick one. -/
theorem first_wrap_gate_delta (law : Gates) (initial : State) :
    let after := run law initial
    let prior := after 16
    let returned := outgoing (after 1).ring
    incoming prior.ring = returned ∧
    ∀ (bath : BitVec 3) (a : Axis),
      let s := slot prior.e a
      (after 17).g a ^^^ clampGates law prior.g prior.e bath a = flash s (lane (returned ^^^ bath) a) := by
  dsimp only
  have returned : incoming (run law initial 16).ring = outgoing (run law initial 1).ring := by
    rw [show (16 : Nat) = 15 + 1 by rfl, run_shift]
    exact top_chunk_after_shifts law (run law initial 1) 15 (by decide)
  refine ⟨returned, fun bath a => ?_⟩
  let prior := run law initial 16
  let s := slot prior.e a
  let y := bitAt (law a) s
  let r := outgoing (run law initial 1).ring
  change (learn y s (prior.g a) (lane (incoming prior.ring) a)).1 ^^^
      (learn y s (prior.g a) (lane bath a)).1 = flash s (lane (r ^^^ bath) a)
  rw [show incoming prior.ring = r from returned]
  have cancel {w : Nat} (common x y : BitVec w) :
      (common ^^^ x) ^^^ (common ^^^ y) = x ^^^ y := by
    calc
      _ = (common ^^^ common) ^^^ (x ^^^ y) := by ac_rfl
      _ = _ := by simp
  simp only [learn, cancel, ← flash_xor]
  congr 1
  rw [BitVec.xor_comm (lane r a), BitVec.xor_comm (lane bath a), cancel]
  exact (BitVec.extractLsb'_xor (start := a.val) (len := 1)).symm

private theorem flash_read (s : BitVec 2) (out : BitVec 1) :
    bitAt (flash s out) s = out := by
  decide +revert +kernel

private theorem slot_surjective (a : Axis) (j : BitVec 2) :
    ∃ e : BitVec 3, slot e a = j := by
  decide +revert +kernel

/-- Exactly the bath-adjusted law is a fixed gate state under every stimulus.
    The cold clamp selects the true law and the all-ones clamp its complement. -/
theorem clamped_equilibrium_iff (law g : Gates) (bath : BitVec 3) :
    (∀ e : BitVec 3, clampGates law g e bath = g) ↔
      ∀ (a : Axis) (j : BitVec 2), bitAt (g a) j = bitAt (law a) j ^^^ lane bath a := by
  constructor
  · intro stable a j
    obtain ⟨e, he⟩ := slot_surjective a j
    have h := congrFun (stable e) a
    change (learn (bitAt (law a) (slot e a)) (slot e a) (g a) (lane bath a)).1 = g a at h
    rw [he] at h
    have zeroFlash : flash j (lane bath a ^^^ (bitAt (law a) j ^^^ bitAt (g a) j)) = 0#4 := by
      have hg := congrArg (fun x : BitVec 4 => g a ^^^ x) h
      change g a ^^^ (g a ^^^ flash j (lane bath a ^^^ (bitAt (law a) j ^^^ bitAt (g a) j))) =
        g a ^^^ g a at hg
      simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using hg
    have zero := congrArg (fun x => bitAt x j) zeroFlash
    rw [flash_read] at zero
    have delta : (bitAt (law a) j ^^^ lane bath a) ^^^ bitAt (g a) j = 0#1 := calc
      _ = lane bath a ^^^ (bitAt (law a) j ^^^ bitAt (g a) j) := by ac_rfl
      _ = 0#1 := by simpa [bitAt] using zero
    have hg := congrArg (fun x : BitVec 1 => (bitAt (law a) j ^^^ lane bath a) ^^^ x) delta
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] using hg
  · intro target e
    funext a
    dsimp [clampGates, learn]
    rw [target]
    have zero (x y : BitVec 1) : x ^^^ (y ^^^ (y ^^^ x)) = 0#1 := by
      rw [← BitVec.xor_assoc y, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_self]
    rw [zero]
    simp [flash]

end BathRecirculation
