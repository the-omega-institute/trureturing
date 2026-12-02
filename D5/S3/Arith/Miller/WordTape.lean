/- GID: D5/S3/Arith/Miller/WordTape
   generality: G
   mirror-B: D5/B/S3/Arith/Miller/WordTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tape input and output for capped Miller base enumeration. -/
import D5.S3.Arith.Miller.WordLoop

/-! A tape-level word-RAM program for the capped Miller residue tests. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Miller.WordTape

open Lax13.Ram

/-- Shift jump labels and redirect the original halt to a continuation. -/
def relocate (c exitPc : ℕ) : Instr → Instr
  | .jump l => .jump (c + l)
  | .jzero a l => .jzero a (c + l)
  | .halt => .jump exitPc
  | i => i

/-- Relocate the program counter without changing memory or either tape. -/
def lift (c : ℕ) (s : State) : State := { s with pc := c + s.pc }

private def inputCode : Program := [
  .read 1, .read 12, .read 13, .read 14,
  .set 0 1, .set 3 1, .set 4 2, .set 6 2, .set 11 2,
  .sub 8 1 0, .add 2 12 10, .add 9 13 10, .jump 57]

/-- Load four input words, enumerate capped bases, write the decision bit, and halt. -/
def program : Program :=
  inputCode ++ WordLoop.program.map (relocate 13 68) ++ [.write 10, .halt]

private theorem effect_relocate_success (w c exitPc : ℕ) (i : Instr) (s f : State)
    (h : i.effect w s = some f) :
    (relocate c exitPc i).effect w (lift c s) = some (lift c f) := by
  cases i <;> cases hinp : s.inp <;>
    simp_all [relocate, Instr.effect, lift, apply_ite, Nat.add_assoc]
  all_goals subst f
  all_goals (try split_ifs) <;> simp_all

private theorem step_relocate_success (w c exitPc : ℕ) (front p tail : Program)
    (hc : front.length = c) (s f : State) (h : step w p s = some f) :
    step w (front ++ p.map (relocate c exitPc) ++ tail) (lift c s) =
      some (lift c f) := by
  cases hfetch : p[s.pc]? with
  | none => simp [step, hfetch] at h
  | some i =>
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hfetch
    have heffect : i.effect w s = some f := by simpa [step, hfetch] using h
    have hlarge : (front ++ p.map (relocate c exitPc) ++ tail)[(lift c s).pc]? =
        some (relocate c exitPc i) := by
      change (front ++ p.map (relocate c exitPc) ++ tail)[c + s.pc]? = _
      rw [List.append_assoc]
      rw [List.getElem?_append_right (show front.length ≤ c + s.pc by omega)]
      rw [hc, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (show s.pc < (p.map (relocate c exitPc)).length by
        simpa only [List.length_map] using hi)]
      simp [hfetch]
    simpa only [step, hlarge, Option.bind_some] using
      effect_relocate_success w c exitPc i s f heffect

/-- Successful execution prefixes transport through relocation and halt redirection. -/
theorem run_relocate_success (w c exitPc t : ℕ) (front p tail : Program)
    (hc : front.length = c) (s f : State) (h : run w p t s = some f) :
    run w (front ++ p.map (relocate c exitPc) ++ tail) t (lift c s) =
      some (lift c f) := by
  induction t generalizing s f with
  | zero =>
    have hs : s = f := Option.some.inj h
    subst f
    rfl
  | succ t ih =>
    change (step w p s).bind (run w p t) = some f at h
    obtain ⟨g, hg, hgf⟩ := Option.bind_eq_some_iff.mp h
    rw [run, step_relocate_success w c exitPc front p tail hc s g hg, Option.bind_some]
    exact ih g f hgf

set_option maxHeartbeats 1000000 in
-- Thirteen concrete transitions expand nested memory updates.
private theorem input_run (w n e k b : ℕ)
    (hnfit : n < 2 ^ w) (he : e < 2 ^ w) (hk : k < 2 ^ w)
    (hbfit : b < 2 ^ w) (haddr : 15 ≤ 2 ^ w) :
    ∃ g, run w program 13 (initState [n, e, k, b]) = some g ∧ g.pc = 57 ∧
      WordLoop.Initialized n e k b { g with pc := 44 } ∧ g.inp = [] ∧ g.out = [] := by
  have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  have hsubfit : n - 1 < 2 ^ w := by omega
  simp [run, step, program, inputCode, Instr.effect, setCell,
    initState, WordLoop.Initialized,
    idx 0, idx 1, idx 2, idx 3, idx 4, idx 6, idx 8, idx 9, idx 10,
    idx 11, idx 12, idx 13, idx 14,
    Nat.mod_eq_of_lt hnfit, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hbfit, Nat.mod_eq_of_lt hsubfit]

/-- Execution from the input tape, binary output, first rejection, and a step bound. -/
theorem tape_runs (w n e k b : ℕ)
    (hn : 3 ≤ n) (hb : n < 2 ^ b) (hw : 2 * b ≤ w)
    (he : e < 2 ^ w) (hk : k < 2 ^ w) :
    let B := min n (16 * (b + 2) ^ 2) - 1
    let N := min n (16 * (b + 2) ^ 2) - 2
    let Q := 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)
    ∃ U f, run w program U (initState [n, e, k, b]) = some f ∧
      step w program f = none ∧ f.inp = [] ∧ f.out = [f.mem 10] ∧
      WordLoop.Outcome n e k 2 B f ∧ U ≤ N * (Q + 10) + 24 := by
  have hb2 : 2 ≤ b := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show b ≤ 1 by omega)
    omega
  have hbw : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hnfit : n < 2 ^ w := lt_of_lt_of_le hb hbw
  have hbfit : b < 2 ^ w := lt_of_lt_of_le Nat.lt_two_pow_self hbw
  have haddr : 15 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show 4 ≤ w by omega)
    omega
  obtain ⟨g, hg, hgpc, hinit, hgin, hgout⟩ :=
    input_run w n e k b hnfit he hk hbfit haddr
  let s : State := { g with pc := 44 }
  have hgs : lift 13 s = g := by
    cases g
    simp_all [s, lift]
  obtain ⟨T, f, hf, hfpc, _hf2, houtcome, hframe, hbound⟩ :=
    WordLoop.capped_loop_runs w n e k b s hn hb hw he hk hinit
  have htransport : run w program T g = some (lift 13 f) := by
    simpa only [program, hgs] using
      run_relocate_success w 13 68 T inputCode WordLoop.program [.write 10, .halt]
        rfl s f hf
  have hfin : f.inp = [] := hframe.1.trans hgin
  have hfout : f.out = [] := hframe.2.1.trans hgout
  have hbit : f.mem 10 = 0 ∨ f.mem 10 = 1 := by
    rcases houtcome with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hflagfit : f.mem 10 < 2 ^ w := by rcases hbit with h | h <;> omega
  have h56 : program[56]? = some (.jump 68) := rfl
  have h68 : program[68]? = some (.write 10) := rfl
  have h69 : program[69]? = some .halt := rfl
  let final : State := { f with pc := 69, out := [f.mem 10] }
  have hfinal : run w program 2 (lift 13 f) = some final := by
    have hi : 10 % 2 ^ w = 10 := Nat.mod_eq_of_lt (by omega)
    simp [run, step, lift, hfpc, h56, h68, Instr.effect, hi,
      Nat.mod_eq_of_lt hflagfit, hfout, final]
  refine ⟨13 + T + 2, final, ?_, ?_, hfin, rfl, houtcome, ?_⟩
  · rw [WordPower.run_add, WordPower.run_add, hg, Option.bind_some,
      htransport, Option.bind_some]
    exact hfinal
  · simp [step, final, h69, Instr.effect]
  · omega

end D5.S3.Arith.Miller.WordTape
