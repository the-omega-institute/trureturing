/- GID: D5/S3/Arith/Miller/WordInput
   generality: G
   mirror-B: D5/B/S3/Arith/Miller/WordInput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Single-input Miller preprocessing and capped residue-test execution. -/
import D5.S3.Arith.Miller.WordTape
import Mathlib.Data.Nat.PadicValNat

/-! Odd-part extraction, binary-size measurement and bounded Miller testing from one input. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Miller.WordInput

open Lax13.Ram

private def inputCode : Program := [
  .read 1, .set 0 1, .set 6 2, .sub 12 1 0, .jump 7,
  .div 12 12 6, .add 13 13 0,
  .and 3 12 0, .jzero 3 5,
  .add 14 13 6, .div 5 12 6,
  .jzero 5 15, .div 5 5 6, .add 14 14 0, .jump 11,
  .set 4 2, .set 11 2, .sub 8 1 0,
  .add 2 12 5, .add 9 13 5, .jump 65]

/-- Compute the odd part and valuation of n-1, test the capped bases, and write the flag. -/
def program : Program :=
  inputCode ++ WordLoop.program.map (WordTape.relocate 21 76) ++ [.write 10, .halt]

private def Frame (writes : List ℕ) (s f : State) : Prop :=
  f.inp = s.inp ∧ f.out = s.out ∧ ∀ i, i ∉ writes → f.mem i = s.mem i

private theorem strip_run (r : ℕ) (tail : Program) (w e a : ℕ) (s : State)
    (haddr : 15 ≤ 2 ^ w) (he : e % 2 = 1) (hfit : 2 ^ r * e < 2 ^ w)
    (ha : a + r < 2 ^ w) (hpc : s.pc = 7) (h0 : s.mem 0 = 1)
    (h6 : s.mem 6 = 2) (h12 : s.mem 12 = 2 ^ r * e) (h13 : s.mem 13 = a) :
    ∃ f, run w (inputCode ++ tail) (4 * r + 2) s = some f ∧
      f.pc = 9 ∧ f.mem 3 = 1 ∧ f.mem 12 = e ∧ f.mem 13 = a + r ∧
      Frame [3, 12, 13] s f := by
  induction r generalizing a s with
  | zero =>
    have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
    simp only [pow_zero, one_mul] at h12
    simp [run, step, inputCode, List.getElem?_append, Instr.effect, setCell,
      hpc, h0, h12, he, Nat.and_one_is_mod, Frame,
      idx 0, idx 3, idx 12, Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega), h13]
  | succ r ih =>
    have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
    have hdouble : 2 ^ (r + 1) * e = 2 * (2 ^ r * e) := by
      rw [pow_succ]
      ac_rfl
    have hhalf : 2 ^ (r + 1) * e / 2 = 2 ^ r * e := by omega
    have hmod : 2 ^ (r + 1) * e % 2 = 0 := by omega
    have hfit' : 2 ^ r * e < 2 ^ w := by omega
    have ha' : a + 1 < 2 ^ w := by omega
    have hround : ∃ g, run w (inputCode ++ tail) 4 s = some g ∧
        g.pc = 7 ∧ g.mem 12 = 2 ^ r * e ∧ g.mem 13 = a + 1 ∧
        Frame [3, 12, 13] s g := by
      simp [run, step, inputCode, List.getElem?_append, Instr.effect, setCell,
        hpc, h0, h6, h12, h13, Nat.and_one_is_mod, hmod, hhalf, Frame,
        idx 0, idx 3, idx 6, idx 12, idx 13,
        Nat.mod_eq_of_lt hfit', Nat.mod_eq_of_lt ha']
      intro i hi
      simp_all
    obtain ⟨g, hg, hgpc, hg12, hg13, hsg⟩ := hround
    obtain ⟨f, hf, hfpc, hf3, hf12, hf13, hgf⟩ := ih a.succ g hfit' (by omega)
      hgpc ((hsg.2.2 0 (by decide)).trans h0)
      ((hsg.2.2 6 (by decide)).trans h6) hg12 (by simpa using hg13)
    refine ⟨f, ?_, hfpc, hf3, hf12, ?_, hgf.1.trans hsg.1,
      hgf.2.1.trans hsg.2.1, fun i hi => (hgf.2.2 i hi).trans (hsg.2.2 i hi)⟩
    · rw [show 4 * (r + 1) + 2 = 4 + (4 * r + 2) by omega,
        WordPower.run_add, hg, Option.bind_some]
      exact hf
    · omega

private theorem size_run (q : ℕ) : ∀ (tail : Program) (w c : ℕ) (s : State),
    15 ≤ 2 ^ w → q < 2 ^ w → c + q.size < 2 ^ w →
    s.pc = 11 → s.mem 0 = 1 → s.mem 6 = 2 → s.mem 5 = q → s.mem 14 = c →
    ∃ f, run w (inputCode ++ tail) (4 * q.size + 1) s = some f ∧
      f.pc = 15 ∧ f.mem 5 = 0 ∧ f.mem 14 = c + q.size ∧ Frame [5, 14] s f := by
  induction q using Nat.binaryRec' with
  | zero =>
    intro tail w c s haddr hfit hc hpc h0 h6 h5 h14
    simp [run, step, inputCode, List.getElem?_append, Instr.effect, hpc, h5, h14,
      Nat.mod_eq_of_lt (show 5 < 2 ^ w by omega), Frame]
  | bit b q hb ih =>
    intro tail w c s haddr hfit hc hpc h0 h6 h5 h14
    have hz : Nat.bit b q ≠ 0 := Nat.bit_ne_zero_iff.mpr hb
    have hsize := Nat.size_bit hz
    have hhalf : Nat.bit b q / 2 = q := Nat.bit_div_two b q
    have hfit' : q < 2 ^ w := by have := Nat.div_le_self (Nat.bit b q) 2; omega
    have hc' : c + 1 < 2 ^ w := by omega
    have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
    have hround : ∃ g, run w (inputCode ++ tail) 4 s = some g ∧
        g.pc = 11 ∧ g.mem 5 = q ∧ g.mem 14 = c + 1 ∧ Frame [5, 14] s g := by
      simp [run, step, inputCode, List.getElem?_append, Instr.effect, setCell,
        hpc, h0, h6, h5, h14, hz, hhalf, Frame,
        idx 0, idx 5, idx 6, idx 14,
        Nat.mod_eq_of_lt hfit', Nat.mod_eq_of_lt hc']
      intro i hi
      simp_all
    obtain ⟨g, hg, hgpc, hg5, hg14, hsg⟩ := hround
    obtain ⟨f, hf, hfpc, hf5, hf14, hgf⟩ := ih tail w (c + 1) g haddr hfit' (by omega)
      hgpc ((hsg.2.2 0 (by decide)).trans h0)
      ((hsg.2.2 6 (by decide)).trans h6) hg5 hg14
    refine ⟨f, ?_, hfpc, hf5, ?_, hgf.1.trans hsg.1,
      hgf.2.1.trans hsg.2.1, fun i hi => (hgf.2.2 i hi).trans (hsg.2.2 i hi)⟩
    · rw [show 4 * (Nat.bit b q).size + 1 = 4 + (4 * q.size + 1) by omega,
        WordPower.run_add, hg, Option.bind_some]
      exact hf
    · omega

set_option maxHeartbeats 1000000 in
private theorem input_run (w n e k b : ℕ)
    (hnfit : n < 2 ^ w) (he : e % 2 = 1) (hefit : e < 2 ^ w)
    (hdecomp : 2 ^ k * e = n - 1) (hsize : e.size = (e / 2).size + 1)
    (hb : b = e.size + k + 1) (hbfit : b < 2 ^ w) (haddr : 15 ≤ 2 ^ w) :
    ∃ g, run w program (4 * b + 8) (initState [n]) = some g ∧ g.pc = 65 ∧
      WordLoop.Initialized n e k b { g with pc := 44 } ∧ g.inp = [] ∧ g.out = [] := by
  let tail := WordLoop.program.map (WordTape.relocate 21 76) ++ [.write 10, .halt]
  have hp : program = inputCode ++ tail := List.append_assoc _ _ _
  have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  have hkfit : k < 2 ^ w := by omega
  have hk2fit : k + 2 < 2 ^ w := by omega
  have hhalf_fit : e / 2 < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hefit
  have hstart : ∃ s, run w program 5 (initState [n]) = some s ∧
      s.pc = 7 ∧ s.mem 0 = 1 ∧ s.mem 1 = n ∧ s.mem 6 = 2 ∧
      s.mem 12 = n - 1 ∧ s.mem 13 = 0 ∧ s.inp = [] ∧ s.out = [] := by
    simp [hp, run, step, inputCode, List.getElem?_append, Instr.effect, setCell,
      initState, idx 0, idx 1, idx 6, idx 12, idx 13,
      Nat.mod_eq_of_lt hnfit, Nat.mod_eq_of_lt (show n - 1 < 2 ^ w by omega),
      Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega),
      Nat.mod_eq_of_lt (show 2 < 2 ^ w by omega)]
  obtain ⟨s, hs, hspc, hs0, hs1, hs6, hs12, hs13, hsin, hsout⟩ := hstart
  obtain ⟨g, hg, hgpc, hg3, hg12, hg13, hsg⟩ := strip_run k tail w e 0 s
    haddr he (by omega) (by omega) hspc hs0 hs6 (hs12.trans hdecomp.symm) hs13
  simp only [zero_add] at hg13
  have hg0 := (hsg.2.2 0 (by decide)).trans hs0
  have hg1 := (hsg.2.2 1 (by decide)).trans hs1
  have hg6 := (hsg.2.2 6 (by decide)).trans hs6
  have hmid : ∃ h, run w program 2 g = some h ∧
      h.pc = 11 ∧ h.mem 5 = e / 2 ∧ h.mem 14 = k + 2 ∧ Frame [5, 14] g h := by
    simp [hp, run, step, inputCode, List.getElem?_append, Instr.effect, setCell,
      hgpc, hg6, hg12, hg13, Frame, idx 5, idx 6, idx 12, idx 13, idx 14,
      Nat.mod_eq_of_lt hk2fit, Nat.mod_eq_of_lt hhalf_fit]
    intro i hi
    simp_all
  obtain ⟨h, hh, hhpc, hh5, hh14, hgh⟩ := hmid
  have hh0 := (hgh.2.2 0 (by decide)).trans hg0
  have hh6 := (hgh.2.2 6 (by decide)).trans hg6
  obtain ⟨j, hj, hjpc, hj5, hj14, hhj⟩ := size_run (e / 2) tail w (k + 2) h
    haddr hhalf_fit (by omega) hhpc hh0 hh6 hh5 hh14
  have hj0 := (hhj.2.2 0 (by decide)).trans hh0
  have hj1 := (hhj.2.2 1 (by decide)).trans ((hgh.2.2 1 (by decide)).trans hg1)
  have hj3 := (hhj.2.2 3 (by decide)).trans ((hgh.2.2 3 (by decide)).trans hg3)
  have hj6 := (hhj.2.2 6 (by decide)).trans hh6
  have hj12 := (hhj.2.2 12 (by decide)).trans ((hgh.2.2 12 (by decide)).trans hg12)
  have hj13 := (hhj.2.2 13 (by decide)).trans ((hgh.2.2 13 (by decide)).trans hg13)
  have hjb : j.mem 14 = b := by omega
  have hfinish : ∃ f, run w program 6 j = some f ∧ f.pc = 65 ∧
      WordLoop.Initialized n e k b { f with pc := 44 } ∧ Frame [2, 4, 8, 9, 11] j f := by
    simp [hp, run, step, inputCode, List.getElem?_append, Instr.effect, setCell,
      WordLoop.Initialized, Frame, hjpc, hj0, hj1, hj3, hj5, hj6, hj12, hj13, hjb,
      idx 0, idx 1, idx 2, idx 3, idx 4, idx 5, idx 6, idx 8, idx 9,
      idx 11, idx 12, idx 13, idx 14,
      Nat.mod_eq_of_lt (show 2 < 2 ^ w by omega),
      Nat.mod_eq_of_lt (show n - 1 < 2 ^ w by omega),
      Nat.mod_eq_of_lt hefit, Nat.mod_eq_of_lt hkfit]
    intro i hi
    simp_all
  obtain ⟨f, hf, hfpc, hinit, hjf⟩ := hfinish
  refine ⟨f, ?_, hfpc, hinit, ?_, ?_⟩
  · rw [show 4 * b + 8 = 5 + (4 * k + 2) + 2 + (4 * (e / 2).size + 1) + 6 by omega,
      WordPower.run_add, WordPower.run_add, WordPower.run_add, WordPower.run_add,
      hs, Option.bind_some]
    rw [hp] at hh hf ⊢
    rw [hg, Option.bind_some, hh, Option.bind_some, hj, Option.bind_some]
    exact hf
  · exact hjf.1.trans (hhj.1.trans (hgh.1.trans (hsg.1.trans hsin)))
  · exact hjf.2.1.trans (hhj.2.1.trans (hgh.2.1.trans (hsg.2.1.trans hsout)))

/-- One-input execution computes canonical preprocessing, a least rejection, and its step bound. -/
theorem single_input_runs (w n : ℕ) (hn : 3 ≤ n) (hw : 2 * ((n - 1).size + 1) ≤ w) :
    let e := (n - 1).divMaxPow 2
    let k := padicValNat 2 (n - 1)
    let b := (n - 1).size + 1
    let B := min n (16 * (b + 2) ^ 2) - 1
    let N := min n (16 * (b + 2) ^ 2) - 2
    let Q := 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)
    ∃ U f, run w program U (initState [n]) = some f ∧
      step w program f = none ∧ f.inp = [] ∧ f.out = [f.mem 10] ∧
      f.mem 12 = e ∧ f.mem 13 = k ∧ WordLoop.Outcome n e k 2 B f ∧
      U ≤ N * (Q + 10) + 4 * b + 19 := by
  dsimp only
  let e := (n - 1).divMaxPow 2
  let k := padicValNat 2 (n - 1)
  let b := (n - 1).size + 1
  have hdecomp : 2 ^ k * e = n - 1 := Nat.pow_padicValNat_mul_divMaxPow 2 (n - 1)
  have he0 : e ≠ 0 := by intro hz; simp only [hz, Nat.mul_zero] at hdecomp; omega
  have hepos : 0 < e := Nat.pos_of_ne_zero he0
  have heodd : e % 2 = 1 := by
    have hnd : ¬ 2 ∣ e := Nat.not_dvd_divMaxPow (by decide) (by omega)
    have hne : e % 2 ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hnd
    have := Nat.mod_lt e (by decide : 0 < 2)
    omega
  have hsize : (n - 1).size = e.size + k := by
    have hs := Nat.size_shiftLeft he0 k
    have hm : e <<< k = n - 1 := by rw [Nat.shiftLeft_eq_mul_pow, Nat.mul_comm, hdecomp]
    rwa [hm] at hs
  have hhalf : e.size = (e / 2).size + 1 := by
    have hz : Nat.bit e.bodd e.div2 ≠ 0 := by simpa only [Nat.bit_bodd_div2] using he0
    simpa only [Nat.bit_bodd_div2, Nat.div2_val, Nat.succ_eq_add_one] using Nat.size_bit hz
  have hb : b = e.size + k + 1 := by dsimp [b]; omega
  have hb3 : 3 ≤ b := by
    have := Nat.lt_size.mpr (show 2 ^ 1 ≤ n - 1 by omega)
    dsimp [b]
    omega
  have hnB : n < 2 ^ b := by
    have hmfit := Nat.lt_size_self (n - 1)
    have hp := Nat.two_pow_pos (n - 1).size
    dsimp [b]
    rw [pow_succ]
    omega
  have hbw : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
  have hnfit : n < 2 ^ w := lt_of_lt_of_le hnB hbw
  have hbfit : b < 2 ^ w := lt_of_lt_of_le Nat.lt_two_pow_self hbw
  have hem : e ≤ n - 1 := by
    calc
      e ≤ 2 ^ k * e := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      _ = n - 1 := hdecomp
  have hefit : e < 2 ^ w := by omega
  have hkfit : k < 2 ^ w := by omega
  have haddr : 15 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show 6 ≤ w by dsimp [b] at *; omega)
    omega
  obtain ⟨g, hg, hgpc, hinit, hgin, hgout⟩ :=
    input_run w n e k b hnfit heodd hefit hdecomp hhalf hb hbfit haddr
  let s : State := { g with pc := 44 }
  have hgs : WordTape.lift 21 s = g := by cases g; simp_all [s, WordTape.lift]
  obtain ⟨T, f, hf, hfpc, _hf2, houtcome, hframe, hbound⟩ :=
    WordLoop.capped_loop_runs w n e k b s hn hnB hw hefit hkfit hinit
  have htransport : run w program T g = some (WordTape.lift 21 f) := by
    simpa only [program, hgs] using
      WordTape.run_relocate_success w 21 76 T inputCode WordLoop.program [.write 10, .halt]
        rfl s f hf
  have hfin : f.inp = [] := hframe.1.trans hgin
  have hfout : f.out = [] := hframe.2.1.trans hgout
  have hfe : f.mem 12 = e := (hframe.2.2 12 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinit.2.2.2.2.2.2.2.2.2.2.1
  have hfk : f.mem 13 = k := (hframe.2.2 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hinit.2.2.2.2.2.2.2.2.2.2.2.1
  have hbit : f.mem 10 = 0 ∨ f.mem 10 = 1 := by
    rcases houtcome with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hflagfit : f.mem 10 < 2 ^ w := by rcases hbit with h | h <;> omega
  have h64 : program[64]? = some (.jump 76) := rfl
  have h76 : program[76]? = some (.write 10) := rfl
  have h77 : program[77]? = some .halt := rfl
  let final : State := { f with pc := 77, out := [f.mem 10] }
  have hfinal : run w program 2 (WordTape.lift 21 f) = some final := by
    have hi : 10 % 2 ^ w = 10 := Nat.mod_eq_of_lt (by omega)
    simp [run, step, WordTape.lift, hfpc, h64, h76, Instr.effect, hi,
      Nat.mod_eq_of_lt hflagfit, hfout, final]
  refine ⟨4 * b + 8 + T + 2, final, ?_, ?_, hfin, rfl, hfe, hfk, houtcome, ?_⟩
  · rw [WordPower.run_add, WordPower.run_add, hg, Option.bind_some,
      htransport, Option.bind_some]
    exact hfinal
  · simp [step, final, h77, Instr.effect]
  · omega

end D5.S3.Arith.Miller.WordInput
