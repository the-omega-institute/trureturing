/- GID: D5/S3/Arith/Miller/WordPower
   generality: G
   mirror-B: D5/B/S3/Arith/Miller/WordPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact framed execution of binary modular powering on the word RAM. -/
import D5.S0.Computability.WordRam.Machine
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
Binary modular powering on the word RAM, with an exact instruction count and caller frame.
The private run-composition helper adapts Lax13Proofs/Machine.lean:236-244 from
lax-archive/lax-submissions at 92ae2d6275d09b856c02d6f851755590fdcb30ed by unfolding run.
Source and license mapping: Library/Computability/lax2026wordram.md.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Miller.WordPower

open Lax13.Ram

/-- Modular-power code, with the continuation starting at instruction twenty. -/
def code : Program := [
  .jzero 2 20, .and 7 2 0, .jzero 7 14,
  .mul 3 3 4, .div 5 3 1, .mul 5 5 1, .sub 3 3 5,
  .mul 4 4 4, .div 5 4 1, .mul 5 5 1, .sub 4 4 5,
  .div 2 2 6, .jump 7]

private def cost (e : ℕ) : ℕ := 9 * e.size + 4 * e.bits.count true

def Ready (n e y x : ℕ) (s : State) : Prop :=
  s.pc = 7 ∧ s.mem 0 = 1 ∧ s.mem 1 = n ∧ s.mem 2 = e ∧
    s.mem 3 = y ∧ s.mem 4 = x ∧ s.mem 6 = 2

/-- The block preserves tapes and every cell outside its five scratch registers. -/
def Frame (s f : State) : Prop :=
  f.inp = s.inp ∧ f.out = s.out ∧
    ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 7 → f.mem i = s.mem i

private theorem run_add (w : ℕ) (p : Program) (a b : ℕ) (s : State) :
    run w p (a + b) s = (run w p a s).bind (run w p b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => simp only [Nat.succ_add, run, ih, Option.bind_assoc]

set_option maxHeartbeats 1000000 in
private theorem round (front tail : Program) (hp : front.length = 7) (w n e y x : ℕ) (s : State) (b : Bool)
    (hn : 2 ≤ n) (hwidth : n * n ≤ 2 ^ w) (haddr : 8 ≤ 2 ^ w)
    (he : e < 2 ^ w) (hy : y < n) (hx : x < n)
    (hz : e ≠ 0) (hbit : e % 2 = b.toNat) (hs : Ready n e y x s) :
    ∃ s', run w (front ++ code ++ tail) (if b then 13 else 9) s = some s' ∧
      Ready n (e / 2) (if b then y * x % n else y) (x * x % n) s' ∧
      Frame s s' := by
  rcases hs with ⟨hpc, hzero, hone, htwo, hthree, hfour, hsix⟩
  have hnfit : n < 2 ^ w := by nlinarith
  have hxy : y * x < 2 ^ w := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hy) (Nat.succ_le_of_lt hx)
    nlinarith
  have hxx : x * x < 2 ^ w := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hx) (Nat.succ_le_of_lt hx)
    nlinarith
  have hxyq : y * x / n * n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) hxy
  have hxxq : x * x / n * n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) hxx
  have hxydiv : y * x / n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hxy
  have hxxdiv : x * x / n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hxx
  have hexp : e / 2 < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) he
  have hyfit : y < 2 ^ w := lt_trans hy hnfit
  have hxfit : x < 2 ^ w := lt_trans hx hnfit
  have hxyr : y * x % n < 2 ^ w := lt_trans (Nat.mod_lt _ (by omega)) hnfit
  have hxxr : x * x % n < 2 ^ w := lt_trans (Nat.mod_lt _ (by omega)) hnfit
  have idx (i : ℕ) (hi : i < 8) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  have hrem (a : ℕ) : a - a / n * n = a % n := by
    have : a % n + a / n * n = a := by
      simpa [Nat.mul_comm] using Nat.mod_add_div a n
    omega
  cases b <;>
    simp [run, step, code, List.getElem?_append, hp, Instr.effect, setCell, Ready, Frame,
      hpc, hzero, hone, htwo, hthree, hfour, hsix, hz, hbit,
      idx 0, idx 1, idx 2, idx 3, idx 4, idx 5, idx 6, idx 7,
      Nat.mod_eq_of_lt hnfit, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hyfit,
      Nat.mod_eq_of_lt hxfit, Nat.mod_eq_of_lt hxy, Nat.mod_eq_of_lt hxx,
      Nat.mod_eq_of_lt hxyq, Nat.mod_eq_of_lt hxxq, Nat.mod_eq_of_lt hxydiv,
      Nat.mod_eq_of_lt hxxdiv, Nat.mod_eq_of_lt hexp, Nat.mod_eq_of_lt hxyr,
      Nat.mod_eq_of_lt hxxr, Nat.and_one_is_mod, hrem] <;>
    intro i h2 h3 h4 h5 h7 <;> simp [h2, h3, h4, h5, h7]

private theorem loop (e : ℕ) :
    ∀ (front tail : Program), front.length = 7 → ∀ (w n y x : ℕ) (s : State),
      2 ≤ n → n * n ≤ 2 ^ w → 8 ≤ 2 ^ w → e < 2 ^ w →
      y < n → x < n → Ready n e y x s →
      ∃ f, run w (front ++ code ++ tail) (cost e + 1) s = some f ∧
        f.pc = 20 ∧ f.mem 2 = 0 ∧ f.mem 3 = y * x ^ e % n ∧ Frame s f := by
  induction e using Nat.binaryRec' with
  | zero =>
    intro front tail hp w n y x s hn hwidth haddr he hy hx hs
    rcases hs with ⟨hpc, hzero, hone, htwo, hthree, hfour, hsix⟩
    have hyfit : y < 2 ^ w := by nlinarith
    have idx (i : ℕ) (hi : i < 8) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
    simp [cost, run, step, code, List.getElem?_append, hp, Instr.effect, setCell, hpc, htwo, Frame,
      hthree, idx 2 (by omega), idx 3 (by omega), Nat.mod_eq_of_lt hyfit,
      Nat.mod_eq_of_lt hy]
  | bit b e hb ih =>
    intro front tail hp w n y x s hn hwidth haddr he hy hx hs
    have hz : Nat.bit b e ≠ 0 := Nat.bit_ne_zero_iff.mpr hb
    obtain ⟨s', hround, hready, hframe⟩ := round front tail hp w n (Nat.bit b e) y x s b hn
      hwidth haddr he hy hx hz (Nat.bit_mod_two b e) hs
    have hhalf : Nat.bit b e / 2 = e := Nat.bit_div_two b e
    rw [hhalf] at hready
    have hefit : e < 2 ^ w := by
      have := Nat.div_le_self (Nat.bit b e) 2
      omega
    have hy' : (if b then y * x % n else y) < n := by
      cases b with
      | false => exact hy
      | true => exact Nat.mod_lt _ (by omega)
    have hx' : x * x % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨f, hf, hpc, hezero, hfval, hfFrame⟩ :=
      ih front tail hp w n _ _ s' hn hwidth haddr hefit hy' hx' hready
    have hcost : cost (Nat.bit b e) = (if b then 13 else 9) + cost e := by
      unfold cost
      rw [Nat.size_bit hz, Nat.bits_append_bit e b hb]
      cases b <;> simp <;> omega
    refine ⟨f, ?_, hpc, hezero, ?_, ?_⟩
    · rw [hcost, Nat.add_assoc, run_add, hround]
      exact hf
    · rw [hfval]
      have hpow : (x * x % n) ^ e % n = x ^ (2 * e) % n := by
        rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
      cases b with
      | false =>
        change y * (x * x % n) ^ e % n = y * x ^ (2 * e) % n
        rw [Nat.mul_mod y _ n, hpow, ← Nat.mul_mod]
      | true =>
        change (y * x % n) * (x * x % n) ^ e % n = y * x ^ (2 * e + 1) % n
        rw [Nat.mul_mod (y * x % n) _ n, hpow, Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        rw [pow_succ]
        ac_rfl
    · rcases hframe with ⟨hinp, hout, hmem⟩
      rcases hfFrame with ⟨hinp', hout', hmem'⟩
      exact ⟨hinp'.trans hinp, hout'.trans hout,
        fun i h2 h3 h4 h5 h7 => (hmem' i h2 h3 h4 h5 h7).trans (hmem i h2 h3 h4 h5 h7)⟩

/-- The power block reaches any continuation with its exact cost and preserved caller frame. -/
theorem block_runs (front tail : Program) (hp : front.length = 7) (w n e y x : ℕ) (s : State)
    (hn : 2 ≤ n) (he : e < 2 ^ w) (hy : y < n) (hx : x < n)
    (hw : 2 * n.size ≤ w) (hs : Ready n e y x s) :
    ∃ f, run w (front ++ code ++ tail) (9 * e.size + 4 * e.bits.count true + 1) s = some f ∧
      f.pc = 20 ∧ f.mem 2 = 0 ∧ f.mem 3 = y * x ^ e % n ∧ Frame s f := by
  have hsize : 2 ≤ n.size := by
    have := Nat.lt_size.mpr (show 2 ^ 1 ≤ n by simpa using hn)
    omega
  have haddr : 8 ≤ 2 ^ w := by
    have hw4 : 4 ≤ w := by omega
    have hpow : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw4
    exact (by decide : 8 ≤ 2 ^ 4).trans hpow
  have hwidth : n * n ≤ 2 ^ w := by
    calc
      n * n ≤ 2 ^ n.size * 2 ^ n.size := Nat.mul_le_mul
        (Nat.le_of_lt (Nat.lt_size_self n)) (Nat.le_of_lt (Nat.lt_size_self n))
      _ = 2 ^ (2 * n.size) := by rw [two_mul, pow_add]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  exact loop e front tail hp w n y x s hn hwidth haddr he hy hx hs

end D5.S3.Arith.Miller.WordPower
