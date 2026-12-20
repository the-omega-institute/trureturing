/- GID: D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/NestedKleinWord
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact split and rejoin, ten-step rotation and fixed alternating seeds for the 60-bit nested word. -/

module

public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

public section

namespace NestedKleinWord

def mask60 : BitVec 64 := 0x0FFFFFFFFFFFFFFF

def zoom (w : BitVec 64) : BitVec 64 :=
  let low := w &&& mask60
  (((low <<< 6) &&& mask60) ||| (low >>> 54)) ^^^ mask60

def split (w : BitVec 64) (n : Nat) : BitVec 64 × BitVec 64 :=
  let k := 6 * (10 - n)
  ((w &&& mask60) >>> k, w &&& (((1 : BitVec 64) <<< k) - 1))

def rejoin (n : Nat) (chunks : BitVec 64 × BitVec 64) : BitVec 64 :=
  let k := 6 * (10 - n)
  ((chunks.1 <<< k) ||| chunks.2) &&& mask60

theorem rejoin_split (w : BitVec 64) (n : Nat) (hn : n ≤ 10) :
    rejoin n (split w n) = w &&& mask60 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  interval_cases n <;> interval_cases i <;>
    norm_num [rejoin, split, mask60, BitVec.getLsbD_ofNat, Nat.testBit,
      Nat.shiftRight_eq_div_pow, -BitVec.getLsbD_eq_getElem]

private theorem zoom_bit (w : BitVec 64) (i : Nat) (hi : i < 64) :
    (zoom w).getLsbD i =
      if i < 60 then !(w.getLsbD ((i + 54) % 60)) else false := by
  interval_cases i <;>
    norm_num [zoom, mask60, BitVec.getLsbD_ofNat, Nat.testBit,
      Nat.shiftRight_eq_div_pow, -BitVec.getLsbD_eq_getElem]

theorem zoom_ten (w : BitVec 64) : zoom^[10] w = w &&& mask60 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  interval_cases i <;>
    norm_num [Function.iterate_succ_apply', zoom_bit, mask60, BitVec.getLsbD_ofNat,
      Nat.testBit, Nat.shiftRight_eq_div_pow, -BitVec.getLsbD_eq_getElem]

/-- The low six bits are the seed, and the other nine slots alternate its polarity. -/
def alternating (seed : BitVec 6) : BitVec 64 :=
  let pair := (~~~seed) ++ seed
  (pair ++ pair ++ pair ++ pair ++ pair).zeroExtend 64

private theorem alternating_fixed (seed : BitVec 6) : zoom (alternating seed) = alternating seed := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  interval_cases i <;>
    norm_num [zoom_bit, alternating, BitVec.getLsbD_append, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      -BitVec.getLsbD_eq_getElem]

theorem all_iterations_fixed (count : Nat) (seed : BitVec 6) :
    zoom^[count] (alternating seed) = alternating seed := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', ih, alternating_fixed]

theorem fixed_word_iff (w : BitVec 64) :
    zoom w = w ↔ ∃ seed : BitVec 6, w = alternating seed := by
  constructor
  · intro h
    let seed := w.extractLsb' 0 6
    refine ⟨seed, ?_⟩
    have recur (x : BitVec 64) (hx : zoom x = x) (i : Nat) (hi : i < 64) :
        x.getLsbD i = if i < 60 then !(x.getLsbD ((i + 54) % 60)) else false := by
      rw [← zoom_bit x i hi, hx]
    have step (x : BitVec 64) (hx : zoom x = x) (i : Nat) (h0 : 6 ≤ i) (h1 : i < 60) :
        x.getLsbD i = !(x.getLsbD (i-6)) := by
      rw [recur x hx i (by omega), ite_eq_left h1]
      congr 2
      omega
    have low (i : Nat) (hi : i < 6) :
        (alternating seed).getLsbD i = w.getLsbD i := by
      interval_cases i <;>
        norm_num [alternating, seed, BitVec.getLsbD_append, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases h60 : i < 60
      · by_cases h6 : i < 6
        · exact (low i h6).symm
        · rw [step w h i (by omega) h60,
            step _ (alternating_fixed seed) i (by omega) h60,
            ih (i-6) (by omega) (by omega)]
      · rw [recur w h i hi, recur _ (alternating_fixed seed) i hi, ite_eq_right h60,
          ite_eq_right h60]
  · rintro ⟨seed,rfl⟩
    exact alternating_fixed seed

private theorem split_ne_of_lt (w : BitVec 64) (top : w.getLsbD 59 = true)
    {j k : Nat} (ordered : j < k) (allowed : k ≤ 10) : split w j ≠ split w k := by
  intro same
  let i := 59 - 6 * (10 - k)
  have sameBit := congrArg (fun parts : BitVec 64 × BitVec 64 => parts.1.getLsbD i) same
  change ((w &&& mask60) >>> (6 * (10 - j))).getLsbD i =
    ((w &&& mask60) >>> (6 * (10 - k))).getLsbD i at sameBit
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and] at sameBit
  have bitK : 6 * (10 - k) + i = 59 := by dsimp [i]; omega
  have bitJ : 60 ≤ 6 * (10 - j) + i := by dsimp [i]; omega
  have maskBit (b : Nat) : mask60.getLsbD b = decide (b < 60) := by
    rw [← BitVec.testBit_toNat]
    change (2 ^ 60 - 1 : Nat).testBit b = _
    exact Nat.testBit_two_pow_sub_one 60 b
  have highMask : mask60.getLsbD (6 * (10 - j) + i) = false := by
    rw [maskBit, decide_eq_false (Nat.not_lt.mpr bitJ)]
  have topMask : mask60.getLsbD 59 = true := by decide
  rw [bitK, highMask, topMask, top, Bool.and_false] at sameBit
  contradiction

/-- A word with its highest retained bit set has distinct splits at all allowed cuts. -/
theorem split_injective_of_top_bit (w : BitVec 64) (top : w.getLsbD 59 = true) :
    Function.Injective (fun n : {n : Nat // n ≤ 10} => split w n) := by
  intro j k same
  apply Subtype.ext
  rcases lt_trichotomy j.val k.val with ordered | equal | ordered
  · exact (split_ne_of_lt w top ordered k.property same).elim
  · exact equal
  · exact (split_ne_of_lt w top ordered j.property same.symm).elim

end NestedKleinWord
