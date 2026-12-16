/- GID: D5/S1/Digit/ThueMorseShiftStateCount
   generality: S
   mirror-B: D5/B/S1/Digit/ThueMorseShiftStateCount
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Exact minimum for the padded binary Thue-Morse shift via finite carry-parity profiles. -/

import D5.S0.Automata.DFAOStateLowerBound
import D5.S1.Words.ThueMorseDyadic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size

set_option autoImplicit false

namespace D5.S1.Digit.ThueMorseShiftStateCount

open D5.S0.Automata.DFAOStateLowerBound
open D5.S1.Words.Complexity (thueMorse thueMorse_two_mul thueMorse_two_mul_add_one)
open D5.S1.Words.ThueMorseDyadic (dyadic_block)

universe u

/-- The value of a most-significant-digit-first binary word with arbitrary leading zeros. -/
def wordValue : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat * 2 ^ w.length + wordValue w

private theorem wordValue_append (v w : List Bool) :
    wordValue (v ++ w) = wordValue v * 2 ^ w.length + wordValue w := by
  induction v with
  | nil => simp [wordValue]
  | cons b v ih =>
    simp only [List.cons_append, List.length_append, wordValue, ih, pow_add]
    ring

private theorem wordValue_lt (w : List Bool) : wordValue w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [wordValue, List.length_cons, pow_succ, Bool.toNat_false,
      Bool.toNat_true, zero_mul, one_mul, zero_add] <;> omega

private theorem exists_wordValue (k v : ℕ) (hv : v < 2 ^ k) :
    ∃ w : List Bool, w.length = k ∧ wordValue w = v := by
  induction k generalizing v with
  | zero =>
    have : v = 0 := by simpa using hv
    exact ⟨[], rfl, this.symm⟩
  | succ k ih =>
    by_cases h : v < 2 ^ k
    · obtain ⟨w, hw, hwv⟩ := ih v h
      exact ⟨false :: w, by simp [hw], by simpa [wordValue] using hwv⟩
    · have hs : v - 2 ^ k < 2 ^ k := by rw [pow_succ] at hv; omega
      obtain ⟨w, hw, hwv⟩ := ih _ hs
      exact ⟨true :: w, by simp [hw], by simp [wordValue, hw, hwv]; omega⟩

/-- Starting with prefix value `n`, append a word and read the shifted parity. -/
def residual (c n : ℕ) (w : List Bool) : Bool :=
  thueMorse (n * 2 ^ w.length + wordValue w + c)

/-- The target on all words, with the empty word representing zero. -/
def target (c : ℕ) (w : List Bool) : Bool := thueMorse (wordValue w + c)

/-- The floor and ceiling quotients of the shift at widths up to its bit length. -/
def offsets (c : ℕ) : Finset ℕ :=
  (Finset.range (c.size + 1)).biUnion fun k => {c / 2 ^ k, (c + (2 ^ k - 1)) / 2 ^ k}

private theorem endpoints_mem (c k : ℕ) (hk : k ≤ c.size) :
    c / 2 ^ k ∈ offsets c ∧ (c + (2 ^ k - 1)) / 2 ^ k ∈ offsets c := by
  have hm : k ∈ Finset.range (c.size + 1) := Finset.mem_range.mpr (by omega)
  constructor
  · exact Finset.mem_biUnion.mpr ⟨k, hm, by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨k, hm, by simp⟩

private theorem self_mem_offsets (c : ℕ) : c ∈ offsets c := by
  simpa using (endpoints_mem c 0 (Nat.zero_le _)).1

private theorem zero_mem_offsets (c : ℕ) : 0 ∈ offsets c := by
  simpa [Nat.div_eq_of_lt (Nat.lt_size_self c)] using (endpoints_mem c c.size le_rfl).1

private theorem offset_le (c : ℕ) {s : ℕ} (hs : s ∈ offsets c) : s ≤ c := by
  obtain ⟨k, _, hs⟩ := Finset.mem_biUnion.mp hs
  rcases Finset.mem_insert.mp hs with hs | hs
  · exact hs ▸ Nat.div_le_self _ _
  · rw [Finset.mem_singleton.mp hs]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2
    have h := Nat.mul_le_mul_left c (Nat.two_pow_pos k)
    simp only [Nat.mul_one] at h
    rw [Nat.add_mul]
    omega

private theorem quotient_le_one (c v d : ℕ) (hc : c < d) (hv : v < d) :
    (c + v) / d ≤ 1 := by
  apply Nat.le_of_lt_succ
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)

private theorem suffix_offset_mem (c k v : ℕ) (hv : v < 2 ^ k) :
    (c + v) / 2 ^ k ∈ offsets c := by
  by_cases hk : k ≤ c.size
  · obtain ⟨hfloor, hceil⟩ := endpoints_mem c k hk
    have hlo : c / 2 ^ k ≤ (c + v) / 2 ^ k := Nat.div_le_div_right (by omega)
    have hmid : (c + v) / 2 ^ k ≤ (c + (2 ^ k - 1)) / 2 ^ k :=
      Nat.div_le_div_right (by omega)
    have hhi : (c + (2 ^ k - 1)) / 2 ^ k ≤ c / 2 ^ k + 1 := by
      have hd : 2 ^ k - 1 < 2 ^ k := by have := Nat.two_pow_pos k; omega
      simpa [Nat.div_eq_of_lt hd] using Nat.add_div_le_div_add_div_add_one c (2 ^ k - 1) (2 ^ k)
    by_cases he : (c + v) / 2 ^ k = c / 2 ^ k
    · rwa [he]
    · have : (c + v) / 2 ^ k = (c + (2 ^ k - 1)) / 2 ^ k := by omega
      rwa [this]
  · have hc : c < 2 ^ k := Nat.size_le.mp (by omega)
    have h := quotient_le_one c v (2 ^ k) hc hv
    by_cases he : (c + v) / 2 ^ k = 0
    · simpa [he] using zero_mem_offsets c
    · have hc0 : 0 < c := by
        by_contra! hn
        have : c = 0 := by omega
        exact he (by simp [this, Nat.div_eq_of_lt hv])
      have h1 : (c + (2 ^ c.size - 1)) / 2 ^ c.size = 1 := by
        have hd := Nat.two_pow_pos c.size
        have hlo : 1 ≤ (c + (2 ^ c.size - 1)) / 2 ^ c.size :=
          (Nat.le_div_iff_mul_le hd).2 (by omega)
        have hhi := quotient_le_one c (2 ^ c.size - 1) (2 ^ c.size)
          (Nat.lt_size_self c) (by omega)
        omega
      rw [show (c + v) / 2 ^ k = 1 by omega, ← h1]
      exact (endpoints_mem c c.size le_rfl).2

private theorem offsets_witness (c : ℕ) {s : ℕ} (hs : s ∈ offsets c) :
    ∃ k v : ℕ, k ≤ c.size ∧ v < 2 ^ k ∧ (c + v) / 2 ^ k = s := by
  obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.mp hs
  have hk' : k ≤ c.size := by simpa using Finset.mem_range.mp hk
  rcases Finset.mem_insert.mp hs with hs | hs
  · exact ⟨k, 0, hk', Nat.two_pow_pos k, by simpa using hs.symm⟩
  · have hp := Nat.two_pow_pos k
    exact ⟨k, 2 ^ k - 1, hk', by omega, (Finset.mem_singleton.mp hs).symm⟩

private def suffixOffset (c : ℕ) (w : List Bool) : offsets c :=
  ⟨(c + wordValue w) / 2 ^ w.length, suffix_offset_mem c _ _ (wordValue_lt w)⟩

private theorem suffixOffset_surjective (c : ℕ) : Function.Surjective (suffixOffset c) := by
  intro s
  obtain ⟨k, v, _, hv, hs⟩ := offsets_witness c s.property
  obtain ⟨w, hw, hvw⟩ := exists_wordValue k v hv
  exact ⟨w, Subtype.ext (by simpa [suffixOffset, hw, hvw] using hs)⟩

/-- The parity at each possible carry offset of the prefix. -/
def profile (c n : ℕ) (s : offsets c) : Bool := thueMorse (n + s.val)

private theorem residual_eq (c n : ℕ) (w : List Bool) :
    residual c n w =
      Bool.xor (profile c n (suffixOffset c w)) (thueMorse ((c + wordValue w) % 2 ^ w.length)) := by
  have h := Nat.div_add_mod (c + wordValue w) (2 ^ w.length)
  unfold residual
  rw [show n * 2 ^ w.length + wordValue w + c =
      (n + (c + wordValue w) / 2 ^ w.length) * 2 ^ w.length +
        (c + wordValue w) % 2 ^ w.length by
    rw [Nat.add_mul, add_assoc, Nat.mul_comm ((c + wordValue w) / 2 ^ w.length), h]
    ac_rfl]
  exact dyadic_block _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- The finite profiles classify agreement on every possible continuation. -/
theorem residual_eq_iff_profile_eq (c n m : ℕ) :
    residual c n = residual c m ↔ profile c n = profile c m := by
  constructor
  · intro h
    funext s
    obtain ⟨w, rfl⟩ := suffixOffset_surjective c s
    have he := congrFun h w
    rw [residual_eq, residual_eq] at he
    cases thueMorse ((c + wordValue w) % 2 ^ w.length) <;> simpa using he
  · intro h
    funext w
    rw [residual_eq, residual_eq, h]

end D5.S1.Digit.ThueMorseShiftStateCount
