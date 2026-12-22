/- GID: D5/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/IndexedReadout/OrderedDeletionXor
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: At most one indexed agreement between distinct ordered deletions translated by XOR. -/

import Lean.Elab.Tactic.Omega
import Init.Data.Nat.Bitwise.Lemmas

/-!
# Agreement of XOR-translated ordered deletions

When two deleted indices give equal readings, the position crosses the unique
quotient boundary specified by their highest differing binary digit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor

/-- Enumerate the complement of the deleted index in increasing order, then translate by XOR. -/
def read (c s k : Nat) : Nat :=
  ((if k < s then k else k + 1) ^^^ s) ^^^ c

private theorem cancelXor {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have e := congrArg (fun t => t ^^^ c) h
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using e

private theorem cancelCommon {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b :=
  cancelXor (c := c) (by simpa only [Nat.xor_comm c] using h)

private theorem collision {c s t k : Nat} (hst : s < t) (h : read c s k = read c t k) :
    s ≤ k ∧ k < t ∧ k ^^^ (k + 1) = s ^^^ t := by
  unfold read at h
  have he := cancelXor h
  by_cases hs : k < s
  · have ht : k < t := Nat.lt_trans hs hst
    exact ((Nat.ne_of_lt hst) (cancelCommon (by simpa only [ite_eq_left hs, ite_eq_left ht] using he))).elim
  · by_cases ht : k < t
    · have e : (k + 1) ^^^ s = k ^^^ t := by
        simpa only [ite_eq_right hs, ite_eq_left ht] using he
      refine ⟨Nat.le_of_not_lt hs, ht, ?_⟩
      calc
        k ^^^ (k + 1) = ((k + 1) ^^^ s) ^^^ (k ^^^ s) := by
          rw [show ((k + 1) ^^^ s) ^^^ (k ^^^ s) = (k ^^^ (k + 1)) ^^^ (s ^^^ s) by ac_rfl]
          simp
        _ = (k ^^^ t) ^^^ (k ^^^ s) := by rw [e]
        _ = s ^^^ t := by
          rw [show (k ^^^ t) ^^^ (k ^^^ s) = (s ^^^ t) ^^^ (k ^^^ k) by ac_rfl]
          simp
    · exact ((Nat.ne_of_lt hst) (cancelCommon (by simpa only [ite_eq_right hs, ite_eq_right ht] using he))).elim

private theorem quotient_bounds {a b : Nat} (hab : a ≤ b) (d : Nat) (hd : d ≠ 0)
    (hx : a ^^^ b = d) : b / (2 ^ d.log2) = a / (2 ^ d.log2) + 1 := by
  let p := 2 ^ d.log2
  have lo : p ≤ d := (Nat.le_log2 hd).mp (Nat.le_refl _)
  have hi : d < 2 ^ (d.log2 + 1) := (Nat.log2_lt hd).mp (Nat.lt_succ_self _)
  have hsmall : d / p = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa only [Nat.one_mul] using lo
    · simpa only [Nat.pow_succ, Nat.mul_comm] using hi
  have hlarge : d / (2 ^ (d.log2 + 1)) = 0 := Nat.div_eq_of_lt hi
  have hdiff : a / p ^^^ b / p = 1 := by
    change a / 2 ^ d.log2 ^^^ b / 2 ^ d.log2 = 1
    rw [← Nat.xor_div_two_pow, hx]
    exact hsmall
  have hsame : a / p / 2 = b / p / 2 := by
    have hzero : a / p / 2 ^^^ b / p / 2 = 0 := by
      simp only [Nat.div_div_eq_div_mul]
      change a / (2 ^ d.log2 * 2) ^^^ b / (2 ^ d.log2 * 2) = 0
      rw [← Nat.pow_succ, ← Nat.xor_div_two_pow, hx]
      exact hlarge
    exact cancelXor (b := b / p / 2) (c := b / p / 2) (by simpa only [Nat.xor_self] using hzero)
  have hne : a / p ≠ b / p := by
    intro e
    rw [e, Nat.xor_self] at hdiff
    contradiction
  have hle : a / p ≤ b / p := Nat.div_le_div_right hab
  change b / p = a / p + 1
  omega

private theorem agreement_unique_of_lt {c s t k l : Nat} (hst : s < t)
    (hk : read c s k = read c t k) (hl : read c s l = read c t l) : k = l := by
  obtain ⟨hsk, hkt, hxk⟩ := collision hst hk
  obtain ⟨hsl, hlt, hxl⟩ := collision hst hl
  let d := s ^^^ t
  let p := 2 ^ d.log2
  have hd : d ≠ 0 := by
    intro e
    exact (Nat.ne_of_lt hst) (cancelXor (b := t) (c := t) (e.trans (Nat.xor_self t).symm))
  have gap : t / p = s / p + 1 := quotient_bounds (Nat.le_of_lt hst) d hd rfl
  have before (i : Nat) (hs : s ≤ i) (ht : i < t) (hx : i ^^^ (i+1) = d) :
      i / p = s / p ∧ (i+1) / p = t / p := by
    have hq : (i+1) / p = i / p + 1 := quotient_bounds (Nat.le_succ _) d hd hx
    have hlo : s / p ≤ i / p := Nat.div_le_div_right hs
    have hhi : (i+1) / p ≤ t / p := Nat.div_le_div_right ht
    omega
  obtain ⟨klo, khi⟩ := before k hsk hkt hxk
  obtain ⟨llo, lhi⟩ := before l hsl hlt hxl
  by_cases hne : k = l
  · exact hne
  rcases Nat.lt_or_gt_of_ne hne with hkl | hlk
  · have hmono : (k+1) / p ≤ l / p := Nat.div_le_div_right hkl
    omega
  · have hmono : (l+1) / p ≤ k / p := Nat.div_le_div_right hlk
    omega

/-- Distinct deleted indices can agree in at most one position. -/
theorem agreement_unique {c s t k l : Nat} (hst : s ≠ t)
    (hk : read c s k = read c t k) (hl : read c s l = read c t l) : k = l := by
  rcases Nat.lt_or_gt_of_ne hst with h | h
  · exact agreement_unique_of_lt h hk hl
  · exact agreement_unique_of_lt h hk.symm hl.symm

end D5.S3.Combinatorics.Permutation.IndexedReadout.OrderedDeletionXor
