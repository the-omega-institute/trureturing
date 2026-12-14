/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramMobiusEquivalence
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The ordered and unordered signed exact-descent formulas imply one another. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramPrefixEncoding
import D5.S3.Combinatorics.Partitions.SaganSundaramCarrierRelabel
import D5.S3.Combinatorics.Partitions.SaganSundaramPermutationCut

/-! The two signed exact-descent formulas in Sagan–Sundaram, Question 2.5,
imply each other via the recurrences for their actual posets and permutations. -/

open Finset
open scoped BigOperators

namespace SaganSundaram

/-- The ordered Möbius number on the full carrier of size `d * m`. -/
noncomputable def orderedMobius (d m : ℕ) : ℤ :=
  SaganMobius.CutChain.number d (univ : Finset (Fin (d * m)))

/-- The unordered Möbius number on the same carrier. The empty case is outside
the positive-index sums and formulas. -/
noncomputable def unorderedMobius (d m : ℕ) : ℤ :=
  if hs : (univ : Finset (Fin (d * m))).Nonempty then
    SaganMobius.Divisible.number (d := d) hs
      (by simpa only [card_univ, Fintype.card_fin] using dvd_mul_right d m)
  else 1

private theorem unorderedMobius_of_pos {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    unorderedMobius d m =
      SaganMobius.Divisible.number (d := d)
        (show (univ : Finset (Fin (d * m))).Nonempty from
          ⟨⟨0, Nat.mul_pos hd hm⟩, mem_univ _⟩)
        (by simpa only [card_univ, Fintype.card_fin] using dvd_mul_right d m) := by
  have hs : (univ : Finset (Fin (d * m))).Nonempty :=
    ⟨⟨0, Nat.mul_pos hd hm⟩, mem_univ _⟩
  rw [unorderedMobius, dite_eq_left hs]

@[simp] private theorem orderedMobius_zero (d : ℕ) : orderedMobius d 0 = 1 := by
  simp [orderedMobius, SaganMobius.CutChain.number]

noncomputable def signedA (d m : ℕ) : ℤ := (-1) ^ m * (A d m : ℤ)

noncomputable def signedB (d m : ℕ) : ℤ := (-1) ^ m * (B d m : ℤ)

@[simp] private theorem signedA_zero (d : ℕ) : signedA d 0 = 1 := by
  simp [signedA, A_zero]

/-- The two cut pieces have signs whose exponents add to `m`. -/
private theorem signedA_recurrence {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    signedA d m = ∑ j ∈ Icc 1 m,
      ((d * m - 1).choose (d * j - 1) : ℤ) * signedB d j * signedA d (m - j) := by
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) (A_recurrence hd hm)
  simp only [Nat.cast_sum, Nat.cast_mul] at hcast
  rw [signedA, hcast, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hexp : j + (m - j) = m := Nat.add_sub_of_le (mem_Icc.mp hj).2
  calc
    _ = (-1 : ℤ) ^ (j + (m - j)) *
        (((d * m - 1).choose (d * j - 1) : ℤ) * (B d j : ℤ) * (A d (m - j) : ℤ)) := by
          rw [hexp]
    _ = _ := by
      rw [pow_add, signedB, signedA]
      ac_rfl

private theorem signedA_terminal {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    signedA d m = signedB d m + ∑ j ∈ Ico 1 m,
      ((d * m - 1).choose (d * j - 1) : ℤ) * signedB d j * signedA d (m - j) := by
  rw [signedA_recurrence hd hm, Icc_eq_cons_Ico hm, sum_cons]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, signedA_zero, mul_one]

/-- With the partition recurrence, either signed exact-descent formula implies the other
at every positive index for the same positive block size. -/
private theorem question_2_5 {d : ℕ} (hd : 0 < d)
    (posetRecurrence : ∀ m : ℕ, 0 < m →
      orderedMobius d m = ∑ j ∈ Icc 1 m,
        ((d * m - 1).choose (d * j - 1) : ℤ) * unorderedMobius d j *
          orderedMobius d (m - j)) :
    (∀ m : ℕ, 0 < m → orderedMobius d m = signedA d m) ↔
    (∀ m : ℕ, 0 < m → unorderedMobius d m = signedB d m) := by
  have posetTerminal (m : ℕ) (hm : 0 < m) :
      orderedMobius d m = unorderedMobius d m + ∑ j ∈ Ico 1 m,
        ((d * m - 1).choose (d * j - 1) : ℤ) * unorderedMobius d j *
          orderedMobius d (m - j) := by
    rw [posetRecurrence m hm, Icc_eq_cons_Ico hm, sum_cons]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, orderedMobius_zero, mul_one]
  constructor
  · intro hOrdered m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hsum : (∑ j ∈ Ico 1 m,
          ((d * m - 1).choose (d * j - 1) : ℤ) * unorderedMobius d j * orderedMobius d (m - j)) =
          ∑ j ∈ Ico 1 m,
            ((d * m - 1).choose (d * j - 1) : ℤ) * signedB d j * signedA d (m - j) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨hj, hjm⟩ := mem_Ico.mp hj
        rw [ih j hjm hj, hOrdered (m - j) (Nat.sub_pos_of_lt hjm)]
      have hp := posetTerminal m hm
      rw [hsum] at hp
      exact add_right_cancel (hp.symm.trans ((hOrdered m hm).trans (signedA_terminal hd hm)))
  · intro hUnordered m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hsum : (∑ j ∈ Ico 1 m,
          ((d * m - 1).choose (d * j - 1) : ℤ) * unorderedMobius d j * orderedMobius d (m - j)) =
          ∑ j ∈ Ico 1 m,
            ((d * m - 1).choose (d * j - 1) : ℤ) * signedB d j * signedA d (m - j) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨hj, hjm⟩ := mem_Ico.mp hj
        rw [hUnordered j hj, ih (m - j) (by omega) (Nat.sub_pos_of_lt hjm)]
      rw [posetTerminal m hm, hUnordered m hm, hsum, signedA_terminal hd hm]

open SaganMobius.CutChain

private theorem orderedMobius_eq_orderedNumber (d m : ℕ) :
    orderedMobius d m = orderedNumber d m := rfl

/-- Positive size selects the same Möbius number in both definitions. -/
private theorem unorderedMobius_eq_unorderedNumber {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    unorderedMobius d m = unorderedNumber d m := by
  rw [unorderedMobius_of_pos hd hm, unorderedNumber, dite_eq_left (Nat.mul_pos hd hm)]

/-- Cut after the block containing the maximum label, and relabel both carriers. -/
private theorem posetRecurrence {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    orderedMobius d m = ∑ j ∈ Icc 1 m,
      ((d * m - 1).choose (d * j - 1) : ℤ) * unorderedMobius d j *
        orderedMobius d (m - j) := by
  calc
    orderedMobius d m = orderedNumber d m := orderedMobius_eq_orderedNumber d m
    _ = ∑ j ∈ Icc 1 m, ((d * m - 1).choose (d * j - 1) : ℤ) *
        unorderedNumber d j * orderedNumber d (m - j) :=
      standard_recurrence_of_prefixEncoding hd hm (maximum (d * m) (Nat.mul_pos hd hm))
        (fun t => prefixEncodingForLeftCarrier t)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [orderedMobius_eq_orderedNumber,
        unorderedMobius_eq_unorderedNumber hd (mem_Icc.mp hj).1]

/-- For every positive block size, either formula at all positive indices implies the other. -/
theorem question_2_5_exact {d : ℕ} (hd : 0 < d) :
    (∀ m : ℕ, 0 < m → orderedMobius d m = signedA d m) ↔
    (∀ m : ℕ, 0 < m → unorderedMobius d m = signedB d m) :=
  question_2_5 hd (fun _ hm => posetRecurrence hd hm)

end SaganSundaram
