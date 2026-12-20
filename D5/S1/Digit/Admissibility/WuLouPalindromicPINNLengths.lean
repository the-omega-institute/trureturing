/- GID: D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths
   generality: I
   mirror-B: D5/B/S1/Digit/Admissibility/WuLouPalindromicPINNLengths
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Classifies all decimal lengths of palindromic PINNs, including the mixed case. -/
import D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Palindrome

namespace D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths

open D5.S1.Digit.Admissibility.WuLouPermutationInvariantNivenDigitSum (DecimalPINN)

/-- Equal pairs in an even-length palindrome double any common digit divisor. -/
private theorem two_mul_dvd_sum_of_even_palindrome {digits : List Nat} {m : Nat}
    (hp : digits.Palindrome) (hlen : 2 ∣ digits.length)
    (hm : ∀ a ∈ digits, m ∣ a) : 2 * m ∣ digits.sum := by
  induction hp with
  | nil => simp
  | singleton a => simp at hlen
  | @cons_concat a inner _ ih =>
    simp only [List.length_cons, List.length_append, List.length_nil] at hlen
    have hinner := ih (by omega) (fun b hb => hm b (by simp [hb]))
    have hpair : 2 * m ∣ 2 * a := Nat.mul_dvd_mul_left 2 (hm a (by simp))
    have hsum : (a :: (inner ++ [a])).sum = inner.sum + 2 * a := by
      simp only [List.sum_cons, List.sum_append, List.sum_nil]
      omega
    rw [hsum]
    exact dvd_add hinner hpair

/-- A doubled divisor of the sum lifts the common divisor of the original digits. -/
private theorem two_mul_dvd_digits_of_two_mul_dvd_sum (d : DecimalPINN) {m : Nat}
    (hm : ∀ a ∈ d.digits, m ∣ a) (hsum : 2 * m ∣ d.digits.sum) :
    ∀ a ∈ d.digits, 2 * m ∣ a := by
  have dvd_value (digits : List Nat) (hdigits : ∀ a ∈ digits, m ∣ a) :
      m ∣ Nat.ofDigits 10 digits := by
    induction digits with
    | nil => simp
    | cons a rest ih =>
      rw [Nat.ofDigits_cons]
      exact dvd_add (hdigits a (by simp))
        (dvd_mul_of_dvd_right (ih (fun b hb => hdigits b (List.mem_cons_of_mem _ hb))) _)
  intro a ha
  -- As in the units-position argument of WuLouMixedZeroFreePINNLengths,
  -- move the selected digit to the head of the units-first list.
  let rest := d.digits.erase a
  have hperm : (a :: rest).Perm d.digits := (List.perm_cons_erase ha).symm
  have hvalue := hsum.trans (d.permutation_divisibility _ hperm)
  have hrest := dvd_value rest (fun b hb => hm b (hperm.mem_iff.mp (List.mem_cons_of_mem _ hb)))
  have htail : 2 * m ∣ 10 * Nat.ofDigits 10 rest := by
    calc
      2 * m ∣ 10 * m := Nat.mul_dvd_mul_right (by decide) m
      _ ∣ _ := Nat.mul_dvd_mul_left 10 hrest
  rw [Nat.ofDigits_cons] at hvalue
  exact (Nat.dvd_add_iff_left htail).mpr hvalue

private theorem no_palindrome_of_even_length (d : DecimalPINN)
    (he : Even d.digits.length) : ¬ d.digits.Palindrome := by
  intro hp
  have hlen := even_iff_two_dvd.mp he
  have step {m : Nat} (hm : ∀ a ∈ d.digits, m ∣ a) :
      ∀ a ∈ d.digits, 2 * m ∣ a :=
    two_mul_dvd_digits_of_two_mul_dvd_sum d hm
      (two_mul_dvd_sum_of_even_palindrome hp hlen hm)
  have htwo : ∀ a ∈ d.digits, 2 ∣ a := step (m := 1) (fun a _ => one_dvd a)
  have hfour : ∀ a ∈ d.digits, 4 ∣ a := step htwo
  have h_eight : ∀ a ∈ d.digits, 8 ∣ a := step hfour
  have hsixteen : ∀ a ∈ d.digits, 16 ∣ a := step h_eight
  have hmem := List.getLast_mem d.nonempty
  have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero d.leading_ne_zero) (hsixteen _ hmem)
  have hlt := d.digit_lt_ten _ hmem
  omega

/-- Any valid decimal digit list whose sum divides nine is permutation-invariant. -/
private def ofDigitSumDvdNine (digits : List Nat) (hne : digits ≠ [])
    (hleading : digits.getLast hne ≠ 0) (hbound : ∀ a ∈ digits, a < 10)
    (hsum : digits.sum ∣ 9) : DecimalPINN where
  digits := digits
  nonempty := hne
  leading_ne_zero := hleading
  digit_lt_ten := hbound
  permutation_divisibility := by
    intro e he
    have hbase : 10 ≡ 1 [MOD digits.sum] :=
      (Nat.modEq_of_dvd' (by decide : 1 ≤ 10) hsum).symm
    have hvalue := Nat.ofDigits_modEq' 10 1 digits.sum hbase e
    rw [Nat.ofDigits_one, he.sum_eq] at hvalue
    change Nat.ofDigits 10 e % digits.sum = digits.sum % digits.sum at hvalue
    exact Nat.dvd_iff_mod_eq_zero.mpr (hvalue.trans (Nat.mod_self _))

/-- The outer ones and the central one are separated by two nonempty zero runs. -/
private def threeOnes (n : Nat) : List Nat :=
  1 :: ((List.replicate (n + 1) 0 ++ (1 :: List.replicate (n + 1) 0)) ++ [1])

private theorem threeOnes_palindrome (n : Nat) : (threeOnes n).Palindrome := by
  apply List.Palindrome.cons_concat
  apply List.Palindrome.of_reverse_eq
  simp [List.reverse_append, List.reverse_cons, List.append_assoc]

private theorem threeOnes_length (n : Nat) : (threeOnes n).length = 2 * n + 5 := by
  simp only [threeOnes, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]
  omega

private theorem odd_mixed_witness (k : Nat) (ho : Odd k) (hk : 3 ≤ k) :
    ∃ d : DecimalPINN, d.digits.length = k ∧ d.digits.Palindrome ∧
      ∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b := by
  obtain ⟨m, rfl⟩ := ho
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      let d := ofDigitSumDvdNine [1, 7, 1] (by decide) (by decide)
        (by simp) (by decide)
      refine ⟨d, rfl, ?_, 1, by simp [d, ofDigitSumDvdNine], 7,
        by simp [d, ofDigitSumDvdNine], by decide⟩
      exact List.Palindrome.cons_concat 1 (List.Palindrome.singleton 7)
    | succ n =>
      have hne : threeOnes n ≠ [] := by simp [threeOnes]
      let d := ofDigitSumDvdNine (threeOnes n) hne
        (by simp [threeOnes])
        (by
          intro a ha
          change a ∈ 1 :: ((List.replicate (n + 1) 0 ++
            (1 :: List.replicate (n + 1) 0)) ++ [1]) at ha
          rcases List.mem_cons.mp ha with rfl | ha
          · decide
          rcases List.mem_append.mp ha with ha | ha
          · rcases List.mem_append.mp ha with ha | ha
            · rw [(List.mem_replicate.mp ha).2]
              decide
            · rcases List.mem_cons.mp ha with rfl | ha
              · decide
              · rw [(List.mem_replicate.mp ha).2]
                decide
          · rw [List.mem_singleton.mp ha]
            decide)
        (by simp [threeOnes, List.sum_append])
      refine ⟨d, ?_, threeOnes_palindrome n, 0, ?_, 1, ?_, by decide⟩
      · change (threeOnes n).length = _
        rw [threeOnes_length]
        omega
      · change 0 ∈ threeOnes n
        simp [threeOnes]
      · change 1 ∈ threeOnes n
        simp [threeOnes]

/-- Classifies palindromic decimal PINN lengths, including the lengths admitting
a palindrome with at least two distinct digits. -/
theorem palindromic_pinn_lengths (k : Nat) :
    ((∃ d : DecimalPINN, d.digits.length = k ∧ d.digits.Palindrome) ↔ Odd k) ∧
    ((∃ d : DecimalPINN, d.digits.length = k ∧ d.digits.Palindrome ∧
      ∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b) ↔ Odd k ∧ 3 ≤ k) := by
  have odd_of_palindrome (d : DecimalPINN) (hlen : d.digits.length = k)
      (hp : d.digits.Palindrome) : Odd k := by
    rw [← hlen]
    exact Nat.not_even_iff_odd.mp (fun he => no_palindrome_of_even_length d he hp)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨d, hlen, hp⟩
    exact odd_of_palindrome d hlen hp
  · intro ho
    by_cases hk : 3 ≤ k
    · obtain ⟨d, hlen, hp, _⟩ := odd_mixed_witness k ho hk
      exact ⟨d, hlen, hp⟩
    · have h1 : k = 1 := by obtain ⟨m, hm⟩ := ho; omega
      subst k
      exact ⟨ofDigitSumDvdNine [1] (by decide) (by decide) (by simp) (by decide),
        rfl, List.Palindrome.singleton 1⟩
  · rintro ⟨d, hlen, hp, a, ha, b, hb, hab⟩
    have ho := odd_of_palindrome d hlen hp
    refine ⟨ho, ?_⟩
    by_contra hk
    have h1 : k = 1 := by obtain ⟨m, hm⟩ := ho; omega
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (hlen.trans h1)
    rw [hc] at ha hb
    exact hab ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)
  · rintro ⟨ho, hk⟩
    exact odd_mixed_witness k ho hk

end D5.S1.Digit.Admissibility.WuLouPalindromicPINNLengths
