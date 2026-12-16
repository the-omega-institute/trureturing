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

private def digitGcd (digits : List Nat) : Nat := digits.foldr Nat.gcd 0

private theorem dvd_digitGcd_iff (c : Nat) (digits : List Nat) :
    c ∣ digitGcd digits ↔ ∀ a ∈ digits, c ∣ a := by
  induction digits with
  | nil => simp [digitGcd]
  | cons a rest ih =>
    change c ∣ Nat.gcd a (digitGcd rest) ↔ ∀ x ∈ a :: rest, c ∣ x
    simp [Nat.dvd_gcd_iff, ih]

private theorem digitGcd_pos (d : DecimalPINN) : 0 < digitGcd d.digits := by
  have hdiv := (dvd_digitGcd_iff (digitGcd d.digits) d.digits).mp
    (dvd_refl _) _ (List.getLast_mem d.nonempty)
  exact Nat.pos_of_ne_zero (fun hg => d.leading_ne_zero
    (Nat.zero_dvd.mp (hg ▸ hdiv)))

private theorem digitGcd_map_mul (g : Nat) (digits : List Nat) :
    digitGcd (digits.map (g * ·)) = g * digitGcd digits := by
  induction digits with
  | nil => simp [digitGcd]
  | cons a rest ih =>
    change Nat.gcd (g * a) (digitGcd (rest.map (g * ·))) =
      g * Nat.gcd a (digitGcd rest)
    rw [ih, Nat.gcd_mul_left]

private theorem sum_map_mul (g : Nat) (digits : List Nat) :
    (digits.map (g * ·)).sum = g * digits.sum := by
  induction digits with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

private theorem ofDigits_map_mul (g : Nat) (digits : List Nat) :
    Nat.ofDigits 10 (digits.map (g * ·)) = g * Nat.ofDigits 10 digits := by
  induction digits with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih, Nat.mul_add]
    ac_rfl

private theorem map_div_mul_digitGcd (digits : List Nat) :
    ((digits.map (· / digitGcd digits)).map (digitGcd digits * ·)) = digits := by
  rw [List.map_map]
  calc
    _ = digits.map id := List.map_congr_left
      (fun a ha => Nat.mul_div_cancel' ((dvd_digitGcd_iff _ _).mp (dvd_refl _) a ha))
    _ = digits := by simp

/-- Divide by the common digit gcd. Internal zeros are permitted. -/
private def normalize (d : DecimalPINN) : DecimalPINN := by
  let g := digitGcd d.digits
  let digits := d.digits.map (· / g)
  have hscaled : digits.map (g * ·) = d.digits := map_div_mul_digitGcd d.digits
  have hne : digits ≠ [] := by simpa [digits] using d.nonempty
  refine ⟨digits, hne, ?_, ?_, ?_⟩
  · have hmap_ne : digits.map (g * ·) ≠ [] := by simpa using hne
    have hlast := List.getLast_congr hmap_ne d.nonempty hscaled
    rw [List.getLast_map] at hlast
    intro hz
    exact d.leading_ne_zero (by simpa [hz] using hlast.symm)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact lt_of_le_of_lt (Nat.div_le_self ..) (d.digit_lt_ten b hb)
  · intro e he
    have hp : (e.map (g * ·)).Perm d.digits := hscaled ▸ he.map (g * ·)
    have hd := d.permutation_divisibility _ hp
    rw [ofDigits_map_mul, ← hscaled, sum_map_mul] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (digitGcd_pos d) hd

private theorem normalize_digits (d : DecimalPINN) :
    (normalize d).digits = d.digits.map (· / digitGcd d.digits) := rfl

private theorem normalize_length (d : DecimalPINN) :
    (normalize d).digits.length = d.digits.length := by
  simp [normalize_digits]

private theorem normalize_palindrome (d : DecimalPINN) (hp : d.digits.Palindrome) :
    (normalize d).digits.Palindrome :=
  hp.map _

private theorem normalize_no_common_divisor (d : DecimalPINN) (m : Nat)
    (hm : ∀ a ∈ (normalize d).digits, m ∣ a) : m = 1 := by
  have hscaled : (normalize d).digits.map (digitGcd d.digits * ·) = d.digits :=
    map_div_mul_digitGcd d.digits
  have hgcd : digitGcd (normalize d).digits = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (digitGcd_pos d)
    rw [← digitGcd_map_mul, hscaled, Nat.mul_one]
  have hdiv := (dvd_digitGcd_iff m (normalize d).digits).mpr hm
  rw [hgcd] at hdiv
  exact Nat.dvd_one.mp hdiv

private theorem two_dvd_sum_of_palindrome {digits : List Nat} (hp : digits.Palindrome)
    (hlen : 2 ∣ digits.length) : 2 ∣ digits.sum := by
  induction hp with
  | nil => simp
  | singleton a => simp at hlen
  | @cons_concat a inner _ ih =>
    simp only [List.length_cons, List.length_append, List.length_nil] at hlen
    have hsum := ih (by omega)
    simp only [List.sum_cons, List.sum_append, List.sum_nil]
    omega

/-- A common divisor of the digit sum and the base divides each digit. -/
private theorem dvd_each_digit_of_dvd_sum_and_base (d : DecimalPINN) {m : Nat}
    (hsum : m ∣ d.digits.sum) (hbase : m ∣ 10) :
    ∀ a ∈ d.digits, m ∣ a := by
  intro a ha
  have h := hsum.trans
    (d.permutation_divisibility _ (List.perm_cons_erase ha).symm)
  rw [Nat.ofDigits_cons] at h
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hbase _)).mpr h

private theorem no_palindrome_of_even_length (d : DecimalPINN)
    (he : Even d.digits.length) : ¬ d.digits.Palindrome := by
  intro hp
  have hlen : 2 ∣ (normalize d).digits.length := by
    rw [normalize_length]
    exact even_iff_two_dvd.mp he
  have hsum := two_dvd_sum_of_palindrome (normalize_palindrome d hp) hlen
  have hcommon := dvd_each_digit_of_dvd_sum_and_base (normalize d) hsum (by decide)
  have := normalize_no_common_divisor d 2 hcommon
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
