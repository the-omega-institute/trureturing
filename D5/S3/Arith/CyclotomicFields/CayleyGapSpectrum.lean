/- GID: D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/CayleyGapSpectrum
   mirror-E: none(waiver:normalized-cayley-threshold)
   anchors: []
   utility: none
   digest: Sharp uniform divisibility threshold for the normalized Cayley binomial coordinates. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The even coordinate is a unit modulo the base prime. The two endpoint
terms of the odd coordinate determine the exact uniform threshold. -/

open scoped BigOperators

namespace D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum

private def oddTerms (p : ℕ) : Finset ℕ :=
  (Finset.range (p + 1)).filter fun j => j % 2 = 1

/-- Odd part of the Cayley p-fold binomial, after removing one x. -/
def oddPart (p : ℕ) (α x : ℤ) : ℤ :=
  ∑ j ∈ oddTerms p, (p.choose j : ℤ) * α ^ ((j - 1) / 2) * x ^ (j - 1)

private def evenTerms (p : ℕ) : Finset ℕ :=
  (Finset.range (p + 1)).filter fun j => j % 2 = 0

/-- Even part of the same p-fold binomial. -/
def evenPart (p : ℕ) (α x : ℤ) : ℤ :=
  ∑ j ∈ evenTerms p, (p.choose j : ℤ) * α ^ (j / 2) * x ^ j

private theorem evenPart_unit_factor (p : ℕ) (α x : ℤ) (ha : (p : ℤ) ∣ α) :
    ∃ e : ℤ, evenPart p α x = 1 + (p : ℤ) * e := by
  have h0 : 0 ∈ evenTerms p := by simp [evenTerms]
  have ht : (p : ℤ) ∣ ∑ j ∈ (evenTerms p).erase 0,
      (p.choose j : ℤ) * α ^ (j / 2) * x ^ j := by
    apply Finset.dvd_sum
    intro j hj
    have h := Finset.mem_erase.mp hj
    have hj2 : 2 ≤ j := by have := (Finset.mem_filter.mp h.2).2; have := h.1; omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (ha.trans (dvd_pow_self _ (by omega))) _) _
  obtain ⟨e, he⟩ := ht
  refine ⟨e, ?_⟩
  unfold evenPart
  rw [← Finset.sum_erase_add _ _ h0, he]
  simp [add_comm]

private theorem odd_interior_dvd (p : ℕ) (α x : ℤ) (hp : p.Prime) (ha : (p : ℤ) ∣ α)
    (j : ℕ) (hj : j ∈ ((oddTerms p).erase 1).erase p) :
    (p : ℤ) ^ 2 ∣ (p.choose j : ℤ) * α ^ ((j - 1) / 2) * x ^ (j - 1) := by
  obtain ⟨hnep, hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨hne1, hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨hbound, hodd⟩ := Finset.mem_filter.mp hj
  have hlt := Finset.mem_range.mp hbound
  have hc : (p : ℤ) ∣ (p.choose j : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
  have hr : (p : ℤ) ∣ α ^ ((j - 1) / 2) := ha.trans (dvd_pow_self _ (by omega))
  exact dvd_mul_of_dvd_left (by simpa only [pow_two] using mul_dvd_mul hc hr) _

private theorem odd_residue (p : ℕ) (α x : ℤ)
    (hp : p.Prime) (h3 : 3 ≤ p) (ha : (p : ℤ) ∣ α) :
    oddPart p α x ≡
      (p : ℤ) + α ^ ((p - 1) / 2) * x ^ (p - 1) [ZMOD (p : ℤ) ^ 2] := by
  have h1 : 1 ∈ oddTerms p := by simp [oddTerms]; omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hp_mem : p ∈ (oddTerms p).erase 1 := by simp [oddTerms]; omega
  have hd := Finset.dvd_sum (s := ((oddTerms p).erase 1).erase p)
    (odd_interior_dvd p α x hp ha)
  unfold oddPart
  rw [← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _ hp_mem]
  simp only [Nat.choose_one_right, Nat.sub_self, Nat.zero_div, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  apply Int.modEq_iff_dvd.mpr
  convert dvd_neg.mpr hd using 1
  ring

private theorem normalized_quotient (p : ℕ) (α x y u : ℤ) (n : ℕ)
    (hp0 : (p : ℤ) ≠ 0) (ha : (p : ℤ) ∣ α)
    (ho : oddPart p α x = (p : ℤ) * u)
    (hy : y * evenPart p α x ≡ x * oddPart p α x [ZMOD (p : ℤ) ^ (n + 1)]) :
    (p : ℤ) ^ (n + 1) ∣ y ↔ (p : ℤ) ^ n ∣ x * u := by
  obtain ⟨e, he⟩ := evenPart_unit_factor p α x ha
  have hc : IsCoprime (p : ℤ) (evenPart p α x) := by
    rw [he]
    exact isCoprime_one_right.add_mul_left_right e
  rw [← (hc.pow_left (m := n + 1)).dvd_mul_right_iff, hy.dvd_iff, ho, pow_succ',
    show x * ((p : ℤ) * u) = (p : ℤ) * (x * u) by ring, mul_dvd_mul_iff_left hp0]

private theorem oddPart_three_quotient (η x : ℤ) :
    ∃ e : ℤ, oddPart 3 (3 * η) x = 3 * (1 + η * x ^ 2 + 3 * e) := by
  have hr := odd_residue 3 (3 * η) x (by decide) (by decide) (dvd_mul_right _ _)
  obtain ⟨e, he⟩ := hr.symm.dvd
  norm_num at he
  refine ⟨e, ?_⟩
  linarith

private theorem cubic_unit (η x : ℤ) (hη : ¬ η ≡ 2 [ZMOD 3]) :
    ¬ (3 : ℤ) ∣ 1 + η * x ^ 2 := by
  have hηr : η % 3 = 0 ∨ η % 3 = 1 := by
    unfold Int.ModEq at hη
    omega
  have hxr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hmod : (1 + η * x ^ 2) ≡ (1 + (η % 3) * (x % 3) ^ 2) [ZMOD 3] :=
    (Int.ModEq.refl 1).add ((Int.mod_modEq _ _).symm.mul ((Int.mod_modEq _ _).symm.pow 2))
  rw [hmod.dvd_iff]
  rcases hηr with h | h <;> rcases hxr with hx | hx | hx <;> norm_num [h, hx]

/-- Every normalized p-fold step adds one divisibility digit uniformly
exactly on the stated odd-prime and cubic residue classes. -/
theorem uniform_normalized_threshold (p : ℕ) (α : ℤ)
    (hp : p.Prime) (h3 : 3 ≤ p) (ha : (p : ℤ) ∣ α) :
    (∀ (x y : ℤ) (n : ℕ),
      y * evenPart p α x ≡ x * oddPart p α x [ZMOD (p : ℤ) ^ (n + 1)] →
      ((p : ℤ) ^ (n + 1) ∣ y ↔ (p : ℤ) ^ n ∣ x)) ↔
    (5 ≤ p ∨ (p = 3 ∧ ∃ η : ℤ, α = 3 * η ∧ ¬ η ≡ 2 [ZMOD 3])) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rcases le_or_gt 5 p with h5 | hlt
  · refine ⟨fun _ => Or.inl h5, ?_⟩
    intro _ x y n hy
    have hend : (p : ℤ) ^ 2 ∣ α ^ ((p - 1) / 2) * x ^ (p - 1) :=
      dvd_mul_of_dvd_left
        ((pow_dvd_pow (p : ℤ) (show 2 ≤ (p - 1) / 2 by omega)).trans
          (pow_dvd_pow_of_dvd ha _)) _
    obtain ⟨e, he⟩ := dvd_add hend (odd_residue p α x hp h3 ha).symm.dvd
    have ho : oddPart p α x = (p : ℤ) * (1 + (p : ℤ) * e) := by linarith
    exact (normalized_quotient p α x y _ n hp0 ha ho hy).trans
      ((isCoprime_one_right.add_mul_left_right e).pow_left (m := n)).dvd_mul_right_iff
  · have heq : p = 3 := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
      omega
    subst p
    obtain ⟨η, rfl⟩ := ha
    refine ⟨?_, ?_⟩
    · intro hall
      refine Or.inr ⟨rfl, η, rfl, ?_⟩
      intro hη
      obtain ⟨e, he⟩ := oddPart_three_quotient η 1
      have hone : (3 : ℤ) ∣ 1 + η := by
        have hr := (Int.ModEq.refl 1).add hη
        exact hr.dvd_iff.mpr (by norm_num)
      have hodd : (3 : ℤ) ^ 2 ∣ oddPart 3 (3 * η) 1 := by
        rw [he, one_pow, mul_one, pow_two]
        exact mul_dvd_mul (dvd_refl _) (dvd_add hone (dvd_mul_right _ _))
      have hy : 0 * evenPart 3 (3 * η) 1 ≡ 1 * oddPart 3 (3 * η) 1 [ZMOD (3 : ℤ) ^ 2] := by
        simpa using Int.modEq_zero_iff_dvd.mpr hodd |>.symm
      have hf := (hall 1 0 1 hy).mp (dvd_zero _)
      norm_num at hf
    · intro h x y n hy
      obtain ⟨ζ, hζ, hgood⟩ := h.resolve_left (by decide) |>.2
      have hζη : ζ = η := by omega
      subst ζ
      obtain ⟨e, he⟩ := oddPart_three_quotient η x
      have hc : IsCoprime (3 : ℤ) (1 + η * x ^ 2) :=
        (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).coprime_iff_not_dvd.mpr
          (cubic_unit η x hgood)
      exact (normalized_quotient 3 (3 * η) x y _ n hp0 (dvd_mul_right _ _) he hy).trans
        ((hc.add_mul_left_right e).pow_left (m := n)).dvd_mul_right_iff

end D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum
