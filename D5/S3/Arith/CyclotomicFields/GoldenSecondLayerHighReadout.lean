/- GID: D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout
   mirror-E: none(waiver:finite-laurent-high-index-convolution)
   anchors: []
   utility: none
   digest: High prime-free divisor readout isolates the leading shifted coefficient of a Frobenius difference. -/

import D5.S3.Arith.CyclotomicFields.GoldenLaurentNormConductor

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.GoldenSecondLayerHighReadout

open D5.S3.Arith.CyclotomicFields.GoldenLaurentNormConductor

/-- Coefficients of D(X^p)-D(X), written without choosing a polynomial carrier. -/
def frobeniusDifference {R : Type*} [Ring R] (p : ℕ) (D : ℕ → R) (n : ℕ) : R :=
  (if p ∣ n then D (n / p) else 0) - D n

/-- The literal coefficient of -L(X)(D(X^p)-D(X)). -/
def negativeConvolution {R : Type*} [Ring R] (p : ℕ)
    (L D : ℕ → R) (n : ℕ) : R :=
  -∑ a ∈ Finset.range (n+1), L a * frobeniusDifference p D (n-a)

theorem high_convolution_coefficient {R : Type*} [Ring R] [Nontrivial R]
    (p w m i : ℕ) (L D : ℕ → R)
    (hi : w < i) (hip : ¬ p ∣ i)
    (hmonic : L w = 1)
    (hsupport : ∀ a, L a ≠ 0 → p ∣ a ∧ (a = w ∨ a+m ≤ w))
    (hD : ∀ n, m < n → D n = 0) :
    negativeConvolution p L D i = D (i-w) := by
  have hw : w ∈ Finset.range (i+1) := Finset.mem_range.mpr (by omega)
  have hwp : p ∣ w := (hsupport w (by rw [hmonic]; exact one_ne_zero)).1
  have hin : ¬ p ∣ i-w := by
    intro hn
    have ht := Nat.dvd_add hwp hn
    rw [Nat.add_sub_of_le (Nat.le_of_lt hi)] at ht
    exact hip ht
  unfold negativeConvolution
  rw [Finset.sum_eq_single w]
  · simp [frobeniusDifference, hmonic, hin]
  · intro a ha haw
    by_cases hz : L a = 0
    · simp [hz]
    have hap := hsupport a hz
    have ha_le : a ≤ i := by have := Finset.mem_range.mp ha; omega
    have hsmall : a+m ≤ w := hap.2.resolve_left haw
    have hlarge : m < i-a := by omega
    have hn : ¬ p ∣ i-a := by
      intro hd
      have ht := Nat.dvd_add hap.1 hd
      rw [Nat.add_sub_of_le ha_le] at ht
      exact hip ht
    simp [frobeniusDifference, hn, hD (i-a) hlarge]
  · exact fun h => (h hw).elim

/-- Above half the readout cutoff only one positive multiple can survive. -/
theorem high_divisor_readout {R : Type*} [Semiring R]
    (H : ℕ → R) (d i : ℕ) (h0 : H 0 = 0)
    (hi : 0 < i) (hid : i < d) (hh : d ≤ 2*i) :
    divisorReadout H d i = (i : R) * H i := by
  unfold divisorReadout
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro n hn hni
    split_ifs with h
    · obtain ⟨k,hk⟩ := h
      have hnd := Finset.mem_range.mp hn
      have hklt : k < 2 := by
        by_contra hn'
        have hmul : i*2 ≤ i*k := Nat.mul_le_mul_left i (by omega)
        omega
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with hk0 | hk1
      · simp [hk0] at hk
        simpa [hk] using h0
      · simp [hk1] at hk
        exact (hni hk).elim
    · rfl
  · exact fun h => (h (Finset.mem_range.mpr hid)).elim

/-- A high fundamental row sees the coefficient of the unique leading
translation; all lower translations and Frobenius terms vanish. This
consumes the protected finite Laurent divisor readout itself. -/
theorem high_frobenius_divisor_readout {R : Type*} [Ring R] [Nontrivial R]
    (p w m d i : ℕ) (L D : ℕ → R)
    (hi : w < i) (hip : ¬ p ∣ i) (hid : i < d) (hh : d ≤ 2*i)
    (hzero : negativeConvolution p L D 0 = 0)
    (hmonic : L w = 1)
    (hsupport : ∀ a, L a ≠ 0 → p ∣ a ∧ (a = w ∨ a+m ≤ w))
    (hD : ∀ n, m < n → D n = 0) :
    divisorReadout (negativeConvolution p L D) d i = (i : R) * D (i-w) := by
  rw [high_divisor_readout _ d i hzero (by omega) hid hh,
      high_convolution_coefficient p w m i L D hi hip hmonic hsupport hD]

end D5.S3.Arith.CyclotomicFields.GoldenSecondLayerHighReadout
