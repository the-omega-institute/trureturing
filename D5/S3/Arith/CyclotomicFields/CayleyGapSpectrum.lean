/- GID: D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/CayleyGapSpectrum
   mirror-E: none(waiver:exact-cayley-gap-spectrum-coordinates)
   anchors: []
   utility: none
   digest: Exact projective Cayley valuation and modular doubled-trace square readout. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum

private def oddTerms (p : ℕ) : Finset ℕ :=
  (Finset.range (p + 1)).filter fun j => j % 2 = 1

/-- Odd part of the Cayley p-fold binomial, after removing one x. -/
def oddPart (p : ℕ) (α x : ℤ) : ℤ :=
  ∑ j ∈ oddTerms p, (p.choose j : ℤ) * α ^ ((j - 1) / 2) * x ^ (j - 1)

private theorem tail_dvd (p : ℕ) (α x : ℤ)
    (hp : p.Prime) (h3 : 3 ≤ p) (ha : (p : ℤ) ∣ α)
    (hallow : 5 ≤ p ∨ (p : ℤ)^2 ∣ α) (j : ℕ)
    (hj : j ∈ (oddTerms p).erase 1) :
    (p : ℤ)^2 ∣ (p.choose j : ℤ) * α ^ ((j - 1) / 2) * x ^ (j - 1) := by
  have h0 := Finset.mem_erase.mp hj
  have h1 := Finset.mem_filter.mp h0.2
  have hjp : j ≤ p := by have := Finset.mem_range.mp h1.1; omega
  have hj3 : 3 ≤ j := by have := h1.2; have := h0.1; omega
  apply dvd_mul_of_dvd_left
  rcases lt_or_eq_of_le hjp with hlt | he
  · have hc : (p : ℤ) ∣ (p.choose j : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hlt)
    have hr : (p : ℤ) ∣ α ^ ((j - 1) / 2) :=
      ha.trans (dvd_pow_self _ (by omega))
    simpa only [pow_two] using mul_dvd_mul hc hr
  · subst j
    apply dvd_mul_of_dvd_right
    rcases hallow with hh | hh
    · exact (pow_dvd_pow (p : ℤ) (show 2 ≤ (p - 1) / 2 by omega)).trans
        (pow_dvd_pow_of_dvd ha _)
    · exact hh.trans (dvd_pow_self _ (by omega))

theorem oddPart_unit_factor (p : ℕ) (α x : ℤ)
    (hp : p.Prime) (h3 : 3 ≤ p) (ha : (p : ℤ) ∣ α)
    (hallow : 5 ≤ p ∨ (p : ℤ)^2 ∣ α) :
    ∃ e : ℤ, oddPart p α x = (p : ℤ) * (1 + (p : ℤ) * e) := by
  have h1 : 1 ∈ oddTerms p := by simp [oddTerms]; omega
  obtain ⟨e, he⟩ := Finset.dvd_sum (s := (oddTerms p).erase 1)
    (fun j hj => tail_dvd p α x hp h3 ha hallow j hj)
  refine ⟨e, ?_⟩
  unfold oddPart
  rw [← Finset.sum_erase_add (oddTerms p)
       (fun j => (p.choose j : ℤ) * α ^ ((j - 1) / 2) * x ^ (j - 1)) h1, he]
  simp only [Nat.choose_one_right, Nat.sub_self, Nat.zero_div, pow_zero, mul_one]
  ring

private theorem one_add_coprime (p q : ℤ) :
    IsCoprime p (1 + p * q) := ⟨-q, 1, by ring⟩

/-- The odd numerator increases every finite p-power divisibility threshold by one. -/
theorem oddPart_recursive_dvd (p : ℕ) (α x : ℤ) (n : ℕ)
    (hp : p.Prime) (h3 : 3 ≤ p) (ha : (p : ℤ) ∣ α)
    (hallow : 5 ≤ p ∨ (p : ℤ)^2 ∣ α) :
    (p : ℤ) ^ (n+1) ∣ x * oddPart p α x ↔ (p : ℤ) ^ n ∣ x := by
  obtain ⟨e, he⟩ := oddPart_unit_factor p α x hp h3 ha hallow
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [he, pow_succ', show x * ((p : ℤ) * (1 + (p : ℤ)*e)) =
    (p : ℤ) * (x * (1 + (p : ℤ)*e)) by ring, mul_dvd_mul_iff_left hp0]
  exact ⟨(one_add_coprime (p : ℤ) e).pow_left.dvd_of_dvd_mul_right,
    fun h => dvd_mul_of_dvd_left h _⟩

private def evenTerms (p : ℕ) : Finset ℕ :=
  (Finset.range (p + 1)).filter fun j => j % 2 = 0

/-- Even part of the same p-fold binomial. -/
def evenPart (p : ℕ) (α x : ℤ) : ℤ :=
  ∑ j ∈ evenTerms p, (p.choose j : ℤ) * α ^ (j / 2) * x ^ j

theorem evenPart_unit_factor (p : ℕ) (α x : ℤ) (ha : (p : ℤ) ∣ α) :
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

/-- In the normalized projective Cayley step there is exactly one new
p-valuation digit, stated on the actual pair of binomial coordinates. -/
theorem normalized_p_step (p : ℕ) (α x y : ℤ) (n : ℕ)
    (hp : p.Prime) (h3 : 3 ≤ p) (ha : (p : ℤ) ∣ α)
    (hallow : 5 ≤ p ∨ (p : ℤ)^2 ∣ α)
    (hy : y * evenPart p α x ≡ x * oddPart p α x [ZMOD (p : ℤ)^(n+1)]) :
    (p : ℤ)^(n+1) ∣ y ↔ (p : ℤ)^n ∣ x := by
  obtain ⟨e, he⟩ := evenPart_unit_factor p α x ha
  have hu := (one_add_coprime (p : ℤ) e).pow_left (m := n+1)
  have hv : (p : ℤ)^(n+1) ∣ y * evenPart p α x ↔ (p : ℤ)^(n+1) ∣ y := by
    rw [he]
    exact ⟨hu.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  exact hv.symm.trans (hy.dvd_iff.trans (oddPart_recursive_dvd p α x n hp h3 ha hallow))

/-- Cleared normalized trace of the doubled Cayley rotation. -/
theorem doubled_trace_polynomial {R : Type*} [CommRing R] (α x : R) :
    2 * ((1+α*x^2)^2 + α*(2*x)^2 - (1-α*x^2)^2) = 4*α*(2*x)^2 := by ring

/-- The doubled trace is the square of the second Cayley coordinate.
The actual modular relations use no square-root choice or division by p. -/
theorem doubled_trace_square (p α x z gap : ℤ) (n : ℕ) (ha : p ∣ α)
    (hz : z*(1-α*x^2) ≡ 2*x [ZMOD p^n])
    (hg : gap*(1-α*x^2)^2 ≡
      2*((1+α*x^2)^2+α*(2*x)^2-(1-α*x^2)^2) [ZMOD p^n]) :
    gap ≡ 4*α*z^2 [ZMOD p^n] := by
  obtain ⟨q, hq⟩ := ha
  have hb : IsCoprime p (1-α*x^2) := by
    refine ⟨q*x^2, 1, ?_⟩
    rw [hq]
    ring
  have hu := (hb.pow_right (n := 2)).pow_left (m := n)
  have hz' : (4*α*z^2)*(1-α*x^2)^2 ≡ 4*α*(2*x)^2 [ZMOD p^n] := by
    have h := (show 4*α ≡ 4*α [ZMOD p^n] by rfl).mul (hz.pow 2)
    convert h using 1; ring
  rw [doubled_trace_polynomial] at hg
  have hdiff := (hg.trans hz'.symm).dvd
  rw [show 4*α*z^2*(1-α*x^2)^2-gap*(1-α*x^2)^2 =
     (4*α*z^2-gap)*(1-α*x^2)^2 by ring] at hdiff
  exact Int.modEq_iff_dvd.mpr (hu.dvd_of_dvd_mul_right hdiff)

/-- Difference across the second Cayley map, cleared of its unit denominators. -/
theorem secondCayley_cross (α x y : ℤ) :
    2*x*(1-α*y^2) - 2*y*(1-α*x^2) =
      (x-y) * (2*(1+α*x*y)) := by ring

/-- It preserves all p-power congruences after accounting for its unit denominators. -/
theorem secondCayley_cross_dvd (p α x y : ℤ) (n : ℕ)
    (ha : p ∣ α) (hodd : IsCoprime p 2) :
    p^n ∣ 2*x*(1-α*y^2) - 2*y*(1-α*x^2) ↔ p^n ∣ x-y := by
  obtain ⟨q, rfl⟩ := ha
  have hu : IsCoprime p (1+(p*q)*x*y) := by
    convert one_add_coprime p (q*x*y) using 2; ring
  have h := (hodd.mul_right hu).pow_left (m := n)
  rw [secondCayley_cross]
  exact ⟨h.dvd_of_dvd_mul_right, fun hd => dvd_mul_of_dvd_left hd _⟩

/-- A normalized modular second Cayley chart is an isometry at every
p-power precision, not merely a rational difference identity. -/
theorem secondCayley_normalized_dvd (p α x y z w : ℤ) (n : ℕ)
    (ha : p ∣ α) (hodd : IsCoprime p 2)
    (hz : z*(1-α*x^2) ≡ 2*x [ZMOD p^n])
    (hw : w*(1-α*y^2) ≡ 2*y [ZMOD p^n]) :
    p^n ∣ z-w ↔ p^n ∣ x-y := by
  obtain ⟨q, hq⟩ := ha
  have unitAt (s : ℤ) : IsCoprime p (1-α*s^2) := by
    refine ⟨q*s^2, 1, ?_⟩
    rw [hq]
    ring
  have hu := ((unitAt x).mul_right (unitAt y)).pow_left (m := n)
  have hc : (z-w)*((1-α*x^2)*(1-α*y^2)) ≡
      2*x*(1-α*y^2) - 2*y*(1-α*x^2) [ZMOD p^n] := by
    have h1 := hz.mul (show 1-α*y^2 ≡ 1-α*y^2 [ZMOD p^n] by rfl)
    have h2 := hw.mul (show 1-α*x^2 ≡ 1-α*x^2 [ZMOD p^n] by rfl)
    convert h1.sub h2 using 1; ring
  have hdiv : p^n ∣ (z-w)*((1-α*x^2)*(1-α*y^2)) ↔ p^n ∣ z-w :=
    ⟨hu.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  exact hdiv.symm.trans (hc.dvd_iff.trans (secondCayley_cross_dvd p α x y n ⟨q,hq⟩ hodd))

/-- The p=3 boundary depends on the first ramified digit, not just valuation a=1. -/
theorem three_unit_square_side (η x : ℤ) (hη : η ≡ 1 [ZMOD 3]) :
    ¬ (3 : ℤ) ∣ 1 + η*x^2 := by
  intro h
  obtain ⟨k,hk⟩ := h
  have hmod : (1 + η*x^2) ≡ (1 + x^2) [ZMOD 3] := by
    simpa only [one_mul] using (Int.ModEq.add (show (1 : ℤ) ≡ 1 [ZMOD 3] by rfl)
      (hη.mul (show x^2 ≡ x^2 [ZMOD 3] by rfl)))
  have hdiv : (3 : ℤ) ∣ 1+x^2 := by
    obtain ⟨z, hz⟩ := hmod.dvd
    exact ⟨k+z, by linarith⟩
  have hr : 0 ≤ x % 3 ∧ x % 3 < 3 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hd : x ≡ x % 3 [ZMOD 3] := by unfold Int.ModEq; simp
  have he : (1+x^2) ≡ (1+(x%3)^2) [ZMOD 3] :=
    Int.ModEq.add (by rfl) (hd.pow 2)
  have hf : (3 : ℤ) ∣ 1+(x%3)^2 := by
    obtain ⟨d,hd⟩ := hdiv
    obtain ⟨e,he⟩ := he.dvd
    exact ⟨d+e, by linarith⟩
  rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with hh | hh | hh <;>
    rw [hh] at hf <;> norm_num at hf

theorem three_oddPart (α x : ℤ) : oddPart 3 α x = 3 + α*x^2 := by
  rw [oddPart, show oddTerms 3 = ({1,3} : Finset ℕ) by decide]
  norm_num [Finset.sum_insert]

theorem three_square_side_step (η x : ℤ) (n : ℕ) (hη : η ≡ 1 [ZMOD 3]) :
    (3 : ℤ)^(n+1) ∣ x * oddPart 3 (3*η) x ↔ (3 : ℤ)^n ∣ x := by
  let t := 1 + η*x^2
  have hnt : ¬ (3 : ℤ) ∣ t := three_unit_square_side η x hη
  have hd : (Int.gcd 3 t : ℤ) ∣ (3 : ℤ) := Int.gcd_dvd_left _ _
  have hdn : Int.gcd 3 t ∣ 3 := Int.natCast_dvd_natCast.mp hd
  have hp : Nat.Prime 3 := by decide
  have hg : Int.gcd 3 t = 1 := by
    by_contra hn
    have he := (hp.dvd_iff_eq hn).mp hdn
    apply hnt
    simpa [← he] using (Int.gcd_dvd_right (3 : ℤ) t)
  have hc : IsCoprime (3 : ℤ) t := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hx : x * oddPart 3 (3*η) x = 3*(x*t) := by rw [three_oddPart]; dsimp [t]; ring
  rw [hx, pow_succ', mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)]
  exact ⟨(hc.pow_left (m := n)).dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-- With alpha=−3, the odd part at x=1 vanishes: an unconditional
    valuation-one step at p=3 would be false. -/
theorem three_negative_fixture : oddPart 3 (-3) 1 = 0 := by decide

end D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum
