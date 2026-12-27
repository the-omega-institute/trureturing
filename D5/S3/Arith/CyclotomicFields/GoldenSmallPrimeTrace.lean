/- GID: D5/S3/Arith/CyclotomicFields/GoldenSmallPrimeTrace
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenSmallPrimeTrace
   mirror-E: none(waiver:exact-small-prime-scalar-arithmetic)
   anchors: []
   utility: none
   digest: Signed dyadic square-lift and collision identities, ramified fifth step threshold, and literal Cayley trace cross-congruence. -/
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Arith.CyclotomicFields.GoldenSmallPrimeTrace

/-- An odd square is one modulo eight, including signed inputs. -/
theorem odd_square_mod_eight (a : ℤ) : (8 : ℤ) ∣ (2*a+1)^2-1 := by
  have ha : a=2*(a/2) ∨ a=2*(a/2)+1 := by omega
  rcases ha with h | h
  · refine ⟨(a/2)*(2*(a/2)+1), ?_⟩
    calc
      (2*a+1)^2-1 = 4*a*(a+1) := by ring
      _ = 8*((a/2)*(2*(a/2)+1)) := by
        linear_combination 4*(a+1+2*(a/2))*h
  · refine ⟨(a/2+1)*(2*(a/2)+1), ?_⟩
    calc
      (2*a+1)^2-1 = 4*a*(a+1) := by ring
      _ = 8*((a/2+1)*(2*(a/2)+1)) := by
        linear_combination 4*(a+2*(a/2)+2)*h

/-- Exact dyadic next-bit toggle. For q=n+3 the shift by 2^(q-1)
changes the square by 2^q modulo 2^(q+1). -/
theorem dyadic_next_bit_toggle (a : ℤ) (n : ℕ) :
    (2*a+1+4*(2:ℤ)^n)^2 ≡
      (2*a+1)^2+8*(2:ℤ)^n [ZMOD 16*(2:ℤ)^n] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(a+(2:ℤ)^n), ?_⟩
  ring

/-- The other lift, by 2^q, preserves the square modulo 2^(q+1). -/
theorem dyadic_next_bit_preserve (u : ℤ) (n : ℕ) :
    (u+8*(2:ℤ)^n)^2 ≡ u^2 [ZMOD 16*(2:ℤ)^n] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(u+4*(2:ℤ)^n), ?_⟩
  ring

/-- Opposite-parity factors cannot both contribute to the same dyadic
divisibility. This is the exact collision relation after taking the two
linear half-difference/half-sum factors of odd squares. -/
theorem dyadic_half_factor_collision (a b : ℤ) (n : ℕ) :
    (2:ℤ)^n ∣ (a-b)*(a+b+1) ↔
      (2:ℤ)^n ∣ a-b ∨ (2:ℤ)^n ∣ a+b+1 := by
  constructor
  · intro hd
    have hp : (a-b)%2=1 ∨ (a+b+1)%2=1 := by omega
    rcases hp with h | h
    · have he : a-b=1+2*((a-b)/2) := by omega
      have hc : IsCoprime (2:ℤ) (a-b) := by
        rw [he]
        exact isCoprime_one_right.add_mul_left_right _
      have hh : (2:ℤ)^n ∣ (a+b+1)*(a-b) := by simpa [mul_comm] using hd
      exact Or.inr (((hc.pow_left (m := n)).dvd_mul_right_iff).mp hh)
    · have he : a+b+1=1+2*((a+b+1)/2) := by omega
      have hc : IsCoprime (2:ℤ) (a+b+1) := by
        rw [he]
        exact isCoprime_one_right.add_mul_left_right _
      exact Or.inl (((hc.pow_left (m := n)).dvd_mul_right_iff).mp hd)
  · intro h
    rcases h with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _

/-- Exact odd-square fibre relation, in arbitrary signed representatives:
at precision q=n+2 the roots differ or add by a multiple of 2^(q-1).
In particular this captures the four-root classes at q≥3. -/
theorem dyadic_odd_square_collision (a b : ℤ) (n : ℕ) :
    (2:ℤ)^(n+2) ∣ (2*a+1)^2-(2*b+1)^2 ↔
      (2:ℤ)^(n+1) ∣ (2*a+1)-(2*b+1) ∨
      (2:ℤ)^(n+1) ∣ (2*a+1)+(2*b+1) := by
  rw [show (2*a+1)^2-(2*b+1)^2=4*((a-b)*(a+b+1)) by ring,
    show (2*a+1)-(2*b+1)=2*(a-b) by ring,
    show (2*a+1)+(2*b+1)=2*(a+b+1) by ring,
    show (2:ℤ)^(n+2)=4*(2:ℤ)^n by rw [pow_add]; ring,
    show (2:ℤ)^(n+1)=2*(2:ℤ)^n by rw [pow_succ'],
    mul_dvd_mul_iff_left (by norm_num : (4:ℤ)≠0)]
  simp only [mul_dvd_mul_iff_left (by norm_num : (2:ℤ)≠0)]
  exact dyadic_half_factor_collision a b n

/-- The raw fifth odd-coefficient step has precisely one additional
five-adic divisibility digit when the real coordinate is one modulo five.
No normalization by a chosen slope is needed. -/
theorem ramified_fifth_odd_threshold (k V : ℤ) (n : ℕ) :
    (5:ℤ)^(n+1) ∣
      5*V*((1+5*k)^4+10*(1+5*k)^2*V^2+5*V^4) ↔
        (5:ℤ)^n ∣ V := by
  let e : ℤ := 4*k+30*k^2+100*k^3+125*k^4+2*(1+5*k)^2*V^2+V^4
  have he : (1+5*k)^4+10*(1+5*k)^2*V^2+5*V^4=1+5*e := by
    dsimp [e]
    ring
  have hc : IsCoprime (5:ℤ) (1+5*e) := isCoprime_one_right.add_mul_left_right e
  rw [he,pow_succ',show 5*V*(1+5*e)=5*(V*(1+5*e)) by ring,
    mul_dvd_mul_iff_left (by norm_num : (5:ℤ)≠0)]
  exact (hc.pow_left (m := n)).dvd_mul_right_iff

/-- Trace-gap cross-multiplication for the literal Cayley
chart. This is the exact dyadic relabelling numerator before dividing by four. -/
theorem dyadic_trace_cross_congruence (m x y t u : ℤ)
    (ht : t*(1-5*x^2) ≡ 20*x^2 [ZMOD m])
    (hu : u*(1-5*y^2) ≡ 20*y^2 [ZMOD m]) :
    (t-u)*(1-5*x^2)*(1-5*y^2) ≡ 20*(x^2-y^2) [ZMOD m] := by
  have h := (ht.mul (Int.ModEq.refl (1-5*y^2))).sub
    (hu.mul (Int.ModEq.refl (1-5*x^2)))
  convert h using 1 <;> ring

end D5.S3.Arith.CyclotomicFields.GoldenSmallPrimeTrace
