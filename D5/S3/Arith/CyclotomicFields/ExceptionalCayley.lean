/- GID: D5/S3/Arith/CyclotomicFields/ExceptionalCayley
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ExceptionalCayley
   mirror-E: none(waiver:exact-exceptional-cayley-gap-coordinates)
   anchors: []
   utility: none
   digest: Raw exceptional three-adic power thresholds and exact primitive-gap coefficient readout. -/

import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.ExceptionalCayley

private theorem coprime_three (k : ℤ) : IsCoprime (3 : ℤ) (1 + 3*k) :=
  ⟨-k, 1, by ring⟩

private theorem mul_right_dvd_three_pow (n : ℕ) (a b : ℤ)
    (h : IsCoprime (3 : ℤ) b) :
    (3 : ℤ)^n ∣ a*b ↔ (3 : ℤ)^n ∣ a :=
  ⟨h.pow_left.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-- An actual normalized Cayley triple has the exceptional initial jump
at the primitive coordinate one, at every tested precision. -/
theorem initial_triple_threshold (a y : ℤ) (n : ℕ)
    (hy : y*(1+3*a) ≡ 3+a [ZMOD (3 : ℤ)^n]) :
    (3 : ℤ)^n ∣ y ↔ (3 : ℤ)^n ∣ 3+a :=
  (mul_right_dvd_three_pow n y (1+3*a) (coprime_three a)).symm.trans hy.dvd_iff

/-- On the nonprimitive additive coset, there is exactly one new digit,
even for an exceptional coefficient. -/
theorem subsequent_triple_threshold (a x y : ℤ) (n : ℕ)
    (ha : (3 : ℤ) ∣ a) (hx : (3 : ℤ) ∣ x)
    (hy : y*(1+3*a*x^2) ≡ x*(3+a*x^2) [ZMOD (3 : ℤ)^(n+1)]) :
    (3 : ℤ)^(n+1) ∣ y ↔ (3 : ℤ)^n ∣ x := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hx
  have hden : IsCoprime (3 : ℤ) (1+3*a*x^2) := by
    rw [show 1+3*a*x^2 = 1+3*(a*x^2) by ring]
    exact coprime_three _
  rw [← mul_right_dvd_three_pow (n+1) y _ hden, hy.dvd_iff]
  have hnum : x*(3+a*x^2) = 3*(x*(1+3*(3*u*v^2))) := by
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hv]
    ring
  rw [hnum, pow_succ', mul_dvd_mul_iff_left (show (3 : ℤ) ≠ 0 by decide)]
  exact mul_right_dvd_three_pow n x _ (coprime_three _)

/-- The actual primitive gap centers and their coefficients have identical
3-power congruences, with no inverse operation in the statement. -/
theorem primitive_center_isometry (a b d e : ℤ) (n : ℕ)
    (ha : (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b)
    (hd : d*(1-a)^2 ≡ 16*a [ZMOD (3 : ℤ)^n])
    (he : e*(1-b)^2 ≡ 16*b [ZMOD (3 : ℤ)^n]) :
    (d ≡ e [ZMOD (3 : ℤ)^n]) ↔ (a ≡ b [ZMOD (3 : ℤ)^n]) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have hua : IsCoprime (3 : ℤ) ((1-a)^2) := by
    apply IsCoprime.pow_right
    rw [hu, show 1-(3 : ℤ)*u = 1+3*(-u) by ring]
    exact coprime_three _
  have hub : IsCoprime (3 : ℤ) ((1-b)^2) := by
    apply IsCoprime.pow_right
    rw [hv, show 1-(3 : ℤ)*v = 1+3*(-v) by ring]
    exact coprime_three _
  have h16 : IsCoprime (3 : ℤ) 16 := coprime_three 5
  have hK : IsCoprime (3 : ℤ) ((1-a*b)*16) := by
    apply IsCoprime.mul_right _ h16
    rw [hu, hv, show 1-(3 : ℤ)*u*(3*v) = 1+3*(-3*u*v) by ring]
    exact coprime_three _
  have hcross := (hd.mul (show (1-b)^2 ≡ (1-b)^2 [ZMOD (3 : ℤ)^n] by rfl)).sub
    (he.mul (show (1-a)^2 ≡ (1-a)^2 [ZMOD (3 : ℤ)^n] by rfl))
  have hcross' : (d-e)*((1-a)^2*(1-b)^2) ≡ (a-b)*((1-a*b)*16)
      [ZMOD (3 : ℤ)^n] := by convert hcross using 1 <;> ring
  have hzero : ((d-e)*((1-a)^2*(1-b)^2) ≡ 0 [ZMOD (3 : ℤ)^n]) ↔
      ((a-b)*((1-a*b)*16) ≡ 0 [ZMOD (3 : ℤ)^n]) :=
    ⟨fun h => hcross'.symm.trans h, fun h => hcross'.trans h⟩
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hzero' := (Int.modEq_zero_iff_dvd.trans
    (mul_right_dvd_three_pow n _ _ (hua.mul_right hub))).symm.trans
    (hzero.trans (Int.modEq_zero_iff_dvd.trans (mul_right_dvd_three_pow n _ _ hK)))
  rw [show e-d = -(d-e) by ring, show b-a = -(a-b) by ring]
  simpa only [dvd_neg] using hzero'

/-- Cubing the raw coefficients of u + v√a. -/
def rawCube (a : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1^3 + 3*a*z.1*z.2^2, z.2*(3*z.1^2 + a*z.2^2))

/-- The raw coefficients of the primitive generator to power 3^(k+1). -/
def rawTower (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => rawCube a (1, 1)
  | k+1 => rawCube a (rawTower a k)

private theorem rawTower_mod_three (a : ℤ) (ha : (3 : ℤ) ∣ a) (k : ℕ) :
    (rawTower a k).1 ≡ 1 [ZMOD 3] ∧ (3 : ℤ) ∣ (rawTower a k).2 := by
  induction k with
  | zero =>
    change (1^3+3*a*1*1^2 : ℤ) ≡ 1 [ZMOD 3] ∧
      (3 : ℤ) ∣ 1*(3*1^2+a*1^2)
    constructor
    · rw [Int.modEq_iff_dvd]
      exact ⟨-a, by ring⟩
    · obtain ⟨b, hb⟩ := ha
      exact ⟨1+b, by rw [hb]; ring⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih.2
    have hu : 3 ∣ (rawTower a k).1-1 := by
      obtain ⟨q, hq⟩ := ih.1.symm.dvd
      exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hu
    have hU : (rawTower a k).1 = 1+3*q := by
      calc
        _ = 1+((rawTower a k).1-1) := by ring
        _ = _ := by rw [hq]
    simp only [rawTower, rawCube]
    constructor
    · rw [Int.modEq_iff_dvd, hU]
      refine ⟨-(3*q+9*q^2+9*q^3+a*(1+3*q)*(rawTower a k).2^2), ?_⟩
      ring
    · rw [hm]
      exact ⟨m*(3*(rawTower a k).1^2+a*(3*m)^2), by ring⟩

/-- Every raw power at index 3^(k+1) measures the same exceptional
initial jump, shifted by exactly k. The statement includes saturation
and does not require a modular representative for the normalized parameter. -/
theorem rawTower_threshold (a : ℤ) (ha : (3 : ℤ) ∣ a) (k n : ℕ) :
    (3 : ℤ)^(n+k) ∣ (rawTower a k).2 ↔ (3 : ℤ)^n ∣ 3+a := by
  induction k with
  | zero => simp [rawTower, rawCube]
  | succ k ih =>
    obtain ⟨r, hr⟩ := (rawTower_mod_three a ha k).1.symm.dvd
    obtain ⟨v, hv⟩ := (rawTower_mod_three a ha k).2
    obtain ⟨u, hu⟩ := ha
    let U := (rawTower a k).1
    let V := (rawTower a k).2
    have hU : U = 1+3*r := by
      change U-1 = 3*r at hr
      calc
        U = 1+(U-1) := by ring
        _ = _ := by rw [hr]
    have hV : V = 3*v := hv
    have hf : V*(3*U^2+a*V^2) =
        3*(V*(1+3*(2*r+3*r^2+3*u*v^2))) := by
      conv_lhs => rw [hU, hV, hu]
      conv_rhs => rw [hV]
      ring
    change (3 : ℤ)^((n+k)+1) ∣ V*(3*U^2+a*V^2) ↔ _
    rw [hf, pow_succ', mul_dvd_mul_iff_left (show (3 : ℤ) ≠ 0 by decide)]
    exact (mul_right_dvd_three_pow (n+k) V _ (coprime_three _)).trans ih

/-- Two square-equivalent valuation-one coefficients with equal jump depth
have distinct primitive centers modulo 27. -/
theorem primitive_gap_digit_fixture :
    ((33 : ℤ)*(1-6)^2 ≡ 16*6 [ZMOD 81]) ∧
    ((69 : ℤ)*(1-15)^2 ≡ 16*15 [ZMOD 81]) ∧
    ¬ ((33 : ℤ) ≡ 69 [ZMOD 27]) := by decide


end D5.S3.Arith.CyclotomicFields.ExceptionalCayley
