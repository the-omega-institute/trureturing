/- GID: D5/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Cayley/DyadicObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An integral sum of three dyadic squares forces integral coordinates and a sharp signed quarter-turn obstruction. -/

import D5.S3.QuadraticForms.LegendreThreeSquares
import D5.S3.Geometry.UnitQuaternions.Cayley.Reachability
import Mathlib.Data.Dyadic

/-!
Omega original.

Descent on a common dyadic denominator forces integral coordinates on
three-square integral shells. A quarter-turn equality of Cayley lifts
then forces at least one of the two squared radii to be at least one.
-/

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.Cayley

private theorem denominator (d : Dyadic) :
    ∃ a : ℤ, ∃ n : ℕ, d.toRat = (a : ℚ) / 2 ^ n := by
  cases d with
  | zero => exact ⟨0, 0, by simp⟩
  | ofOdd a k ha =>
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow]
    cases k with
    | ofNat n =>
      refine ⟨a, n, ?_⟩
      rw [zpow_neg, show Int.ofNat n = (↑n : ℤ) from rfl, zpow_natCast, div_eq_mul_inv]
    | negSucc n =>
      refine ⟨a * 2 ^ (n + 1), 0, ?_⟩
      have hn : -(Int.negSucc n) = (↑(n + 1) : ℤ) := by omega
      rw [hn, zpow_natCast]
      push_cast
      simp

private theorem numerator_descent (n : ℕ) (a b c m : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = m * (2 ^ n) ^ 2) :
    ∃ a' b' c' : ℤ, a = a' * 2 ^ n ∧ b = b' * 2 ^ n ∧ c = c' * 2 ^ n := by
  induction n generalizing a b c with
  | zero => exact ⟨a, b, c, by simp⟩
  | succ n ih =>
    have hd : (4 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 := by
      refine ⟨m * (2 ^ n) ^ 2, ?_⟩
      rw [h, pow_succ]
      ring
    obtain ⟨⟨a₁, rfl⟩, ⟨b₁, rfl⟩, ⟨c₁, rfl⟩⟩ :=
      D5.S3.QuadraticForms.LegendreThreeSquares.even_of_sum_three_sq_four_dvd hd
    obtain ⟨a', b', c', ha, hb, hc⟩ := ih a₁ b₁ c₁ (by
      simp only [pow_succ (2 : ℤ) n] at h
      apply mul_left_cancel₀ (a := (4 : ℤ)) (by norm_num)
      linear_combination h)
    exact ⟨a', b', c', by rw [ha, pow_succ]; ring,
      by rw [hb, pow_succ]; ring, by rw [hc, pow_succ]; ring⟩

/-- A dyadic triple on an integral squared-radius sphere has integral coordinates. -/
theorem integral_of_sum_three_sq_eq_int (x y z : Dyadic) (m : ℤ)
    (h : x.toRat ^ 2 + y.toRat ^ 2 + z.toRat ^ 2 = m) :
    ∃ a b c : ℤ, x.toRat = a ∧ y.toRat = b ∧ z.toRat = c := by
  obtain ⟨a, i, hx⟩ := denominator x
  obtain ⟨b, j, hy⟩ := denominator y
  obtain ⟨c, k, hz⟩ := denominator z
  let n := i + j + k
  have lift (d : Dyadic) (v : ℤ) (l : ℕ) (hl : l ≤ n)
      (hd : d.toRat = (v : ℚ) / 2 ^ l) :
      d.toRat = ((v * 2 ^ (n-l) : ℤ) : ℚ) / 2 ^ n := by
    have hn : n = l + (n-l) := by omega
    rw [hd]
    push_cast
    have hp : (2 : ℚ) ^ n = 2 ^ l * 2 ^ (n - l) := by conv_lhs => rw [hn, pow_add]
    rw [hp]
    field_simp
  obtain ⟨a, ha⟩ : ∃ a : ℤ, x.toRat = (a : ℚ) / 2 ^ n :=
    ⟨_, lift x a i (by dsimp [n]; omega) hx⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, y.toRat = (b : ℚ) / 2 ^ n :=
    ⟨_, lift y b j (by dsimp [n]; omega) hy⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, z.toRat = (c : ℚ) / 2 ^ n :=
    ⟨_, lift z c k (by dsimp [n]; omega) hz⟩
  have H : a ^ 2 + b ^ 2 + c ^ 2 = m * (2 ^ n) ^ 2 := by
    have H' : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 =
        (m : ℚ) * ((2 : ℚ) ^ n) ^ 2 := by
      rw [ha, hb, hc] at h
      field_simp at h
      linarith
    exact_mod_cast H'
  obtain ⟨a', b', c', rfl, rfl, rfl⟩ := numerator_descent n a b c m H
  exact ⟨a', b', c', by rw [ha]; push_cast; field_simp,
    by rw [hb]; push_cast; field_simp, by rw [hc]; push_cast; field_simp⟩

private theorem eq_one_of_mul_eq_one_of_rat_bounds (x y : Dyadic)
    (h : x.toRat * y.toRat = 1) (hl : (1/2 : ℚ) < x.toRat) (hu : x.toRat < 2) :
    x.toRat = 1 := by
  have hxy : x * y = 1 := by rwa [← Dyadic.toRat_inj, Dyadic.toRat_mul]
  cases x with
  | zero => simp at h
  | ofOdd a i ha =>
    cases y with
    | zero => simp at h
    | ofOdd b j hb =>
      have hab : a*b = 1 := by
        change Dyadic.ofOdd (a*b) (i+j) _ = Dyadic.ofOdd 1 0 (by decide) at hxy
        exact Dyadic.ofOdd.inj hxy |>.1
      have ha₁ : a = 1 := by
        obtain ⟨h₁, _⟩ | ⟨h₁, _⟩ := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab
        · exact h₁
        · have hh := hl
          rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, h₁] at hh
          have hp : 0 < (2 : ℚ) ^ (-i) := zpow_pos (by norm_num) _
          push_cast at hh
          linarith
      subst a
      simp only [Dyadic.toRat_ofOdd_eq_mul_two_pow, Int.cast_one, one_mul] at hl hu ⊢
      have hzero : i = 0 := by
        by_contra hzero
        rcases lt_or_gt_of_ne hzero with hn | hp
        · have hb : (2 : ℚ) ^ (1 : ℤ) ≤ 2 ^ (-i) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          norm_num only [zpow_one, zpow_neg_one] at hb
          exact (not_lt_of_ge hb) hu
        · have hb : (2 : ℚ) ^ (-i) ≤ 2 ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          norm_num only [zpow_one, zpow_neg_one] at hb
          exact (not_lt_of_ge hb) hl
      simp [hzero]

private def half : Dyadic := Dyadic.ofIntWithPrec 1 1

private theorem half_rat : half.toRat = (1/2 : ℚ) := by norm_num [half, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]

/-- Dyadic inputs can differ by a signed quaternion quarter turn at a
common squared-radius bound exactly when that bound is at least one. -/
theorem dyadic_chart_quarter_turn_iff (R : ℚ) :
    (∃ a b c x y z : Dyadic,
      a.toRat^2+b.toRat^2+c.toRat^2 ≤ R ∧
      x.toRat^2+y.toRat^2+z.toRat^2 ≤ R ∧
      chart a.toRat b.toRat c.toRat =
        chart x.toRat y.toRat z.toRat * (⟨0,0,0,-1⟩ : ℍ[ℚ])) ↔ 1 ≤ R := by
  constructor
  · rintro ⟨a,b,c,x,y,z,hu,hv,h⟩
    by_contra! hr
    let U : Dyadic := a^2+b^2+c^2
    let V : Dyadic := x^2+y^2+z^2
    have hU : U.toRat = a.toRat^2+b.toRat^2+c.toRat^2 := by
      simp [U, Dyadic.toRat_add, Dyadic.toRat_pow]
    have hV : V.toRat = x.toRat^2+y.toRat^2+z.toRat^2 := by
      simp [V, Dyadic.toRat_add, Dyadic.toRat_pow]
    rw [← hU] at hu
    rw [← hV] at hv
    have hU0 : 0 ≤ U.toRat := by rw [hU]; positivity
    have hV0 : 0 ≤ V.toRat := by rw [hV]; positivity
    have hDu : 0 < 1 + U.toRat := by linarith
    have hDv : 0 < 1 + V.toRat := by linarith
    have hre := congrArg (fun q : ℍ[ℚ] => q.re) h
    have him := congrArg (fun q : ℍ[ℚ] => q.imK) h
    simp only [chart, Quaternion.re_mul, Quaternion.imK_mul,
      mul_zero, mul_neg, mul_one, sub_zero, add_zero, zero_add, sub_neg_eq_add] at hre him
    change (1 - _)/_ = _ at hre
    change (2*c.toRat)/_ = _ at him
    rw [← hU, ← hV] at hre him
    have hratio : (1 + V.toRat) / (1 + U.toRat) =
        ((1 + V) * half + z).toRat := by
      simp only [Dyadic.toRat_add, Dyadic.toRat_mul, half_rat]
      change _ = (1 + V.toRat) * (1/2) + z.toRat
      field_simp at hre ⊢
      linear_combination hre
    have hinv : (1 + U.toRat) / (1 + V.toRat) =
        ((1 + U) * half - c).toRat := by
      simp only [Dyadic.toRat_sub, Dyadic.toRat_add, Dyadic.toRat_mul, half_rat]
      change _ = (1 + U.toRat) * (1/2) - c.toRat
      field_simp at him ⊢
      linear_combination him
    have hrone : (1 + V.toRat) / (1 + U.toRat) = 1 := by
      rw [hratio]
      apply eq_one_of_mul_eq_one_of_rat_bounds _ ((1 + U) * half - c)
      · rw [← hratio, ← hinv]
        field_simp
      · rw [← hratio, lt_div_iff₀ hDu]
        linarith
      · rw [← hratio, div_lt_iff₀ hDu]
        linarith
    have hz' : 2 * z.toRat = 1 - V.toRat := by
      rw [hratio] at hrone
      simp only [Dyadic.toRat_add, Dyadic.toRat_mul, half_rat] at hrone
      change (1 + V.toRat) * (1/2) + z.toRat = 1 at hrone
      linarith
    have hsphere : x.toRat ^ 2 + y.toRat ^ 2 + (1 + z : Dyadic).toRat ^ 2 = (2 : ℤ) := by
      rw [Dyadic.toRat_add]
      change _ + _ + (1 + z.toRat) ^ 2 = 2
      linear_combination -hV + hz'
    obtain ⟨A,B,C,hA,hB,hC⟩ := integral_of_sum_three_sq_eq_int x y (1+z) 2 hsphere
    have hCq : (1 : ℚ) < (C : ℚ) := by
      rw [Dyadic.toRat_add] at hC
      change 1 + z.toRat = _ at hC
      linarith
    have hCi : (1 : ℤ) < C := by exact_mod_cast hCq
    have hC2 : (2 : ℚ) ≤ (C : ℚ) := by exact_mod_cast (show (2 : ℤ) ≤ C by omega)
    rw [hA,hB,hC] at hsphere
    norm_num at hsphere
    nlinarith [sq_nonneg (A : ℚ), sq_nonneg (B : ℚ),
      mul_nonneg (by linarith : 0 ≤ (C : ℚ) - 2) (by linarith : 0 ≤ (C : ℚ) + 2)]
  · intro h
    refine ⟨0,0,-1,0,0,0,?_,?_,?_⟩
    · change (0 : ℚ)^2+0^2+(-1)^2 ≤ R
      norm_num
      exact h
    · change (0 : ℚ)^2+0^2+0^2 ≤ R
      norm_num
      linarith
    · apply Quaternion.ext <;> norm_num [chart, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Dyadic.toRat_neg, show (1 : Dyadic).toRat = 1 by rfl]

end D5.S3.Geometry.UnitQuaternions.Cayley
