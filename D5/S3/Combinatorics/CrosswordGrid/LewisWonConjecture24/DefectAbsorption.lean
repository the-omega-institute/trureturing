/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/DefectAbsorption
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Absorb exceptional-line factors using the word and line deficits. -/

import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.ExceptionalLoss

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

/-- For positive k and n at least 4096 k, the two defect losses pay for the
exceptional factors and the replacement of both good-line counts by k. -/
private theorem absorb_line_defects {n k a b J δ P : ℕ} (hk : 0 < k)
    (hs : 4096 * k ≤ n) (ha : a ≤ k) (hb : b ≤ k)
    (hdef : 2 * k - a - b ≤ 2 * J + 4 * δ) (hP : P ≤ 3 * J + 4 * δ) :
    (16 / (n : ℝ)) ^ δ * (2 / 3 : ℝ) ^ J *
        Real.exp (-2 * ((a : ℝ)^2 + (b : ℝ)^2) / n +
          452 * ((a : ℝ) + b) * ((k : ℝ) / n)^2 + 256 * (P : ℝ) * k / n) ≤
      Real.exp (-4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h32 : (32 : ℝ) ≤ n := by exact_mod_cast (show 32 ≤ n by omega)
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have har : (a : ℝ) ≤ k := by exact_mod_cast ha
  have hbr : (b : ℝ) ≤ k := by exact_mod_cast hb
  have hdr : 2 * (k : ℝ) - a - b ≤ 2 * (J : ℝ) + 4 * (δ : ℝ) := by
    have h : 2 * k ≤ (2 * J + 4 * δ) + a + b := by omega
    have h' : 2 * (k : ℝ) ≤ 2 * (J : ℝ) + 4 * (δ : ℝ) + a + b := by exact_mod_cast h
    linarith
  have hPr : (P : ℝ) ≤ 3 * (J : ℝ) + 4 * (δ : ℝ) := by exact_mod_cast hP
  have hsqr : 2 * ((k : ℝ)^2 - (a : ℝ)^2 + ((k : ℝ)^2 - (b : ℝ)^2)) ≤
      4 * (k : ℝ) * (2 * (J : ℝ) + 4 * (δ : ℝ)) := by
    nlinarith only [mul_nonneg hkr (sub_nonneg.mpr hdr), sq_nonneg ((k : ℝ) - a),
      sq_nonneg ((k : ℝ) - b)]
  have hcu : 452 * ((a : ℝ) + b) * ((k : ℝ) / n)^2 ≤
      904 * (k : ℝ)^3 / (n : ℝ)^2 := by
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg (sq_nonneg (k : ℝ)) (sub_nonneg.mpr har),
      mul_nonneg (sq_nonneg (k : ℝ)) (sub_nonneg.mpr hbr)]
  let x := -4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2
  let u := 1040 * (k : ℝ) / n
  let v := 776 * (k : ℝ) / n
  have hexp : -2 * ((a : ℝ)^2 + (b : ℝ)^2) / n +
      452 * ((a : ℝ) + b) * ((k : ℝ) / n)^2 + 256 * (P : ℝ) * k / n ≤
      (δ : ℝ) * u + (J : ℝ) * v + x := by
    have hcharge := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPr (show 0 ≤ 256 * (k : ℝ) by positivity)) hnr.le
    have hsq := div_le_div_of_nonneg_right hsqr hnr.le
    dsimp [x, u, v]
    linear_combination hcu + hcharge + hsq
  have hrate : 4096 * (k : ℝ) ≤ n := by exact_mod_cast hs
  have hu : (16 / (n : ℝ)) * Real.exp u ≤ 1 := by
    have hx : u ≤ 1/3 := (div_le_iff₀ hnr).2 (by linarith)
    have he := (Real.exp_le_exp.mpr hx).trans
      (Real.exp_bound_div_one_sub_of_interval (x := 1/3) (by norm_num) (by norm_num))
    have h16 : 16 / (n : ℝ) ≤ 1/2 := (div_le_iff₀ hnr).2 (by linarith)
    have h := mul_le_mul h16 he (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1/2)
    linarith
  have hv : (2 / 3 : ℝ) * Real.exp v ≤ 1 := by
    have hx : v ≤ 1/3 := (div_le_iff₀ hnr).2 (by linarith)
    have he := (Real.exp_le_exp.mpr hx).trans
      (Real.exp_bound_div_one_sub_of_interval (x := 1/3) (by norm_num) (by norm_num))
    linarith
  calc
    _ ≤ (16 / (n : ℝ)) ^ δ * (2 / 3 : ℝ) ^ J *
        Real.exp ((δ : ℝ) * u + (J : ℝ) * v + x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = ((16 / (n : ℝ)) * Real.exp u) ^ δ *
        ((2 / 3 : ℝ) * Real.exp v) ^ J * Real.exp x := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, mul_pow, mul_pow]
      ring
    _ ≤ Real.exp x := by
      have hδ := pow_le_one₀ (show 0 ≤ (16 / (n : ℝ)) * Real.exp u by positivity) hu
        (n := δ)
      have hJ := pow_le_one₀ (show 0 ≤ (2 / 3 : ℝ) * Real.exp v by positivity) hv (n := J)
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul hδ hJ (by positivity) (by norm_num)) (Real.exp_pos x).le

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
