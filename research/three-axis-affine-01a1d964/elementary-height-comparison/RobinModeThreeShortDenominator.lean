-- Append this fragment to ExactRationalCutoffSeparation.compiled.lean.
-- It uses the imports of that module and its cutoff_resonance_separation theorem.

namespace D5.S3.Arith.Robin.ExactRationalCutoffSeparation

/-- The literal mode-three residual bound excludes short denominators at the
clock `L` under the stated numerical hypotheses. -/
public theorem mode_three_short_denominator_exclusion {m h p : ℕ} {L C : ℝ}
    (hh : 0 < h) (hhm : h < m) (hhp : h < p) (hp85 : 5 * p ≤ 8 * h)
    (hmClock : (m : ℝ) ≤ 2 * (h : ℝ) * L) (hL : Real.exp 50 ≤ L)
    (hshort : (h : ℝ) ≤ L / (50 * Real.log L)) (hC : 1 ≤ C)
    (hLC : 1500 * Real.log (2 * C) < L) :
    ¬ |(p : ℝ) * Real.log (2 * (m : ℝ) / ((m : ℝ) + h)) -
        (h : ℝ) * Real.log (3 * (m : ℝ) / ((m : ℝ) + p))| ≤
      C * ((L ^ 2)⁻¹ * Real.exp (-(L / 15)) + (h : ℝ) * Real.exp (-(L / 3))) := by
  let R : ℝ := (p : ℝ) * Real.log (2 * (m : ℝ) / ((m : ℝ) + h)) -
    (h : ℝ) * Real.log (3 * (m : ℝ) / ((m : ℝ) + p))
  change ¬ |R| ≤ _
  have hm : 0 < m := hh.trans hhm
  have hp3 : p < 3 * h := by omega
  have hL2 : 2 ≤ L := by
    linarith only [Real.add_one_le_exp 50, hL]
  have hLpos : 0 < L := by linarith only [hL2]
  have hlogL50 : 50 ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).2 hL
  have hlogL0 : 0 ≤ Real.log L := by linarith only [hlogL50]
  have hhR : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hshortMul : (h : ℝ) * (50 * Real.log L) ≤ L :=
    (le_div_iff₀ (by linarith only [hlogL50])).1 hshort
  have hh3 : 3 * (h : ℝ) ≤ L := calc
    _ = (h : ℝ) * 3 := mul_comm _ _
    _ ≤ (h : ℝ) * (50 * Real.log L) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogL50]) hhR
    _ ≤ L := hshortMul
  have hhL : (h : ℝ) ≤ L := by linarith only [hh3, hhR]
  have hp85R : 5 * (p : ℝ) ≤ 8 * (h : ℝ) := by exact_mod_cast hp85
  have hpRatio : (p : ℝ) ≤ (8 / 5 : ℝ) * (h : ℝ) := by linarith only [hp85R]
  have hpClock : (p : ℝ) ≤ (h : ℝ) * L := calc
    _ ≤ (8 / 5 : ℝ) * (h : ℝ) := hpRatio
    _ ≤ L * (h : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hL2]) hhR
    _ = _ := mul_comm _ _
  -- The shortness hypothesis supplies the stronger bound m + p ≤ L².
  have hmpSq : (m : ℝ) + (p : ℝ) ≤ L ^ 2 := calc
    _ ≤ 2 * (h : ℝ) * L + (h : ℝ) * L := add_le_add hmClock hpClock
    _ = (3 * (h : ℝ)) * L := by ring
    _ ≤ L * L := mul_le_mul_of_nonneg_right hh3 hLpos.le
    _ = _ := (pow_two L).symm

  let U : ℕ := 2 ^ p * m ^ (p - h) * (m + p) ^ h
  let W : ℕ := 3 ^ h * (m + h) ^ p
  let D : ℝ := ((max U W : ℕ) : ℝ)
  let Q : ℝ := 3 * L ^ 2
  have hWpos : 0 < W := by dsimp [W]; positivity
  have hDpos : 0 < D := by
    have hmax : 0 < max U W := hWpos.trans_le (le_max_right U W)
    dsimp [D]
    exact_mod_cast hmax
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hU : U ≤ (2 : ℕ) ^ p * (m + p) ^ p := calc
    _ ≤ 2 ^ p * (m + p) ^ (p - h) * (m + p) ^ h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega : m ≤ m + p) _))
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hhp.le]
  have hW : W ≤ (3 : ℕ) ^ h * (m + p) ^ p :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : m + h ≤ m + p) _)
  have hUR : (U : ℝ) ≤ (2 : ℝ) ^ p * ((m : ℝ) + p) ^ p := by exact_mod_cast hU
  have hWR : (W : ℝ) ≤ (3 : ℝ) ^ h * ((m : ℝ) + p) ^ p := by exact_mod_cast hW
  have hmpQ : (m : ℝ) + (p : ℝ) ≤ Q := by
    dsimp [Q]
    nlinarith only [hmpSq, sq_nonneg L]
  have h2mpQ : 2 * ((m : ℝ) + p) ≤ Q := by
    dsimp [Q]
    nlinarith only [hmpSq, sq_nonneg L]
  have hthreePow : (1 : ℝ) ≤ (3 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  have hUBound : (U : ℝ) ≤ (3 : ℝ) ^ h * Q ^ p := calc
    _ ≤ (2 : ℝ) ^ p * ((m : ℝ) + p) ^ p := hUR
    _ = (2 * ((m : ℝ) + p)) ^ p := (mul_pow _ _ _).symm
    _ ≤ Q ^ p := pow_le_pow_left₀ (by positivity) h2mpQ p
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hthreePow (pow_nonneg hQpos.le p)
  have hWBound : (W : ℝ) ≤ (3 : ℝ) ^ h * Q ^ p := hWR.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmpQ p) (by positivity))
  have hDBound : D ≤ (3 : ℝ) ^ h * Q ^ p := by
    change ((max U W : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le hUBound hWBound
  have hHeight : Real.log D ≤ (h : ℝ) * Real.log 3 + (p : ℝ) * Real.log Q := calc
    _ ≤ Real.log ((3 : ℝ) ^ h * Q ^ p) := Real.log_le_log hDpos hDBound
    _ = _ := by
      rw [Real.log_mul (pow_ne_zero h (by norm_num : (3 : ℝ) ≠ 0))
        (pow_ne_zero p hQpos.ne'), Real.log_pow, Real.log_pow]
  have hlogQ : Real.log Q = Real.log 3 + 2 * Real.log L := by
    dsimp [Q]
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hLpos.ne'),
      Real.log_pow, Nat.cast_two]
  have hlogQ0 : 0 ≤ Real.log Q := by
    rw [hlogQ]
    exact add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg (by norm_num) hlogL0)
  have hlog3 : Real.log 3 ≤ (3 / 2 : ℝ) :=
    (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).2
      ((by norm_num : (3 : ℝ) ≤ 1 + 3 / 2 + (3 / 2) ^ 2 / 2).trans
        (Real.quadratic_le_exp_of_nonneg (by norm_num)))
  have hlogD : Real.log D ≤ (33 / 500 : ℝ) * L := calc
    _ ≤ (h : ℝ) * Real.log 3 + (p : ℝ) * Real.log Q := hHeight
    _ ≤ (h : ℝ) * Real.log 3 + ((8 / 5 : ℝ) * (h : ℝ)) * Real.log Q :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hpRatio hlogQ0)
    _ = (h : ℝ) * ((16 / 5 : ℝ) * Real.log L + (13 / 5 : ℝ) * Real.log 3) := by
      rw [hlogQ]
      ring
    _ ≤ (h : ℝ) * ((33 / 10 : ℝ) * Real.log L) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogL50, hlog3]) hhR
    _ = (33 / 500 : ℝ) * ((h : ℝ) * (50 * Real.log L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hshortMul (by norm_num)
  have hgap : 1 / D ≤ |R| := by
    simpa only [D, U, W, R, Nat.cast_ofNat] using
      (cutoff_resonance_separation (j := 3) hh hhm hhp hp3 (by decide)).2
  have hlower : Real.exp (-((33 / 500 : ℝ) * L)) ≤ |R| := calc
    _ = 1 / Real.exp ((33 / 500 : ℝ) * L) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / D := one_div_le_one_div_of_le hDpos ((Real.log_le_iff_le_exp hDpos).1 hlogD)
    _ ≤ _ := hgap

  have hlogLRate : Real.log L ≤ 4 * L / 15 := by
    have hquad := Real.quadratic_le_exp_of_nonneg hlogL0
    rw [Real.exp_log hLpos] at hquad
    have hprod := mul_nonneg hlogL0 (sub_nonneg.mpr hlogL50)
    nlinarith only [hquad, hprod, hlogL0]
  have hLsq1 : 1 ≤ L ^ 2 := by
    have hL1 : 1 ≤ L := by linarith only [hL2]
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL1 2)
  have hinv : (L ^ 2)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hLsq1)
  have hfast : (h : ℝ) * Real.exp (-(L / 3)) ≤ Real.exp (-(L / 15)) := calc
    _ ≤ L * Real.exp (-(L / 3)) := mul_le_mul_of_nonneg_right hhL (Real.exp_pos _).le
    _ = Real.exp (Real.log L + -(L / 3)) := by rw [Real.exp_add, Real.exp_log hLpos]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlogLRate])
  have hfirst : (L ^ 2)⁻¹ * Real.exp (-(L / 15)) ≤ Real.exp (-(L / 15)) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (Real.exp_pos (-(L / 15))).le
  have hupper : C * ((L ^ 2)⁻¹ * Real.exp (-(L / 15)) + (h : ℝ) * Real.exp (-(L / 3))) ≤
      2 * C * Real.exp (-(L / 15)) := calc
    _ ≤ C * (Real.exp (-(L / 15)) + Real.exp (-(L / 15))) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hfast) (by linarith only [hC])
    _ = _ := by ring
  have h2C : 0 < 2 * C := by linarith only [hC]
  have hstrict : 2 * C * Real.exp (-(L / 15)) < Real.exp (-((33 / 500 : ℝ) * L)) := calc
    _ = Real.exp (Real.log (2 * C) + -(L / 15)) := by rw [Real.exp_add, Real.exp_log h2C]
    _ < _ := Real.exp_lt_exp.mpr (by linarith only [hLC])
  intro hR
  exact (not_lt_of_ge hlower) ((hR.trans hupper).trans_lt hstrict)

end D5.S3.Arith.Robin.ExactRationalCutoffSeparation
