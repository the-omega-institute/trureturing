/- GID: D5/S3/Quantum/Semigroups/WuUniformGibbsWeightedCubic
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuUniformGibbsWeightedCubic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A temperature-uniform weighted bound for the cubic part of the cold CAR deficit. -/

import D5.S3.Quantum.Semigroups.WuTwoTemperatureCubicDeficit
import D5.S3.Quantum.Semigroups.WuWeightedCubicForms
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted cubic variation for a cold CAR mode and a tracial spectator

For the exponent-three specialization of Wu's (3.54), the relative Gibbs
sandwich yields a cubic polynomial and two logarithmic terms. The directed
CAR overlaps give the block weights used to bound the variation of the cubic.
Matrices use the physical occupation basis with cold-first block access.
Directional coefficients are real, with complex matrix arguments.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic

open WuCubicOperatorBridge (Mat Occupation)
open WuCubicThermalBasis (a b)
open WuTwoModeCliffordPluecker (jump)
open D5.S3.Quantum.FiniteDimensional (qubitZ)
open private gamma from D5.S3.Quantum.Semigroups.WuRepeatedMiddleCubic
open WuRepeatedMiddleCubic (alpha)
open WuTwoTemperatureCubicPhysicalBridge (D G GInv generator modeGenerator modeRatio
  G_mul_GInv GInv_mul_G jump_mul_G G_mul_jump_adjoint)
open WuTwoTemperatureCubicDeficit (operatorDeficit operatorEntropy)
open private modularTerm sandwich_modeGenerator from
  D5.S3.Quantum.Semigroups.WuTwoTemperatureCubicPhysicalBridge

private theorem cold_jump_projection : jump 0 * (jump 0)ᴴ = coldProjection := by
  apply blocks.injective
  rw [show jump 0 * (jump 0)ᴴ = jump 0 * (1 : Mat) * (jump 0)ᴴ by rw [Matrix.mul_one],
    cold_gain, blocks_coldProjection]
  simp only [block, blocks_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_apply, projWeight] <;>
    ext p q <;> fin_cases p <;> fin_cases q <;>
    norm_num [qubitZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem cold_jump_adj_projection : (jump 0)ᴴ * jump 0 = 1 - coldProjection := by
  apply blocks.injective
  rw [show (jump 0)ᴴ * jump 0 = (jump 0)ᴴ * (1 : Mat) * jump 0 by rw [Matrix.mul_one],
    cold_gain_adj, map_sub, blocks_coldProjection]
  simp only [block, blocks_one]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, Matrix.diagonal_apply, projWeight] <;>
    ext p q <;> fin_cases p <;> fin_cases q <;>
    norm_num [qubitZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

open private jump_car from D5.S3.Quantum.Semigroups.WuTwoModeCliffordPluecker

private theorem anticommutator_trace (N K : Mat) :
    (N ^ 2 * (K * N + N * K)).trace.re = 2 * (K * N ^ 3).trace.re := by
  have h₁ : (N ^ 2 * (K * N)).trace = (K * N ^ 3).trace := by
    calc
      _ = (N ^ 3 * K).trace := by
        rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc N (N ^ 2) K, ← pow_succ' N 2]
      _ = _ := Matrix.trace_mul_comm _ _
  have h₂ : (N ^ 2 * (N * K)).trace = (K * N ^ 3).trace := by
    rw [← Matrix.mul_assoc, ← pow_succ, Matrix.trace_mul_comm]
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, h₁, h₂, two_mul]

private theorem tr_modularTerm (R : ℝ) (J N : Mat) :
    (9 / 8 : ℝ) * (N ^ 2 * modularTerm R J N).trace.re =
      (9 / 4 : ℝ) * (a R * (Jᴴ * J * N ^ 3).trace.re + b R * (J * Jᴴ * N ^ 3).trace.re) -
        (9 / 4 : ℝ) * (a R * R * (N ^ 2 * Jᴴ * N * J).trace.re +
          b R * R⁻¹ * (N ^ 2 * J * N * Jᴴ).trace.re) := by
  have h₁ : 2 * (a R : ℂ) * (R : ℂ) = ((2 * a R * R : ℝ) : ℂ) := by push_cast; rfl
  have h₂ : 2 * (b R : ℂ) * (R : ℂ)⁻¹ = ((2 * b R * R⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  unfold modularTerm
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h₁, h₂,
    Complex.re_ofReal_mul, anticommutator_trace]
  simp only [Matrix.mul_assoc]
  ring

private theorem sandwich_transported (R : ℝ) (hR : 0 < R) (N : Mat) :
    G R 1 * generator R 1 (GInv R 1 * N * GInv R 1) * G R 1 =
      modularTerm R (jump 0) N + modularTerm 1 (jump 1) N := by
  let X := GInv R 1 * N * GInv R 1
  have hN : G R 1 * X * G R 1 = N := by
    calc
      _ = (G R 1 * GInv R 1) * N * (GInv R 1 * G R 1) := by dsimp only [X]; noncomm_ring
      _ = _ := by rw [G_mul_GInv hR zero_lt_one, GInv_mul_G hR zero_lt_one,
        Matrix.one_mul, Matrix.mul_one]
  have hm (j : Q) (r : ℝ) (hr : 0 < r) (hj : modeRatio R 1 j = r) :
      G R 1 * modeGenerator r (jump j) X * G R 1 = modularTerm r (jump j) N := by
    have hs : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr).ne'
    have hs₂ : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
    have h₁ := jump_mul_G R 1 j
    have h₂ := G_mul_jump_adjoint R 1 j
    rw [hj] at h₁ h₂
    rw [sandwich_modeGenerator (G R 1) (jump j) X r _ hs hs₂ h₁ h₂, hN]
  change G R 1 * generator R 1 X * G R 1 = _
  rw [generator, Matrix.mul_add, Matrix.add_mul, hm 0 R hR rfl, hm 1 1 zero_lt_one rfl]

private theorem cold_energy_expansion {t : ℝ} (ht : 0 < t) (X : Mat) :
    let N := M t X
    let R := 1 / t
    (9 / 8 : ℝ) * (N ^ 2 * modularTerm R (jump 0) N).trace.re =
      gamma R * massForm t X X X + (gamma R * (R ^ 3 - 1)) * coldMassForm t X X X -
        g₀ t * coldForward t X X X - g₀ t * coldBackward t X X X := by
  dsimp only
  let R : ℝ := 1 / t
  let N := M t X
  change (9 / 8 : ℝ) * (N ^ 2 * modularTerm R (jump 0) N).trace.re = _
  have hmass : (N ^ 3).trace.re = massForm t X X X := by
    rw [massForm_eq, pow_succ, pow_two]
  have hp : (coldProjection * N ^ 3).trace.re = coldMassForm t X X X := by
    rw [coldMassForm_eq]
    simp only [pow_succ N 2, pow_two N, Matrix.mul_assoc]
    rfl
  have hγ : (9 / 4 : ℝ) * a R = gamma R := by
    unfold a gamma
    rw [mul_one_div, div_div]
  have hR : 0 < R := one_div_pos.mpr ht
  have hInv : b R * R⁻¹ = a R * R ^ 2 := by unfold b; field_simp [hR.ne'] <;> ring
  have hov := directed_overlaps ht X
  change gamma R * R ^ 2 * (N ^ 2 * jump 0 * N * (jump 0)ᴴ).trace.re = _ ∧
    gamma R * R * (N ^ 2 * (jump 0)ᴴ * N * jump 0).trace.re = _ at hov
  rw [tr_modularTerm, cold_jump_projection, cold_jump_adj_projection, hInv]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hmass, hp]
  unfold b
  rw [← hov.1, ← hov.2, ← hγ]
  ring

private theorem spectator_energy_expansion (t : ℝ) (X : Mat) :
    let N := M t X
    (9 / 8 : ℝ) * (N ^ 2 * modularTerm 1 (jump 1) N).trace.re =
      (9 / 8 : ℝ) * (massForm t X X X - spectatorForm t X X X - spectatorAdjForm t X X X) := by
  dsimp only
  let N := M t X
  change (9 / 8 : ℝ) * (N ^ 2 * modularTerm 1 (jump 1) N).trace.re = _
  rw [tr_modularTerm, massForm_eq, spectatorForm_eq, spectatorAdjForm_eq]
  change _ = (9 / 8 : ℝ) * ((N * N * N).trace.re -
    (N * N * jump 1 * N * (jump 1)ᴴ).trace.re - (N * N * (jump 1)ᴴ * N * jump 1).trace.re)
  have hp : ((jump 1 * (jump 1)ᴴ * N ^ 3).trace.re +
      ((jump 1)ᴴ * jump 1 * N ^ 3).trace.re) = (N ^ 3).trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, jump_car, Matrix.one_mul]
  norm_num [a, b]
  simp only [pow_succ N 2, pow_two N] at hp ⊢
  linarith only [hp]

/-- The two physical mass coefficients, expressed using Wu's cubic constant. -/
def c₀At (t : ℝ) : ℝ := gamma (1 / t) - alpha (1 / t) * Real.log (1 + t ^ 3)
def qAt (t : ℝ) : ℝ := gamma (1 / t) * ((1 / t) ^ 3 - 1) + 3 * alpha (1 / t) * Real.log t

def highDensity (t : ℝ) : ℝ := 1 / (2 * (1 + t ^ 3))

private theorem gibbsEntries {t : ℝ} (ht : 0 < t) (o : Occupation) :
    WuTwoTemperatureCubicPhysicalBridge.gibbsEntry (1 / t) 1 o =
      if o.2 = 0 then highDensity t * t ^ 3 else highDensity t := by
  rw [WuTwoTemperatureCubicPhysicalBridge.gibbsEntry_tracial]
  have h : 1 + t ^ 3 ≠ 0 := ne_of_gt (by positivity)
  have hR : 1 + (1 / t) ^ 3 ≠ 0 := ne_of_gt (by positivity)
  by_cases ho : o.2 = 0 <;>
    simp only [ho, if_true, if_false, a, b, highDensity] <;>
    field_simp [ht.ne', h, hR] <;> ring

open private rootEntry localRoot rootEntry_pos rootEntry_pow_six from
  D5.S3.Quantum.Semigroups.WuTwoTemperatureCubicPhysicalBridge

/-- The scalar in the bridge's positive sixth root at either high occupation. -/
def highSixthRoot (t : ℝ) : ℝ := rootEntry (1 / t) 1 (0, 1)

theorem highSixthRoot_pos {t : ℝ} (ht : 0 < t) : 0 < highSixthRoot t :=
  rootEntry_pos (one_div_pos.mpr ht) zero_lt_one (0, 1)

theorem highSixthRoot_pow_six {t : ℝ} (ht : 0 < t) :
    highSixthRoot t ^ 6 = highDensity t := by
  unfold highSixthRoot
  rw [rootEntry_pow_six (one_div_pos.mpr ht) zero_lt_one, gibbsEntries ht]
  norm_num

private theorem G_eq_scaled_relativeRoot {t : ℝ} (ht : 0 < t) :
    G (1 / t) 1 = (highSixthRoot t : ℂ) • relativeRoot t := by
  let R : ℝ := 1 / t
  have hs : Real.sqrt R * Real.sqrt t = 1 := by
    dsimp [R]
    rw [one_div, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.2 ht).ne']
  change G R 1 = (rootEntry R 1 (0, 1) : ℂ) • relativeRoot t
  rw [G, relativeRoot, ← Matrix.diagonal_smul]
  congr 1
  funext o
  obtain ⟨p,i⟩ := o
  simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  fin_cases p <;> fin_cases i <;> norm_num [rootEntry, localRoot, scaleEntry] <;>
    simp only [mul_assoc, hs, mul_one]

/-- The actual Gibbs sandwich is a positive scalar multiple of the relative
sandwich, and the cube of the scalar is the high Gibbs density. -/
theorem physical_gibbs_sandwich {t : ℝ} (ht : 0 < t) (X : Mat) :
    G (1 / t) 1 * X * G (1 / t) 1 =
      ((highSixthRoot t ^ 2 : ℝ) : ℂ) • M t X ∧
    (highSixthRoot t ^ 2) ^ 3 = highDensity t := by
  constructor
  · rw [G_eq_scaled_relativeRoot ht]
    simp only [M, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, ← Complex.ofReal_mul]
  · rw [← pow_mul]
    exact highSixthRoot_pow_six ht

/-- Exact Gibbs field for the bridge's CFC entropy in the physical occupations. -/
theorem cfc_log_gibbs {t : ℝ} (ht : 0 < t) :
    cfc Real.log (D (1 / t) 1) =
      (Real.log (highDensity t) : ℂ) • (1 : Mat) +
        ((3 * Real.log t : ℝ) : ℂ) • coldProjection := by
  let d := WuTwoTemperatureCubicPhysicalBridge.gibbsEntry (1 / t) 1
  have hDiag : cfc Real.log (D (1 / t) 1) = diagonal (fun o => (Real.log (d o) : ℂ)) := by
    simpa only [D, d, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      Matrix.cfc_diagonal_real (𝕜 := ℂ) d Real.log
  have hd : 0 < highDensity t := by unfold highDensity; positivity
  rw [hDiag]
  ext o o'
  by_cases h : o = o'
  · subst o'
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, coldProjection, d, gibbsEntries ht]
    by_cases ho : o.2 = 0
    · simp only [ho, if_true, Matrix.diagonal_apply_eq, mul_one,
        Real.log_mul hd.ne' (pow_ne_zero _ ht.ne'), Real.log_pow, Nat.cast_ofNat, Complex.ofReal_add]
    · simp [ho]
  · simp [Matrix.diagonal_apply, Matrix.one_apply, coldProjection, h]

/-- The cubic is the polynomial part of the actual operator deficit evaluated
on the relative root. The two surviving terms are the CFC self-logarithm
and the scalar mass logarithm. -/
theorem operatorDeficit_relativeRoot {t : ℝ} (ht : 0 < t) (X : Mat) :
    let N := M t X
    let T := (N ^ 3).trace.re
    operatorDeficit (1 / t) 1 N =
      cubic t (c₀At t) (qAt t) X -
        alpha (1 / t) * (N ^ 3 * cfc Real.log (N ^ 3)).trace.re +
        alpha (1 / t) * (T * Real.log (T / 2)) := by
  dsimp only
  let N := M t X
  let T := (N ^ 3).trace.re
  let R : ℝ := 1 / t
  have hmass : T = massForm t X X X := by
    change (N ^ 3).trace.re = massForm t X X X
    rw [massForm_eq, pow_succ N 2, pow_two N]
  have hp : (N ^ 3 * coldProjection).trace.re = coldMassForm t X X X := by
    rw [Matrix.trace_mul_comm, coldMassForm_eq]
    simp only [pow_succ N 2, pow_two N, Matrix.mul_assoc]
    rfl
  have hlog : Real.log (highDensity t) =
      - Real.log (1 + t ^ 3) - Real.log 2 := by
    unfold highDensity
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)]
    ring
  have hTlog : T * Real.log (T / 2) = T * Real.log T - T * Real.log 2 := by
    by_cases h : T = 0
    · simp [h]
    · rw [Real.log_div h (by norm_num), mul_sub]
  change operatorDeficit R 1 N = _
  rw [operatorDeficit, sandwich_transported R (one_div_pos.mpr ht), Matrix.mul_add,
    Matrix.trace_add, Complex.add_re, mul_add, cold_energy_expansion ht X,
    spectator_energy_expansion t X, operatorEntropy, cfc_log_gibbs ht]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul, hp, ← hmass]
  change _ = cubic t (c₀At t) (qAt t) X -
    alpha R * (N ^ 3 * cfc Real.log (N ^ 3)).trace.re + alpha R * (T * Real.log (T / 2))
  rw [hlog, hTlog]
  unfold cubic cubicForm c₀At qAt
  rw [← hmass]
  ring

/-- Bounds on the coefficients at every allowed temperature. The logarithmic
contribution to `qAt` lies in `[-9/4,0]` even as `t` tends to zero. -/
theorem physical_coefficient_bounds {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32) :
    |c₀At t| ≤ 3 ∧ |qAt t| ≤ 3 := by
  let R : ℝ := 1 / t
  have hR32 : 32 ≤ R := (le_div_iff₀ ht).2 (by linarith)
  have hR1 : 1 < R := by linarith
  have hR : 0 < R := by linarith
  have hlog3 : 3 < Real.log R := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 32) hR32
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow] at h
    have h₂ := Real.log_two_gt_d9
    norm_num at h
    linarith
  let eta : ℝ := 9 * (R ^ 2 - 1) / (4 * (R ^ 2 + R + 1))
  have hbase : 0 < R ^ 2 + R + 1 := by positivity
  have hden : 0 < 4 * (R ^ 2 + R + 1) := by positivity
  have heta₀ : 0 ≤ eta := by
    unfold eta
    exact div_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.2 (one_le_pow₀ hR1.le))) hden.le
  have heta₁ : eta ≤ 9 / 4 := by
    unfold eta
    rw [div_le_iff₀ hden]
    linarith only [hR]
  have hα : alpha R = eta / (3 * Real.log R) := by
    rw [alpha, if_neg hR1.ne.symm]
    unfold eta
    have hlog : 0 < Real.log R := by linarith
    field_simp [hbase.ne', hlog.ne'] <;> ring
  have hα₀ : 0 ≤ alpha R := by rw [hα]; exact div_nonneg heta₀ (by linarith)
  have hα₁ : alpha R ≤ 1 / 4 := by
    rw [hα, div_le_iff₀ (by linarith : 0 < 3 * Real.log R)]
    linarith
  have hγ₀ : 0 ≤ gamma R := by unfold gamma; positivity
  have hγ₁ : gamma R ≤ 9 / 4 := by
    unfold gamma
    rw [div_le_iff₀ (by positivity : 0 < 4 * (1 + R ^ 3))]
    linarith only [pow_nonneg hR.le 3]
  have hlog_t : Real.log t = -Real.log R := by simp [R, one_div, Real.log_inv]
  have hcancel : 3 * alpha R * Real.log t = -eta := by
    rw [hlog_t, hα]
    have hh : Real.log R ≠ 0 := by linarith
    field_simp [hh] <;> ring
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1.le
  have hγq₀ : 0 ≤ gamma R * (R ^ 3 - 1) := mul_nonneg hγ₀ (sub_nonneg.2 hR3)
  have hγq₁ : gamma R * (R ^ 3 - 1) ≤ 9 / 4 := by
    unfold gamma
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * (1 + R ^ 3))]
    linarith
  have ht3 : t ^ 3 ≤ 1 := by
    have hh : t ≤ 1 := by linarith
    simpa using (pow_le_pow_left₀ ht.le hh 3)
  have hlog₀ : 0 ≤ Real.log (1 + t ^ 3) := Real.log_nonneg (le_add_of_nonneg_right (pow_nonneg ht.le 3))
  have hlog₁ : Real.log (1 + t ^ 3) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + t ^ 3 by positivity), ht3]
  have hfield₀ := mul_nonneg hα₀ hlog₀
  have hfield₁ := mul_le_mul hα₁ hlog₁ hlog₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  constructor
  · change |gamma R - alpha R * Real.log (1 + t ^ 3)| ≤ 3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · change |gamma R * (R ^ 3 - 1) + 3 * alpha R * Real.log t| ≤ 3
    rw [hcancel]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Uniform cubic variation at the Gibbs center for cold ratios at least 32.
The center shift and direction range over all complex matrices. -/
theorem physical_cubic_variation {t : ℝ} (ht : 0 < t) (ht32 : t ≤ 1 / 32)
    (H Y : Mat) :
    |2 * cubicQuadratic t (c₀At t) (qAt t) (1 + H) Y -
      2 * cubicQuadratic t (c₀At t) (qAt t) 1 Y| ≤ 2000 * ‖H‖ * weightedSq t Y := by
  have h := physical_coefficient_bounds ht ht32
  exact cubic_directional_quadratic_variation ht.le (by linarith) h.1 h.2 1 H Y

end D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic
