/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochNoncentral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalize an ordered quaternion filter at an arbitrary positive-trace Bloch input. -/

import D5.S3.Geometry.Lorentz.QuaternionBlochCenter
import Batteries.Tactic.OpenPrivate

open scoped Matrix Quaternion InnerProductSpace ComplexOrder
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix blochMatrix_trace bloch_blochMatrix)

open private spin_factor scale_blochMatrix from D5.S3.Geometry.Lorentz.QuaternionBlochCenter

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

private def pureInput (x : BlochVec) : ℍ[ℝ] := ⟨0, x 0, x 1, x 2⟩

def rotate (c : ℍ[ℝ]) (x : BlochVec) : BlochVec :=
  xyz (c * pureInput x * c⁻¹)

private theorem xyz_smul (a : ℝ) (q : ℍ[ℝ]) : xyz (a • q) = a • xyz q := by
  ext j
  fin_cases j <;> simp [xyz]

private theorem raw_rotation_star (c : ℍ[ℝ]) (x : BlochVec) :
    spinQ c * blochMatrix 1 x * (spinQ c)ᴴ =
      blochMatrix (Quaternion.normSq c) (xyz (c * pureInput x * star c)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinQ, pureInput, blochMatrix, xyz, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Quaternion.normSq_def', pow_two, Complex.div_re,
      Complex.div_im, Complex.normSq] <;> ring

private theorem raw_rotation (c : ℍ[ℝ]) (x : BlochVec) (hc : c ≠ 0) :
    spinQ c * blochMatrix 1 x * (spinQ c)ᴴ =
      ((Quaternion.normSq c : ℝ) : ℂ) • blochMatrix 1 (rotate c x) := by
  have hn := Quaternion.normSq_ne_zero.mpr hc
  rw [raw_rotation_star, scale_blochMatrix, mul_one, rotate, ← xyz_smul,
    Quaternion.inv_def, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hn, one_smul]

def denominator (w : ℍ[ℝ]) (x : BlochVec) : ℝ :=
  1 + ‖xyz w‖ ^ 2 + 2 * inner ℝ (xyz w) x

def numerator (w : ℍ[ℝ]) (x : BlochVec) : BlochVec :=
  (1 - ‖xyz w‖ ^ 2) • x + (2 * (1 + inner ℝ (xyz w) x)) • xyz w

private theorem raw_filter (w : ℍ[ℝ]) (x : BlochVec) :
    spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ =
      blochMatrix (denominator w x) (numerator w x) := by
  unfold denominator numerator
  rw [EuclideanSpace.real_norm_sq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinFilter, blochMatrix, xyz, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, pow_two, Complex.div_re, Complex.div_im, Complex.normSq,
      PiLp.inner_apply,
      Fin.sum_univ_three] <;> ring

private theorem raw_product (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let g := spinFilter w₁ * spinFilter w₂
    g * blochMatrix 1 x * gᴴ =
      ((Quaternion.normSq c : ℝ) : ℂ) • blochMatrix (denominator m (rotate c x))
        (numerator m (rotate c x)) := by
  dsimp only
  let c : ℍ[ℝ] := 1 - w₁ * w₂
  let m := (w₁ + w₂) * c⁻¹
  let f := spinFilter m
  let q := spinQ c
  rw [spin_factor w₁ w₂ h₁ h₂ hc, Matrix.conjTranspose_mul]
  calc
    _ = f * (q * blochMatrix 1 x * qᴴ) * fᴴ := by simp [f, q, m, c, Matrix.mul_assoc]
    _ = _ := by
      rw [show q * blochMatrix 1 x * qᴴ =
        ((Quaternion.normSq c : ℝ) : ℂ) • blochMatrix 1 (rotate c x) from raw_rotation c x hc]
      rw [Matrix.mul_smul, Matrix.smul_mul]
      change ((Quaternion.normSq c : ℝ) : ℂ) •
        (spinFilter m * blochMatrix 1 (rotate c x) * (spinFilter m)ᴴ) = _
      rw [raw_filter]

private theorem outgoing_trace (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let g := spinFilter w₁ * spinFilter w₂
    (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re = Quaternion.normSq c * denominator m (rotate c x) := by
  dsimp only
  rw [raw_product w₁ w₂ x h₁ h₂ hc, scale_blochMatrix, blochMatrix_trace, Complex.ofReal_re]

open D5.S3.Geometry.Lorentz.QuaternionBoostFactor (ordered_norm_balance)

private theorem qnorm_sq (q : ℍ[ℝ]) : Quaternion.normSq q = ‖q‖ ^ 2 := by
  rw [Quaternion.normSq_eq_norm_mul_self, pow_two]

private theorem xyz_norm_le (q : ℍ[ℝ]) : ‖xyz q‖ ≤ ‖q‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← qnorm_sq, EuclideanSpace.real_norm_sq_eq, Quaternion.normSq_def', Fin.sum_univ_three]
  change q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 ≤ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2
  linarith [sq_nonneg q.re]

/-- A strict trace margin over the closed Bloch ball from both input deficits. -/
theorem outgoing_trace_gt_deficit_product_sq_div_sixteen (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1)
    (hx : ‖x‖ ≤ 1) :
    let g := spinFilter w₁ * spinFilter w₂
    0 < ((1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂)) ^ 2 / 16 ∧
      ((1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂)) ^ 2 / 16 <
        (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re := by
  let c := 1 - w₁ * w₂
  let s := w₁ + w₂
  let m := s * c⁻¹
  let p := (1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂)
  have hp : 0 < p := mul_pos (sub_pos.mpr hn₁) (sub_pos.mpr hn₂)
  have hbal : ‖c‖ ^ 2 - ‖s‖ ^ 2 = p := by
    rw [← qnorm_sq, ← qnorm_sq]
    exact ordered_norm_balance w₁ w₂ h₁ h₂
  have hgap : ‖s‖ < ‖c‖ := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hcpos := (norm_nonneg s).trans_lt hgap
  have hc : c ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hcpos)
  have hmul (q : ℍ[ℝ]) : ‖c‖ * ‖q * c⁻¹‖ = ‖q‖ := by
    rw [norm_mul, norm_inv, mul_left_comm, mul_inv_cancel₀ (ne_of_gt hcpos), mul_one]
  have hr : ‖c‖ * ‖xyz m‖ ≤ ‖s‖ :=
    (mul_le_mul_of_nonneg_left (xyz_norm_le m) hcpos.le).trans_eq (hmul s)
  let q := pureInput x
  have hq : ‖q‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← qnorm_sq, Quaternion.normSq_def', EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 : ℝ) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    simp
  have hz : ‖rotate c x‖ ≤ 1 := calc
    ‖rotate c x‖ ≤ ‖(c * q) * c⁻¹‖ := xyz_norm_le _
    _ = ‖x‖ := by
      have h := hmul (c * q)
      rw [norm_mul c q, hq] at h
      exact mul_left_cancel₀ (ne_of_gt hcpos) h
    _ ≤ 1 := hx
  have hcos : -‖xyz m‖ ≤ inner ℝ (xyz m) (rotate c x) := by
    have h := mul_le_mul_of_nonneg_left hz (norm_nonneg (xyz m))
    nlinarith only [h, (abs_le.mp (abs_real_inner_le_norm (xyz m) (rotate c x))).1]
  have ha : ‖w₁‖ < 1 :=
    (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [qnorm_sq, one_pow] using hn₁)
  have hb : ‖w₂‖ < 1 :=
    (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [qnorm_sq, one_pow] using hn₂)
  have hprod : ‖w₁‖ * ‖w₂‖ < 1 := by
    simpa only [one_mul] using mul_lt_mul'' ha hb (norm_nonneg _) (norm_nonneg _)
  have hcs : ‖c‖ + ‖s‖ < 4 := by
    have hc' : ‖c‖ ≤ 1 + ‖w₁‖ * ‖w₂‖ := by
      simpa [c, sub_eq_add_neg, norm_mul] using norm_add_le (1 : ℍ[ℝ]) (-(w₁ * w₂))
    linarith only [hc', norm_add_le w₁ w₂, ha, hb, hprod]
  have hmargin : p / 4 < ‖c‖ - ‖s‖ := by
    have h := mul_lt_mul_of_pos_left hcs (sub_pos.mpr hgap)
    nlinarith only [h, hbal]
  change 0 < p ^ 2 / 16 ∧ _
  refine ⟨by positivity, ?_⟩
  rw [outgoing_trace w₁ w₂ x h₁ h₂ hc]
  change p ^ 2 / 16 < Quaternion.normSq c * denominator m (rotate c x)
  rw [qnorm_sq c]
  calc
    p ^ 2 / 16 = (p / 4) ^ 2 := by ring
    _ < (‖c‖ - ‖c‖ * ‖xyz m‖) ^ 2 :=
      (sq_lt_sq₀ (by positivity) (by linarith only [hr, hgap])).mpr
        (hmargin.trans_le (sub_le_sub_left hr _))
    _ = ‖c‖ ^ 2 * (1 - ‖xyz m‖) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold denominator; nlinarith only [hcos]) (sq_nonneg _)

theorem outgoing_on_input (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) (hc : 1 - w₁ * w₂ ≠ 0)
    (_hx : ‖x‖ ≤ 1)
    (ht : 0 < (Matrix.trace ((spinFilter w₁ * spinFilter w₂) * blochMatrix 1 x *
      (spinFilter w₁ * spinFilter w₂)ᴴ)).re) :
    let c := 1 - w₁ * w₂
    let m := (w₁ + w₂) * c⁻¹
    let z := rotate c x
    blochFilter (spinFilter w₁ * spinFilter w₂) x =
      (denominator m z)⁻¹ • numerator m z := by
  dsimp only
  unfold blochFilter
  rw [raw_product w₁ w₂ x h₁ h₂ hc, scale_blochMatrix,
    blochMatrix_trace, Complex.ofReal_re, bloch_blochMatrix, smul_smul]
  have hn := Quaternion.normSq_ne_zero.mpr hc
  rw [outgoing_trace w₁ w₂ x h₁ h₂ hc] at ht
  have hd := right_ne_zero_of_mul (ne_of_gt ht)
  congr 1
  field_simp

end D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
