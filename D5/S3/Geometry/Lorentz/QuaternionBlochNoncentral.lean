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
open private outgoing_imaginary from D5.S3.Geometry.Lorentz.QuaternionBlochCenter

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

private theorem fixed_xyz_norm (w : ℍ[ℝ]) (hw : w.re = 0) : ‖xyz w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hnorm := Quaternion.normSq_eq_norm_mul_self w
  rw [← pow_two] at hnorm
  rw [← hnorm]
  rw [EuclideanSpace.real_norm_sq_eq, Quaternion.normSq_def', Fin.sum_univ_three]
  change w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 =
    w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2
  rw [hw]
  ring

/-- The scalar trace step and its equality condition in the closed ball. -/
private theorem fixed_single_margin (w : ℍ[ℝ]) (x : BlochVec) (r : ℝ)
    (hr : ‖xyz w‖ = r) (hx : ‖x‖ ≤ 1) :
    (1 - r) ^ 2 ≤ denominator w x ∧
      (denominator w x = (1 - r) ^ 2 ↔ r = 0 ∨ (‖x‖ = 1 ∧ xyz w = (-r) • x)) := by
  have hr₀ : 0 ≤ r := hr ▸ norm_nonneg _
  have hid : denominator w x - (1 - r) ^ 2 =
      2 * (r + inner ℝ (xyz w) x) := by
    unfold denominator
    rw [hr]
    ring
  have hinner := (abs_le.mp (abs_real_inner_le_norm (xyz w) x)).1
  rw [hr] at hinner
  have hbound := mul_le_mul_of_nonneg_left hx hr₀
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    by_cases hz : r = 0
    · exact Or.inl hz
    · have hrpos : 0 < r := lt_of_le_of_ne hr₀ (Ne.symm hz)
      have hi : inner ℝ (xyz w) x = -r := by linarith
      have hxn : ‖x‖ = 1 := by
        by_contra! hne
        have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx hne) hrpos
        linarith
      have hs : ‖xyz w - (-r) • x‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_nonneg hr₀, hr, hxn, hi]
        ring
      have hzdist : ‖xyz w - (-r) • x‖ = 0 := by
        by_contra h
        exact pow_ne_zero 2 h hs
      exact Or.inr ⟨hxn, sub_eq_zero.mp (norm_eq_zero.mp hzdist)⟩
  · rintro (hz | ⟨hxn, hu⟩)
    · have hw : xyz w = 0 := norm_eq_zero.mp (hr.trans hz)
      simp [denominator, hw, hz]
    · have hi : inner ℝ (xyz w) x = -r := by
        rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq, hxn]
        ring
      linarith

private theorem pair_pureInput_xyz (q : ℍ[ℝ]) (hq : q.re = 0) :
    pureInput (xyz q) = q := by
  ext <;> simp [pureInput, xyz, hq]

private theorem pair_xyz_pureInput (x : BlochVec) : xyz (pureInput x) = x := by
  ext j
  fin_cases j <;> simp [pureInput, xyz]

private theorem pair_conj_pure (c q : ℍ[ℝ]) (hc : c ≠ 0) (hq : q.re = 0) :
    (c * q * c⁻¹).re = 0 := by
  have hcomm (u v : ℍ[ℝ]) : (u * v).re = (v * u).re := by
    simp only [Quaternion.re_mul]
    ring
  rw [hcomm, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, hq]

private theorem pair_rotate_norm (c : ℍ[ℝ]) (hc : c ≠ 0) (x : BlochVec) :
    ‖rotate c x‖ = ‖x‖ := by
  have hp : (pureInput x).re = 0 := rfl
  have h := fixed_xyz_norm (c * pureInput x * c⁻¹) (pair_conj_pure _ _ hc hp)
  rw [norm_mul, norm_mul, norm_inv, mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc),
    one_mul, ← fixed_xyz_norm _ hp, pair_xyz_pureInput] at h
  exact h

private theorem pair_rotate_inverse (c : ℍ[ℝ]) (hc : c ≠ 0) (x : BlochVec) :
    rotate c (rotate c⁻¹ x) = x := by
  have hp : (pureInput x).re = 0 := rfl
  unfold rotate
  rw [pair_pureInput_xyz _ (pair_conj_pure _ _ (inv_ne_zero hc) hp), inv_inv,
    mul_assoc c⁻¹ (pureInput x) c, ← mul_assoc c c⁻¹, mul_inv_cancel₀ hc, one_mul,
    mul_assoc (pureInput x),
    mul_inv_cancel₀ hc, mul_one, pair_xyz_pureInput]

/-- Least raw trace and exact minimizing inputs for a locked ordered filter pair. -/
theorem fixed_pair_trace_isLeast_and_eq (w₁ w₂ : ℍ[ℝ])
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    let c := 1 - w₁ * w₂
    let s := w₁ + w₂
    let m := s * c⁻¹
    let g := spinFilter w₁ * spinFilter w₂
    let T := fun x : BlochVec => (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re
    let L := (‖c‖ - ‖s‖) ^ 2
    IsLeast (T '' {x : BlochVec | ‖x‖ ≤ 1}) L ∧
      ∀ x : BlochVec, ‖x‖ ≤ 1 → (T x = L ↔
        s = 0 ∨ (‖x‖ = 1 ∧ xyz m = (-‖m‖) • rotate c x)) := by
  dsimp only
  let c : ℍ[ℝ] := 1 - w₁ * w₂
  let s := w₁ + w₂
  let m := s * c⁻¹
  let g := spinFilter w₁ * spinFilter w₂
  let T := fun x : BlochVec => (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re
  let L := (‖c‖ - ‖s‖) ^ 2
  change IsLeast (T '' {x : BlochVec | ‖x‖ ≤ 1}) L ∧ _
  have hc : c ≠ 0 := (QuaternionBoostFactor.ordered_polar_factor w₁ w₂ h₁ h₂ hn₁ hn₂).1
  have hc₀ := norm_pos_iff.mpr hc
  have hm : m.re = 0 := outgoing_imaginary _ _ h₁ h₂
  have hxyz := fixed_xyz_norm m hm
  have hmul : ‖c‖ * ‖m‖ = ‖s‖ := by
    change ‖c‖ * ‖s * c⁻¹‖ = ‖s‖
    rw [norm_mul, norm_inv, mul_left_comm, mul_inv_cancel₀ hc₀.ne', mul_one]
  have hL : ‖c‖ ^ 2 * (1 - ‖m‖) ^ 2 = L := by
    dsimp [L]
    rw [← mul_pow, mul_sub, mul_one, hmul]
  have hz : ‖m‖ = 0 ↔ s = 0 := by
    rw [norm_eq_zero]
    exact mul_eq_zero.trans (or_iff_left (inv_ne_zero hc))
  have hstep (x : BlochVec) (hx : ‖x‖ ≤ 1) :
      L ≤ T x ∧ (T x = L ↔
        s = 0 ∨ (‖x‖ = 1 ∧ xyz m = (-‖m‖) • rotate c x)) := by
    have hrot := pair_rotate_norm c hc x
    have ⟨hle, heq⟩ := fixed_single_margin m (rotate c x) ‖m‖ hxyz (hrot.trans_le hx)
    have hT : T x = ‖c‖ ^ 2 * denominator m (rotate c x) := by
      simpa only [qnorm_sq] using outgoing_trace w₁ w₂ x h₁ h₂ hc
    rw [← hL, hT]
    refine ⟨mul_le_mul_of_nonneg_left hle (sq_nonneg _), ?_⟩
    rw [mul_right_inj' (pow_ne_zero _ hc₀.ne'), heq, hz, hrot]
  refine ⟨⟨?_, ?_⟩, fun x hx => (hstep x hx).2⟩
  · by_cases hs : s = 0
    · have hx : ‖(0 : BlochVec)‖ ≤ 1 := by simp
      exact ⟨0, hx, (hstep 0 hx).2.mpr (Or.inl hs)⟩
    · have hmpos : 0 < ‖m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt hz.mp hs))
      let z := (-‖m‖)⁻¹ • xyz m
      have hz₁ : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_nonneg hmpos.le,
          hxyz, inv_mul_cancel₀ hmpos.ne']
      let x := rotate c⁻¹ z
      have hx₁ : ‖x‖ = 1 := (pair_rotate_norm _ (inv_ne_zero hc) _).trans hz₁
      refine ⟨x, hx₁.le, (hstep x hx₁.le).2.mpr (Or.inr ⟨hx₁, ?_⟩)⟩
      rw [pair_rotate_inverse c hc z]
      exact (smul_inv_smul₀ (neg_ne_zero.mpr hmpos.ne') _).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact (hstep x hx).1

set_option maxHeartbeats 1000000 in
/-- The trace minimizer is unique exactly when the outgoing axis is nonzero. -/
theorem fixed_pair_axis_cases (w₁ w₂ : ℍ[ℝ])
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    let c := 1 - w₁ * w₂
    let s := w₁ + w₂
    let m := s * c⁻¹
    let g := spinFilter w₁ * spinFilter w₂
    let T := fun x : BlochVec => (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re
    let L := (‖c‖ - ‖s‖) ^ 2
    (xyz m = 0 ↔ s = 0) ∧
      (s = 0 ↔ ∀ x : BlochVec, ‖x‖ ≤ 1 → T x = L) ∧
      (s ≠ 0 →
        let xstar := rotate c⁻¹ ((-‖m‖)⁻¹ • xyz m)
        ‖xstar‖ = 1 ∧
          ∀ x : BlochVec, ‖x‖ ≤ 1 → (T x = L ↔ x = xstar)) := by
  dsimp only
  let c : ℍ[ℝ] := 1 - w₁ * w₂
  let s : ℍ[ℝ] := w₁ + w₂
  let m := s * c⁻¹
  let g := spinFilter w₁ * spinFilter w₂
  let T := fun x : BlochVec => (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re
  let L := (‖c‖ - ‖s‖) ^ 2
  let z := (-‖m‖)⁻¹ • xyz m
  let xstar := rotate c⁻¹ z
  change (xyz m = 0 ↔ s = 0) ∧
    (s = 0 ↔ ∀ x : BlochVec, ‖x‖ ≤ 1 → T x = L) ∧
    (s ≠ 0 → ‖xstar‖ = 1 ∧ ∀ x : BlochVec, ‖x‖ ≤ 1 → (T x = L ↔ x = xstar))
  have hc : c ≠ 0 := (QuaternionBoostFactor.ordered_polar_factor w₁ w₂ h₁ h₂ hn₁ hn₂).1
  have hm : m.re = 0 := outgoing_imaginary w₁ w₂ h₁ h₂
  have hxyz := fixed_xyz_norm m hm
  have hmzero : m = 0 ↔ s = 0 := mul_eq_zero.trans (or_iff_left (inv_ne_zero hc))
  have heq (x : BlochVec) (hx : ‖x‖ ≤ 1) :
      T x = L ↔ s = 0 ∨ (‖x‖ = 1 ∧ xyz m = (-‖m‖) • rotate c x) :=
    (fixed_pair_trace_isLeast_and_eq w₁ w₂ h₁ h₂ hn₁ hn₂).2 x hx
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← (norm_eq_zero : ‖xyz m‖ = 0 ↔ xyz m = 0), hxyz, norm_eq_zero]
    exact hmzero
  · exact fun hs x hx => (heq x hx).mpr (Or.inl hs)
  · intro hall
    have hzero : ‖(0 : BlochVec)‖ ≤ 1 := by simp
    rcases (heq 0 hzero).mp (hall 0 hzero) with hs | ⟨hn, _⟩
    · exact hs
    · simp at hn
  · intro hs
    have hpos : 0 < ‖m‖ := norm_pos_iff.mpr (mt hmzero.mp hs)
    have hneg := neg_ne_zero.mpr hpos.ne'
    have hz : ‖z‖ = 1 := by
      dsimp [z]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_nonneg hpos.le,
        hxyz, inv_mul_cancel₀ hpos.ne']
    have hstar : ‖xstar‖ = 1 := (pair_rotate_norm _ (inv_ne_zero hc) z).trans hz
    refine ⟨hstar, fun x hx => ⟨?_, ?_⟩⟩
    · intro hmin
      rcases (heq x hx).mp hmin with hzero | ⟨_, hdir⟩
      · exact (hs hzero).elim
      · have hrot : rotate c x = z := calc
          rotate c x = (-‖m‖)⁻¹ • ((-‖m‖) • rotate c x) :=
            (inv_smul_smul₀ hneg _).symm
          _ = z := congrArg ((-‖m‖)⁻¹ • ·) hdir.symm
        have hinv : rotate c⁻¹ (rotate c x) = x := by
          simpa only [inv_inv] using pair_rotate_inverse c⁻¹ (inv_ne_zero hc) x
        exact hinv.symm.trans (congrArg (rotate c⁻¹) hrot)
    · rintro rfl
      apply (heq xstar hstar.le).mpr
      refine Or.inr ⟨hstar, ?_⟩
      change xyz m = (-‖m‖) • rotate c (rotate c⁻¹ z)
      rw [pair_rotate_inverse c hc z]
      exact (smul_inv_smul₀ hneg _).symm


namespace Aligned

open scoped Topology

def aligned (e : BlochVec) (a : ℝ) : ℍ[ℝ] := ⟨0, a * e 0, a * e 1, a * e 2⟩
def gain (a b : ℝ) : ℝ := (a + b) / (1 + a * b)
def axial (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)
def transverse (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
def axialDen (e : BlochVec) (k : ℝ) (x : BlochVec) : ℝ := 1 + k * ⟪e, x⟫_ℝ
def ordered (e : BlochVec) (a b : ℝ) : SpinMat :=
  spinFilter (aligned e a) * spinFilter (aligned e b)
def alignedMap (e : BlochVec) (k h : ℝ) (x : BlochVec) : BlochVec :=
  (axialDen e k x)⁻¹ • (h • x + (k + (1-h) * ⟪e, x⟫_ℝ) • e)

private theorem xyz_aligned (e : BlochVec) (a : ℝ) : xyz (aligned e a) = a • e := by
  ext i
  fin_cases i <;> rfl

private theorem aligned_mul (e : BlochVec) (he : ‖e‖ = 1) (a b : ℝ) :
    aligned e a * aligned e b = ((- (a * b) : ℝ) : ℍ[ℝ]) := by
  have hu : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq e
    rw [he, Fin.sum_univ_three] at h
    linarith
  ext
  · simp [aligned]
    linear_combination -a*b*hu
  all_goals simp [aligned]; ring

private theorem rotate_real (s : ℝ) (hs : s ≠ 0) (x : BlochVec) :
    rotate (s : ℍ[ℝ]) x = x := by
  rw [rotate, ← Quaternion.coe_inv, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    smul_smul, inv_mul_cancel₀ hs, one_smul, pair_xyz_pureInput]

private theorem aligned_data (e : BlochVec) (he : ‖e‖ = 1) (a b : ℝ)
    (hs : 0 < 1 + a * b) (x : BlochVec) :
    let c := 1 - aligned e a * aligned e b
    let m := (aligned e a + aligned e b) * c⁻¹
    c ≠ 0 ∧ rotate c x = x ∧ xyz m = gain a b • e := by
  dsimp only
  have hc : 1 - aligned e a * aligned e b = ((1 + a * b : ℝ) : ℍ[ℝ]) := by
    rw [aligned_mul e he, ← Quaternion.coe_one, ← Quaternion.coe_sub]
    congr 1
    ring
  rw [hc]
  refine ⟨fun h => (ne_of_gt hs) (by simpa using congrArg QuaternionAlgebra.re h),
    rotate_real _ hs.ne' x, ?_⟩
  have hadd : aligned e a + aligned e b = aligned e (a + b) := by
    ext <;> simp [aligned] <;> ring
  rw [hadd, ← Quaternion.coe_inv, Quaternion.mul_coe_eq_smul, xyz_smul, xyz_aligned, smul_smul]
  congr 1
  simp [gain, div_eq_mul_inv, mul_comm]

private theorem aligned_parameters (a b : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    0 < 1 + a*b ∧ 0 ≤ gain a b ∧ gain a b < 1 ∧
      0 ≤ axial (gain a b) ∧ axial (gain a b) < 1 ∧
      0 < transverse (gain a b) ∧
      transverse (gain a b)^2 = 1 - axial (gain a b)^2 := by
  have hs : 0 < 1 + a*b := by linarith [mul_nonneg ha₀ hb₀]
  have ht₀ : 0 ≤ gain a b := div_nonneg (add_nonneg ha₀ hb₀) hs.le
  have ht₁ : gain a b < 1 := by
    apply (div_lt_iff₀ hs).2
    nlinarith [mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr hb₁)]
  let t := gain a b
  have hd : 0 < 1 + t ^ 2 := by positivity
  refine ⟨hs, ht₀, ht₁, div_nonneg (by positivity) hd.le, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ hd).2
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt ht₁))]
  · apply div_pos _ hd
    nlinarith only [mul_pos (show 0 < 1 - t by linarith only [ht₁])
      (show 0 < 1 + t by linarith only [ht₀])]
  · unfold axial transverse
    field_simp
    ring

private theorem den_lower (e : BlochVec) (he : ‖e‖ = 1) {k A : ℝ}
    (hk : 0 ≤ k) (x : BlochVec) (hx : ‖x‖ = A) :
    1 - k*A ≤ axialDen e k x := by
  have h := abs_real_inner_le_norm e x
  rw [he, hx, one_mul] at h
  unfold axialDen
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 hk]

private theorem margin {k A : ℝ} (hk : 0 ≤ k) (hk' : k < 1) (hA : A ≤ 1) :
    0 < 1 - k*A := by
  linarith [mul_le_mul_of_nonneg_left hA hk]

private theorem aligned_normalized (e : BlochVec) (he : ‖e‖ = 1)
    (a b : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (x : BlochVec) (hx : ‖x‖ ≤ 1) :
    let t := gain a b
    0 < (Matrix.trace (ordered e a b * blochMatrix 1 x * (ordered e a b)ᴴ)).re ∧
    blochFilter (ordered e a b) x = alignedMap e (axial t) (transverse t) x := by
  dsimp only
  obtain ⟨hs, ht, _, hk, hk', _, _⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  obtain ⟨hc, hr, hm⟩ := aligned_data e he a b hs x
  let t := gain a b
  let z := ⟪e, x⟫_ℝ
  let c := 1 - aligned e a * aligned e b
  let m := (aligned e a + aligned e b) * c⁻¹
  change xyz m = t • e at hm
  have hnorm : ‖xyz m‖ = t := by
    rw [hm, norm_smul, Real.norm_of_nonneg ht, he, mul_one]
  have hi : ⟪xyz m, x⟫_ℝ = t*z := by rw [hm, real_inner_smul_left]
  have hd : 0 < axialDen e (axial t) x :=
    (margin hk hk' hx).trans_le (den_lower e he hk x rfl)
  have hscale : 0 < 1 + t ^ 2 := by positivity
  have hd' : denominator m x = (1+t^2) * axialDen e (axial t) x := by
    rw [denominator, hnorm, hi]
    unfold axialDen axial
    change 1 + t^2 + 2*(t*z) = (1+t^2) * (1 + (2*t / (1+t^2))*z)
    field_simp
  have traceEq := outgoing_trace (aligned e a) (aligned e b) x rfl rfl hc
  dsimp only at traceEq
  rw [hr] at traceEq
  change (Matrix.trace (ordered e a b * blochMatrix 1 x * (ordered e a b)ᴴ)).re =
    Quaternion.normSq c * denominator m x at traceEq
  have htr : 0 < (Matrix.trace (ordered e a b * blochMatrix 1 x * (ordered e a b)ᴴ)).re := by
    rw [traceEq, hd']
    have hnc : 0 < Quaternion.normSq c :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hc).symm
    exact mul_pos hnc (mul_pos hscale hd)
  refine ⟨htr, ?_⟩
  have hout := outgoing_on_input (aligned e a) (aligned e b) x rfl rfl hc hx htr
  dsimp only at hout
  rw [hr] at hout
  change blochFilter (ordered e a b) x = (denominator m x)⁻¹ • numerator m x at hout
  rw [hout, hd', numerator, hnorm, hi, hm, alignedMap]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  change ((1+t^2) * axialDen e (axial t) x)⁻¹ *
      ((1-t^2) * x i + 2 * (1+t*z) * (t * e i)) =
    (axialDen e (axial t) x)⁻¹ *
      (transverse t * x i + (axial t + (1-transverse t)*z) * e i)
  generalize axialDen e (axial t) x = d at hd ⊢
  unfold transverse axial
  field_simp [hd.ne', hscale.ne']
  ring

private theorem pairing (e : BlochVec) (he : ‖e‖ = 1) (k h : ℝ)
    (hh : h ^ 2 = 1 - k ^ 2) (x y : BlochVec)
    (hx : axialDen e k x ≠ 0) (hy : axialDen e k y ≠ 0) :
    1 - ⟪alignedMap e k h x, alignedMap e k h y⟫_ℝ =
      h^2 * (1 - ⟪x, y⟫_ℝ) / (axialDen e k x * axialDen e k y) := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [alignedMap, real_inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, hee,
    show ⟪x, e⟫_ℝ = ⟪e, x⟫_ℝ from real_inner_comm _ _]
  field_simp [hx, hy]
  unfold axialDen
  linear_combination (⟪e,x⟫_ℝ * ⟪e,y⟫_ℝ - 1) * hh

private theorem secant_identity (e : BlochVec) (he : ‖e‖ = 1) (k h A : ℝ)
    (hh : h ^ 2 = 1 - k ^ 2) (x y : BlochVec) (hx : ‖x‖ = A) (hy : ‖y‖ = A)
    (hdx : axialDen e k x ≠ 0) (hdy : axialDen e k y ≠ 0) :
    ‖alignedMap e k h x - alignedMap e k h y‖^2 =
      h^2 / (axialDen e k x * axialDen e k y) * ‖x-y‖^2 -
      h^2 * (1-A^2) * (axialDen e k x - axialDen e k y)^2 /
        (axialDen e k x * axialDen e k y)^2 := by
  have hxy := pairing e he k h hh x y hdx hdy
  have hxx := pairing e he k h hh x x hdx hdx
  have hyy := pairing e he k h hh y y hdy hdy
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx] at hxx
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy] at hyy
  rw [norm_sub_sq_real, norm_sub_sq_real x y, hx, hy]
  generalize axialDen e k x = d at hdx hxy hxx ⊢
  generalize axialDen e k y = d' at hdy hxy hyy ⊢
  field_simp [hdx,hdy] at hxy hxx hyy ⊢
  linear_combination 2 * d * d' * hxy - d'^2 * hxx - d^2 * hyy

private theorem secant_comparison (e : BlochVec) (he : ‖e‖ = 1) {k h A : ℝ}
    (hk : 0 ≤ k) (hk' : k < 1) (hh₀ : 0 < h) (hh : h^2 = 1-k^2)
    (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1) (x y : BlochVec)
    (hx : ‖x‖ = A) (hy : ‖y‖ = A) :
    ‖alignedMap e k h x - alignedMap e k h y‖ ≤
      h / (1-k*A) * ‖x-y‖ ∧
    (axialDen e k x = axialDen e k y →
      ‖alignedMap e k h x - alignedMap e k h y‖ =
        h / axialDen e k x * ‖x-y‖) := by
  have hmin := margin hk hk' hA₁
  have hdx : 0 < axialDen e k x := hmin.trans_le (den_lower e he hk x hx)
  have hdy : 0 < axialDen e k y := hmin.trans_le (den_lower e he hk y hy)
  have hid := secant_identity e he k h A hh x y hx hy hdx.ne' hdy.ne'
  have hp : (1-k*A)^2 ≤ axialDen e k x * axialDen e k y := by
    rw [pow_two]
    exact mul_le_mul (den_lower e he hk x hx) (den_lower e he hk y hy) hmin.le hdx.le
  have hrem : 0 ≤ h^2 * (1-A^2) * (axialDen e k x - axialDen e k y)^2 /
        (axialDen e k x * axialDen e k y)^2 := by
    have hsum : 0 ≤ 1+A := by linarith only [hA₀]
    have : 0 ≤ 1-A^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hA₁) hsum]
    positivity
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, div_pow, hid]
    exact (sub_le_self _ hrem).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hp) (sq_nonneg _))
  · intro hdd
    rw [← hdd, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, sub_zero,
      ← pow_two, ← div_pow, ← mul_pow] at hid
    apply le_antisymm <;>
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp <;> rw [hid]

def IsSecantBound (f : BlochVec → BlochVec) (A L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y : BlochVec, ‖x‖ = A → ‖y‖ = A → x ≠ y →
    ‖f x - f y‖ ≤ L * ‖x-y‖

private theorem equal_radius_secant_bound (e : BlochVec) (he : ‖e‖ = 1)
    (a b A : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1) :
    IsSecantBound (blochFilter (ordered e a b)) A
      (transverse (gain a b) / (1 - axial (gain a b)*A)) := by
  obtain ⟨_, _, _, hk, hk', hh₀, hh⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  exact ⟨div_nonneg hh₀.le (margin hk hk' hA₁).le, fun x y hx hy _ => by
    rw [(aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ x (hx.trans_le hA₁)).2,
      (aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ y (hy.trans_le hA₁)).2]
    exact (secant_comparison e he hk hk' hh₀ hh hA₀ hA₁ x y hx hy).1⟩

private theorem equal_radius_center (f : BlochVec → BlochVec) :
    IsLeast {L : ℝ | IsSecantBound f 0 L} 0 := by
  refine ⟨⟨le_rfl, ?_⟩, fun _ h => h.1⟩
  intro x y hx hy hxy
  exact False.elim (hxy ((norm_eq_zero.mp hx).trans (norm_eq_zero.mp hy).symm))

private theorem meridian_secant (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e,j⟫_ℝ = 0) {A z : ℝ} (hA : 0 < A) (hz : z ∈ Set.Ioo (-A) A) :
    ∃ x y : BlochVec, ‖x‖ = A ∧ ‖y‖ = A ∧ x ≠ y ∧
      ⟪e,x⟫_ℝ = z ∧ ⟪e,y⟫_ℝ = z := by
  let s := √(A^2-z^2)
  have hrad : 0 < A^2-z^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hz.2) (show 0 < A+z by linarith only [hz.1])]
  have hs := Real.sqrt_pos.mpr hrad
  let x := z • e + s • j
  let y := z • e - s • j
  have hnorm (r : ℝ) (hr : r^2 = A^2-z^2) : ‖z • e + r • j‖ = A := by
    have horth : ⟪z • e, r • j⟫_ℝ = 0 := by simp [real_inner_smul_left, inner_smul_right, hej]
    have heq : ‖z • e + r • j‖^2 = A^2 := by
      rw [norm_add_sq_real, horth, norm_smul, norm_smul, he, hj, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hr]
      ring
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hA.le).mp heq.le)
      ((sq_le_sq₀ hA.le (norm_nonneg _)).mp heq.ge)
  have hsq : s^2 = A^2-z^2 := Real.sq_sqrt hrad.le
  have hy' : y = z • e + (-s) • j := by simp [y, sub_eq_add_neg]
  have hje : ⟪j,e⟫_ℝ = 0 := (real_inner_comm e j).trans hej
  refine ⟨x, y, hnorm s hsq, ?_, ?_, ?_, ?_⟩
  · rw [hy']
    exact hnorm (-s) (by simpa only [neg_sq] using hsq)
  · intro hxy
    have h := congrArg (fun v : BlochVec => ⟪j,v⟫_ℝ) hxy
    change ⟪j,z • e + s • j⟫_ℝ = ⟪j,z • e - s • j⟫_ℝ at h
    simp [inner_add_right, inner_sub_right, inner_smul_right, hje, hj] at h
    change 0 < s at hs
    linarith only [h, hs]
  · simp [x, inner_add_right, inner_smul_right, he, hej]
  · simp [y, inner_sub_right, inner_smul_right, he, hej]

private theorem equal_radius_secant_isLeast (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e,j⟫_ℝ = 0)
    (a b A : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hA₀ : 0 < A) (hA₁ : A ≤ 1) :
    IsLeast {L : ℝ | IsSecantBound (blochFilter (ordered e a b)) A L}
      (transverse (gain a b) / (1 - axial (gain a b)*A)) := by
  refine ⟨equal_radius_secant_bound e he a b A ha₀ ha₁ hb₀ hb₁ hA₀.le hA₁, ?_⟩
  intro L hL
  obtain ⟨_, _, _, hk, hk', hh₀, hh⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  let k := axial (gain a b)
  let h := transverse (gain a b)
  have hmargin := margin hk hk' hA₁
  have hinterval : -A < A := by linarith only [hA₀]
  have hnb : (nhdsWithin (-A) (Set.Ioo (-A) A)).NeBot := left_nhdsWithin_Ioo_neBot hinterval
  have hlim : Filter.Tendsto (fun z : ℝ => h / (1+k*z))
      (nhdsWithin (-A) (Set.Ioo (-A) A)) (𝓝 (h / (1-k*A))) := by
    have hden : 1 + k * (-A) ≠ 0 := by convert hmargin.ne' using 1; ring
    have hcont : ContinuousAt (fun z : ℝ => h / (1+k*z)) (-A) :=
      continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden
    have hform : h / (1+k*(-A)) = h / (1-k*A) := by ring_nf
    rw [← hform]
    exact hcont.continuousWithinAt
  apply le_of_tendsto (hx := hnb) hlim
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨x, y, hx, hy, hxy, hxz, hyz⟩ := meridian_secant e j he hj hej hA₀ hz
  have hd : axialDen e k x = axialDen e k y := by unfold axialDen; rw [hxz,hyz]
  have hdz : axialDen e k x = 1+k*z := by unfold axialDen; rw [hxz]
  have hsec := (secant_comparison e he hk hk' hh₀ hh hA₀.le hA₁ x y hx hy).2 hd
  change ‖alignedMap e k h x - alignedMap e k h y‖ = _ at hsec
  rw [hdz] at hsec
  have hbound := hL.2 x y hx hy hxy
  rw [(aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ x (hx.trans_le hA₁)).2,
    (aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ y (hy.trans_le hA₁)).2, hsec] at hbound
  exact le_of_mul_le_mul_right hbound (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
private theorem den_eq_south (e : BlochVec) (he : ‖e‖ = 1) {k A : ℝ} (hk : 0 < k)
    (x : BlochVec) (hx : ‖x‖ = A)
    (hd : axialDen e k x = 1-k*A) :
    x = (-A) • e := by
  have hz : ⟪e,x⟫_ℝ = -A := by
    unfold axialDen at hd
    have heq : k * ⟪e,x⟫_ℝ = k * (-A) := by linarith only [hd]
    exact (mul_left_cancel₀ hk.ne') heq
  have hsq : ‖x - (-A) • e‖^2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, hx, he, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, real_inner_comm e x, hz]
    ring
  rw [pow_two, mul_self_eq_zero] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hsq)

private theorem equal_radius_secant_strict (e : BlochVec) (he : ‖e‖ = 1)
    (a b A : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1) (hk₀ : 0 < axial (gain a b))
    (x y : BlochVec) (hx : ‖x‖ = A) (hy : ‖y‖ = A) (hxy : x ≠ y) :
    let f := blochFilter (ordered e a b)
    ‖f x-f y‖ < transverse (gain a b) / (1-axial (gain a b)*A) * ‖x-y‖ := by
  dsimp only
  obtain ⟨_, _, _, hk, hk', hh₀, hh⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  let k := axial (gain a b)
  let h := transverse (gain a b)
  let d := axialDen e k x
  let d' := axialDen e k y
  let m := 1-k*A
  have hm : 0 < m := margin hk hk' hA₁
  have hmx : m ≤ d := den_lower e he hk x hx
  have hmy : m ≤ d' := den_lower e he hk y hy
  have hdx := hm.trans_le hmx
  have hdy := hm.trans_le hmy
  have hp : m^2 < d*d' := by
    rw [pow_two]
    rcases hmx.lt_or_eq with hxm | hxm
    · exact (mul_lt_mul_of_pos_right hxm hm).trans_le (mul_le_mul_of_nonneg_left hmy hdx.le)
    · have hym : m < d' := hmy.lt_of_ne (by
        intro hy'
        exact hxy ((den_eq_south e he hk₀ x hx hxm.symm).trans
          (den_eq_south e he hk₀ y hy hy'.symm).symm))
      exact (mul_lt_mul_of_pos_left hym hm).trans_le (mul_le_mul_of_nonneg_right hmx hdy.le)
  have hrem : 0 ≤ h^2 * (1-A^2) * (d-d')^2 / (d*d')^2 := by
    have hsum : 0 ≤ 1+A := by linarith only [hA₀]
    have : 0 ≤ 1-A^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hA₁) hsum]
    positivity
  have hδ : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [(aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ x (hx.trans_le hA₁)).2,
    (aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ y (hy.trans_le hA₁)).2]
  change ‖alignedMap e k h x - alignedMap e k h y‖ < h/m * ‖x-y‖
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, div_pow, secant_identity e he k h A hh x y hx hy hdx.ne' hdy.ne']
  change h^2 / (d*d') * ‖x-y‖^2 - h^2 * (1-A^2) * (d-d')^2 / (d*d')^2 <
    h^2/m^2 * ‖x-y‖^2
  exact (sub_le_self _ hrem).trans_lt (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_left (by positivity) (by positivity) hp) (by positivity))

private theorem exists_transverse_axis (e : BlochVec) :
    ∃ j : BlochVec, ‖j‖ = 1 ∧ ⟪e, j⟫_ℝ = 0 := by
  classical
  let v : BlochVec :=
    if e 0 = 0 ∧ e 1 = 0 then EuclideanSpace.single 0 1 else
      EuclideanSpace.single 0 (-e 1) + EuclideanSpace.single 1 (e 0)
  have zv : ⟪e, v⟫_ℝ = 0 := by
    unfold v
    split
    · rename_i h
      simp [EuclideanSpace.inner_single_right, h.1]
    · rw [inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp only [RCLike.conj_to_real]
      ring
  have hv : v ≠ 0 := by
    unfold v
    split
    · intro h
      have h0 := congrArg (fun x : BlochVec => x 0) h
      simp at h0
    · rename_i h
      intro hn
      apply h
      have h0 := congrArg (fun x : BlochVec => x 0) hn
      have h1 := congrArg (fun x : BlochVec => x 1) hn
      exact ⟨by simpa [PiLp.single_apply] using h1,
        neg_eq_zero.mp (by simpa [PiLp.single_apply] using h0)⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · rw [real_inner_smul_right, zv, mul_zero]

end Aligned

open Aligned

/-- The optimal Euclidean secant constant on a common Bloch sphere. A nonzero aligned filter
has strict inequality on every distinct chord even when the optimal constant is positive. -/
theorem aligned_equal_radius_secant (e : BlochVec) (he : ‖e‖ = 1)
    (a b A : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1) :
    let f := fun x : BlochVec => blochFilter (ordered e a b) x
    let C := transverse (gain a b) / (1 - axial (gain a b) * A)
    IsLeast {L : ℝ | IsSecantBound f A L} (if A = 0 then 0 else C) ∧
      (0 < axial (gain a b) → ∀ x y : BlochVec, ‖x‖ = A → ‖y‖ = A → x ≠ y →
        ‖f x - f y‖ < C * ‖x - y‖) := by
  dsimp only
  refine ⟨?_, Aligned.equal_radius_secant_strict e he a b A ha₀ ha₁ hb₀ hb₁ hA₀ hA₁⟩
  by_cases hA : A = 0
  · subst A
    simpa using Aligned.equal_radius_center (blochFilter (ordered e a b))
  · obtain ⟨j, hj, hej⟩ := Aligned.exists_transverse_axis e
    simpa [hA] using Aligned.equal_radius_secant_isLeast e j he hj hej a b A ha₀ ha₁ hb₀ hb₁
      (lt_of_le_of_ne hA₀ (Ne.symm hA)) hA₁

end D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
