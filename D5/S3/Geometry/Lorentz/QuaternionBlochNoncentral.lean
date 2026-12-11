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

end D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
