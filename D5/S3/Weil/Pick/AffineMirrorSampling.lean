/- GID: D5/S3/Weil/Pick/AffineMirrorSampling
   generality: G
   mirror-B: D5/B/S3/Weil/Pick/AffineMirrorSampling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp affine masking and a uniform three-height negative mirror witness. -/

import D5.S3.Weil.Pick.TwoPointMirrorPortCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Sharp affine masking of a mirror-resolvent pair

The scalar residue one at poles `i` and `-i` is taken from the existing matrix
mirror transfer. Adding the affine transfer `beta * z` adds the constant
`beta` to its Nevanlinna kernel. At heights two and three, positivity holds
exactly for `beta ≥ 1/12`. At any three distinct heights above one, an explicit
vector annihilates this constant background and retains a negative quadratic
form. The result concerns this rational transfer, with no zeta identification.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder
open D5.S3.Weil.Pick.TwoPointMirrorPortCriterion

namespace D5.S3.Weil.Pick.AffineMirrorSampling

/-- The full sampled mirror kernel with the affine-transfer background. -/
def affineMirrorGram {n : ℕ} (beta : ℝ) (height : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j =>
  mirrorNevanlinnaBlock Complex.I (1 : Matrix Unit Unit ℂ)
    ((height i : ℂ) * Complex.I) ((height j : ℂ) * Complex.I) () () + beta

private theorem inv_imag (t : ℝ) :
    (((t : ℂ) * Complex.I)⁻¹) = -((t⁻¹ : ℝ) : ℂ) * Complex.I := by
  rw [_root_.mul_inv_rev, Complex.inv_I, ← Complex.ofReal_inv]
  ring

private theorem mirror_imaginary (a : ℝ) (ha : 1 < a) :
    mirrorResolvent Complex.I (1 : Matrix Unit Unit ℂ) ((a : ℂ) * Complex.I) () () =
      ((2 * a / (a ^ 2 - 1) : ℝ) : ℂ) * Complex.I := by
  have hminus : 1 - a ≠ 0 := by linarith
  have hplus : -1 - a ≠ 0 := by linarith
  have hsq : a ^ 2 - 1 ≠ 0 := by nlinarith
  have hm : Complex.I - (a : ℂ) * Complex.I = ((1 - a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hp : star Complex.I - (a : ℂ) * Complex.I = ((-1 - a : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.star_def, Complex.conj_I]
    push_cast; ring
  simp only [mirrorResolvent, Matrix.add_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, star_one, smul_eq_mul,
    mul_one, hm, hp, inv_imag]
  have hr : -(1 - a)⁻¹ - (-1 - a)⁻¹ = 2 * a / (a ^ 2 - 1) := by
    field_simp [hminus, hplus, hsq]
    ring
  have hc := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hr
  push_cast at hc ⊢
  linear_combination hc

private theorem imaginary_entry (beta a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    mirrorNevanlinnaBlock Complex.I (1 : Matrix Unit Unit ℂ)
        ((a : ℂ) * Complex.I) ((b : ℂ) * Complex.I) () () + (beta : ℂ) =
      ((beta + 2 * (a * b - 1) / ((a ^ 2 - 1) * (b ^ 2 - 1)) : ℝ) : ℂ) := by
  have hsum : a + b ≠ 0 := by linarith
  have ha' : a ^ 2 - 1 ≠ 0 := by nlinarith
  have hb' : b ^ 2 - 1 ≠ 0 := by nlinarith
  have hcross : (a : ℂ) * Complex.I - star ((b : ℂ) * Complex.I) =
      ((a + b : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp only [mirrorNevanlinnaBlock, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, mirror_imaginary a ha,
    mirror_imaginary b hb, hcross, inv_imag]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hr : (a + b)⁻¹ * (2 * a / (a ^ 2 - 1) + 2 * b / (b ^ 2 - 1)) =
      2 * (a * b - 1) / ((a ^ 2 - 1) * (b ^ 2 - 1)) := by
    field_simp [hsum, ha', hb']
    ring
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at hc ⊢
  linear_combination hc -
    (((a : ℂ) + b)⁻¹ * (2 * (a : ℂ) / ((a : ℂ) ^ 2 - 1) +
      2 * (b : ℂ) / ((b : ℂ) ^ 2 - 1))) * Complex.I_sq

private theorem two_gram (beta : ℝ) :
    affineMirrorGram beta ![2, 3] =
      (!![(beta : ℂ) + 2 / 3, beta + 5 / 12;
          beta + 5 / 12, beta + 1 / 4] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  change mirrorNevanlinnaBlock _ _ _ _ () () + _ = _
  rw [imaginary_entry beta _ _ (by fin_cases i <;> norm_num)
    (by fin_cases j <;> norm_num)]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Two prescribed locations admit exactly this affine masking threshold,
including its singular endpoint. -/
theorem two_sample_posSemidef_iff (beta : ℝ) :
    (affineMirrorGram beta ![2, 3]).PosSemidef ↔ 1 / 12 ≤ beta := by
  constructor
  · intro h
    have hr := h.re_dotProduct_nonneg (![2, -3] : Fin 2 → ℂ)
    rw [two_gram] at hr
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
      Complex.star_def] at hr
    linarith
  · intro h
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![3, 2; 0, 0]
    let W : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
    have hV := (Matrix.posSemidef_conjTranspose_mul_self V).smul
      (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    have hW := (Matrix.posSemidef_conjTranspose_mul_self W).smul
      (show (0 : ℝ) ≤ beta - 1 / 12 by linarith)
    have heq : affineMirrorGram beta ![2, 3] =
        (1 / 12 : ℝ) • (Vᴴ * V) + (beta - 1 / 12) • (Wᴴ * W) := by
      rw [two_gram]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      fin_cases i <;> fin_cases j <;>
        norm_num [V, W, Complex.star_def] <;> ring
    rw [heq]
    exact hV.add hW

set_option maxRecDepth 4096 in
private theorem cancellation_quadratic (beta a b c : ℝ)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    let v : Fin 3 → ℂ := ![((a * (b - c) : ℝ) : ℂ),
      ((b * (c - a) : ℝ) : ℂ), ((c * (a - b) : ℝ) : ℂ)]
    (star v ⬝ᵥ (affineMirrorGram beta ![a, b, c] *ᵥ v)).re =
      -2 * ((a - b) * (b - c) * (c - a)) ^ 2 /
        ((a ^ 2 - 1) * (b ^ 2 - 1) * (c ^ 2 - 1)) := by
  have ha' : a ^ 2 - 1 ≠ 0 := by nlinarith
  have hb' : b ^ 2 - 1 ≠ 0 := by nlinarith
  have hc' : c ^ 2 - 1 ≠ 0 := by nlinarith
  have he (i j : Fin 3) := imaginary_entry beta
    ((![a,b,c] : Fin 3 → ℝ) i) ((![a,b,c] : Fin 3 → ℝ) j)
    (by fin_cases i <;> assumption) (by fin_cases j <;> assumption)
  dsimp only
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero,
    affineMirrorGram]
  simp_rw [he]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  field_simp [ha', hb', hc']
  norm_num only [Complex.zero_re] <;> ring

/-- Three distinct heights above one always detect the pole pair, for every
real affine slope. The witness cancels the entire affine background. -/
theorem three_sample_not_posSemidef (beta : ℝ) (height : Fin 3 → ℝ)
    (hheight : ∀ i, 1 < height i) (hinj : Function.Injective height) :
    ¬ (affineMirrorGram beta height).PosSemidef := by
  let a := height 0
  let b := height 1
  let c := height 2
  have ha : 1 < a := hheight 0
  have hb : 1 < b := hheight 1
  have hc : 1 < c := hheight 2
  have hab : a ≠ b := by intro h; have := hinj h; norm_num at this
  have hbc : b ≠ c := by intro h; have := hinj h; norm_num at this
  have hca : c ≠ a := by intro h; have := hinj h; norm_num at this
  have he : height = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  intro h
  have hr := h.re_dotProduct_nonneg
    (![((a * (b - c) : ℝ) : ℂ), ((b * (c - a) : ℝ) : ℂ),
      ((c * (a - b) : ℝ) : ℂ)] : Fin 3 → ℂ)
  change 0 ≤ (star ![((a * (b - c) : ℝ) : ℂ), ((b * (c - a) : ℝ) : ℂ),
    ((c * (a - b) : ℝ) : ℂ)] ⬝ᵥ
      (affineMirrorGram beta ![a, b, c] *ᵥ
        ![((a * (b - c) : ℝ) : ℂ), ((b * (c - a) : ℝ) : ℂ),
          ((c * (a - b) : ℝ) : ℂ)])).re at hr
  rw [cancellation_quadratic beta a b c ha hb hc] at hr
  have hnum : 0 < ((a - b) * (b - c) * (c - a)) ^ 2 := by
    exact sq_pos_of_ne_zero (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc))
      (sub_ne_zero.mpr hca))
  have hden : 0 < (a ^ 2 - 1) * (b ^ 2 - 1) * (c ^ 2 - 1) := by
    have ha' : 0 < a ^ 2 - 1 := by nlinarith
    have hb' : 0 < b ^ 2 - 1 := by nlinarith
    have hc' : 0 < c ^ 2 - 1 := by nlinarith
    exact mul_pos (mul_pos ha' hb') hc'
  have hneg : -2 * ((a - b) * (b - c) * (c - a)) ^ 2 /
      ((a ^ 2 - 1) * (b ^ 2 - 1) * (c ^ 2 - 1)) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hden
  exact (not_le_of_gt hneg) hr

#print axioms two_sample_posSemidef_iff
#print axioms three_sample_not_posSemidef

end D5.S3.Weil.Pick.AffineMirrorSampling
