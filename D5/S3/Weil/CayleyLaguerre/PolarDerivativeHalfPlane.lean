/- GID: D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane
   generality: G
   mirror-B: D5/B/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane
   mirror-E: none(waiver:polynomial-root-location)
   anchors: []
   utility: none
   digest: A closed upper half-plane enclosure of a polar derivative forces polynomial hyperbolicity. -/

import D5.S3.Zeros.Jensen.JensenPolynomialObstruction
import Mathlib.Analysis.RCLike.Lemmas
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane

open Polynomial ComplexConjugate
open D5.S3.Zeros.Jensen.JensenPolynomialObstruction

/-- A real polynomial and an arbitrary real companion, combined at the pole minus i. -/
def polarCompanion (p q : ℝ[X]) : ℂ[X] :=
  p.map (algebraMap ℝ ℂ) - (X + C Complex.I) * q.map (algebraMap ℝ ℂ)

private theorem real_eval_conj (p : ℝ[X]) (z : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (conj z) =
      conj ((p.map (algebraMap ℝ ℂ)).eval z) := by
  simpa only [aeval_def, eval₂_eq_eval_map] using Polynomial.aeval_conj p z

private theorem reflected_distance (z w : ℂ) (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    ‖z - w‖ ≤ ‖conj z - w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg (le_of_lt hz) hw]

private theorem polynomial_reflection_norm (E : ℂ[X])
    (hE : ∀ w : ℂ, E.eval w = 0 → 0 ≤ w.im) (z : ℂ) (hz : 0 < z.im) :
    ‖E.eval z‖ ≤ ‖E.eval (conj z)‖ := by
  have hzero : E ≠ 0 := by
    intro he
    have h := hE (-Complex.I) (by simp [he])
    norm_num at h
  rw [(IsAlgClosed.splits E).eval_eq_prod_roots z,
    (IsAlgClosed.splits E).eval_eq_prod_roots (conj z), norm_mul, norm_mul,
    Multiset.norm_prod_map, Multiset.norm_prod_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Multiset.prod_map_le_prod_map₀
  · intro w _
    exact norm_nonneg _
  · intro w hw
    exact reflected_distance z w hz (hE w ((mem_roots hzero).mp hw))

private theorem reflection_blend_ne_zero (E : ℂ[X])
    (hE : ∀ w : ℂ, E.eval w = 0 → 0 ≤ w.im) (z : ℂ) (hz : 0 < z.im) :
    (1 + Complex.I * z) * E.eval z +
      (1 - Complex.I * z) * conj (E.eval (conj z)) ≠ 0 := by
  have hnonzero : E.eval (conj z) ≠ 0 := by
    intro he
    have h := hE (conj z) he
    simp only [Complex.conj_im] at h
    linarith
  have hnorm := polynomial_reflection_norm E hE z hz
  have haffine : ‖1 + Complex.I * z‖ < ‖1 - Complex.I * z‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    nlinarith
  have hstrict : ‖1 + Complex.I * z‖ * ‖E.eval z‖ <
      ‖1 - Complex.I * z‖ * ‖E.eval (conj z)‖ :=
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right haffine (norm_pos_iff.mpr hnonzero))
  intro he
  have heq := congrArg norm (eq_neg_of_add_eq_zero_left he)
  simp only [norm_neg, norm_mul, Complex.norm_conj] at heq
  linarith

private theorem polar_reflection_identity (p q : ℝ[X]) (z : ℂ) :
    (1 + Complex.I * z) * (polarCompanion p q).eval z +
      (1 - Complex.I * z) * conj ((polarCompanion p q).eval (conj z)) =
        2 * (p.map (algebraMap ℝ ℂ)).eval z := by
  simp only [polarCompanion, eval_sub, eval_mul, eval_C, eval_add, eval_X,
    map_sub, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
    real_eval_conj, starRingEnd_self_apply]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- A closed upper-half-plane enclosure of the polar expression suffices for
hyperbolicity in every degree. Real boundary roots and all multiplicities are
allowed, and the companion q is an arbitrary real polynomial. -/
theorem polar_companion_hyperbolic (p q : ℝ[X])
    (hE : ∀ z : ℂ, (polarCompanion p q).eval z = 0 → 0 ≤ z.im) :
    PolynomialHyperbolic p := by
  have hupper (z : ℂ) (hz : 0 < z.im) :
      (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro he
    apply reflection_blend_ne_zero (polarCompanion p q) hE z hz
    rw [polar_reflection_identity, he, mul_zero]
  intro z hz
  rcases lt_trichotomy 0 z.im with hu | he | hl
  · exact False.elim (hupper z hu hz)
  · exact he.symm
  · apply False.elim
    apply hupper (conj z) (by simp only [Complex.conj_im]; linarith)
    rw [real_eval_conj, hz, map_zero]

#print axioms polar_companion_hyperbolic

end D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane
