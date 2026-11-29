/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SignProjection
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite sign functionals bound the absolute projection constant. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.BasicRadius
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ProjectionConstant
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ProjectionTrace
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignMean
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sign functionals and the absolute projection constant -/

namespace SimpleGraph.LpHullGap

open scoped BigOperators ENNReal

noncomputable section

theorem coordinate_norm_rpow {d : ℕ} {p : ℝ}
    (hp : 0 < p) (x : CoordinateSpace p d) :
    ‖x‖ ^ p = ∑ i, |x i| ^ p := by
  have h : 0 < (ENNReal.ofReal p).toReal := by simpa [hp.le] using hp
  rw [PiLp.norm_eq_sum h]
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

theorem abs_cubeSign (b : Bool) : |cubeSign b| = 1 := by cases b <;> simp [cubeSign]

theorem abs_signDot_le_sum_abs {d : ℕ} (η : Fin d → Bool) (x : Fin d → ℝ) :
    |signDot η x| ≤ ∑ i, |x i| := by
  unfold signDot
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul, abs_cubeSign])

/-- The sign mean on the all-ones vector controls the sign mean on every
vector with fixed sum of absolute values. -/
theorem signMean_ge_uniform_mul_sum_abs {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    signMean (fun _ : Fin d => 1) * (∑ i, |x i|) / (d : ℝ) ≤ signMean x := by
  let L := ∑ i, |x i|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases eq_or_lt_of_le hL with hzero | hpos
  · rw [show (∑ i, |x i|) = 0 from hzero.symm, mul_zero, zero_div]
    exact cubeMean_nonneg fun _ => abs_nonneg _
  let y (i : Fin d) := L⁻¹ * |x i|
  have hy : ∑ i, y i = 1 := by
    simp only [y, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  have h := signMean_simplex_uniform_lower hd y hy
  rw [show signMean y = L⁻¹ * signMean x from
    by rw [signMean_mul, abs_of_nonneg (inv_nonneg.mpr hL), signMean_abs]] at h
  have hh := mul_le_mul_of_nonneg_left h hL
  rw [← mul_assoc _ L⁻¹ _, mul_inv_cancel₀ hpos.ne', one_mul] at hh
  convert hh using 1
  ring

variable {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def rawSign (η : Fin d → Bool) : CoordinateSpace p d →ₗ[ℝ] ℝ where
  toFun x := signDot η x
  map_add' x y := by
    simp only [signDot, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [signDot, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The normalized sign row is contractive on the coordinate space. -/
def signFunctional (hd : 0 < d) (hp : 1 ≤ p) (η : Fin d → Bool) :
    StrongDual ℝ (CoordinateSpace p d) :=
  (((d : ℝ) ^ (1 / p - 1)) • rawSign η).mkContinuous 1 (by
    intro x
    have hp' : 0 < p := by linarith
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnorm : (∑ i, |x i|) ≤ (d : ℝ) ^ (1 - 1 / p) * ‖x‖ := by
      apply (Real.rpow_le_rpow_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity) hp').mp
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hd'.le,
        show (1 - 1 / p) * p = p - 1 by field_simp, coordinate_norm_rpow hp']
      simpa using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (s := (Finset.univ : Finset (Fin d))) (f := fun i => |x i|) hp (fun _ _ => abs_nonneg _)
    change |(d : ℝ) ^ (1 / p - 1) * signDot η x| ≤ 1 * ‖x‖
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hd'.le _), one_mul]
    calc
      _ ≤ (d : ℝ) ^ (1 / p - 1) * ((d : ℝ) ^ (1 - 1 / p) * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((abs_signDot_le_sum_abs η x).trans hnorm)
          (Real.rpow_nonneg hd'.le _)
      _ = ‖x‖ := by
        rw [← mul_assoc, ← Real.rpow_add hd',
          show 1 / p - 1 + (1 - 1 / p) = 0 by ring, Real.rpow_zero, one_mul])

@[simp] theorem signFunctional_apply (hd : 0 < d) (hp : 1 ≤ p)
    (η : Fin d → Bool) (x : CoordinateSpace p d) :
    signFunctional hd hp η x = (d : ℝ) ^ (1 / p - 1) * signDot η x := rfl

theorem norm_signFunctional_le_one (hd : 0 < d) (hp : 1 ≤ p)
    (η : Fin d → Bool) : ‖signFunctional hd hp η‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The dimension-scaled average lower bound for normalized sign rows bounds
the absolute projection constant from below. -/
theorem sign_bound_le_absProjConst (hd : 0 < d) (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (h : ∀ x : CoordinateSpace p d,
      C * ‖x‖ ≤ (d : ℝ) ^ (1 / p) * signMean x) :
    C ≤ absProjConst (CoordinateSpace p d) := by
  apply le_relProjConst (canonicalDualBallEmb (CoordinateSpace p d))
  intro P hP
  let Q := projectionLeftInverse _ P hP
  let N := (2 : ℝ) ^ d
  have hN : 0 < N := by dsimp [N]; positivity
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr : 0 < N * C / d := by positivity
  have hsum (x : CoordinateSpace p d) :
      (N * C / d) * ‖x‖ ≤ ∑ η, ‖signFunctional hd hp η x‖ := by
    have he : (∑ η, ‖signFunctional hd hp η x‖) =
        N * ((d : ℝ) ^ (1 / p) * signMean x) / d := by
      rw [show (d : ℝ) ^ (1 / p) = (d : ℝ) ^ (1 / p - 1) * d by
        rw [Real.rpow_sub_one hd'.ne', div_mul_cancel₀ _ hd'.ne']]
      simp only [signFunctional_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hd'.le _), ← Finset.mul_sum, signMean, N]
      field_simp
    rw [he, div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h x) hN.le) hd'.le
  have ht := finite_dual_trace_bound Subtype.val Subtype.property
    (canonicalDualBallEmb (CoordinateSpace p d)).toLinearMap canonicalDualBallEmb_apply
    Q (projectionLeftInverse_left _ P hP) (signFunctional hd hp)
    (norm_signFunctional_le_one hd hp) hr hsum
  have hdim : Module.finrank ℝ (CoordinateSpace p d) = d := by
    rw [Module.finrank_eq_card_basis (PiLp.basisFun (ENNReal.ofReal p) ℝ (Fin d)), Fintype.card_fin]
  rw [hdim, projectionLeftInverse_norm _ P hP] at ht
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) = N := by simp [N]
  rw [hcard, mul_comm (d : ℝ), div_mul_cancel₀ _ hd'.ne'] at ht
  exact (mul_le_mul_iff_right₀ hN).mp ht

end

end SimpleGraph.LpHullGap
