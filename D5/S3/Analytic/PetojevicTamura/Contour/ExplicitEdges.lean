/- GID: D5/S3/Analytic/PetojevicTamura/Contour/ExplicitEdges
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit Edges. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Adapted from https://github.com/sthubbar/goldbach-lean/blob/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/PNTPort/ExplicitPsi1/Edges.lean
-- Modified imports and supplied the local left-decay and horizontal-height interfaces.
-- License and notice: docs/reports/third-party/goldbach-lean/.
import D5.S3.Analytic.PetojevicTamura.Contour.ExplicitResidues
import D5.S3.Analytic.PetojevicTamura.Contour.PerronRamp
import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergLeftDecay
import D5.S3.Weil.Mertens.Cryptids.DigammaBinet.Foundation

namespace LeanLab.PNTPort.ExplicitPsi1

open Complex Filter Topology Set MeasureTheory
open scoped Real
open PetojevicTamura.SelbergPort
open ConjectureMachines.Semantics.Riemann.DigammaBinet

local notation "ζ" => riemannZeta

lemma norm_mul_add_one_ge (ρ : ℂ) : |ρ.im| ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
  rw [norm_mul]
  have h1 : |ρ.im| ≤ ‖ρ‖ := abs_im_le_norm ρ
  have h2 : |ρ.im| ≤ ‖ρ + 1‖ := by
    have := abs_im_le_norm (ρ + 1); simpa using this
  calc |ρ.im| ^ 2 = |ρ.im| * |ρ.im| := by ring
    _ ≤ ‖ρ‖ * ‖ρ + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

/-- The vertical integral `∫_{-T}^{T} F(σ + it) dt`. -/
noncomputable def VInt (x σ T : ℝ) : ℂ := ∫ t in -T..T, F x ((σ : ℂ) + t * I)

/-- The horizontal integral `∫_{-1/2}^{2} F(σ + iy) dσ`. -/
noncomputable def HInt (x y : ℝ) : ℂ := ∫ σ in (-1 / 2 : ℝ)..2, F x ((σ : ℂ) + y * I)

theorem rect_decomp (x T : ℝ) :
    RectangleIntegral' (F x) ⟨-1 / 2, -T⟩ ⟨2, T⟩ =
      (1 / (2 * π)) * (VInt x 2 T - VInt x (-1 / 2) T) +
        (1 / (2 * π * I)) * (HInt x (-T) - HInt x T) := by
  simp only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul, VInt, HInt]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  rw [div_mul_eq_mul_div, one_mul]
  field_simp
  ring

/-- `X = x² + x^{-1/2}` bounds `x^σ` for `-1/2 ≤ σ ≤ 2`. -/
noncomputable def Xb (x : ℝ) : ℝ := x ^ (2 : ℝ) + x ^ (-1 / 2 : ℝ)

lemma rpow_le_Xb {x σ : ℝ} (hx : 0 < x) (h1 : -1 / 2 ≤ σ) (h2 : σ ≤ 2) : x ^ σ ≤ Xb x := by
  unfold Xb
  have a := Real.rpow_nonneg hx.le (2 : ℝ)
  have b := Real.rpow_nonneg hx.le (-1 / 2 : ℝ)
  rcases le_total 1 x with hx1 | hx1
  · have := Real.rpow_le_rpow_of_exponent_le hx1 h2; linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hx hx1 h1; linarith

lemma Xb_pos {x : ℝ} (hx : 0 < x) : 0 < Xb x := by
  unfold Xb; positivity

/-- `‖F x s‖ = ‖ζ'/ζ(s)‖ x^{Re s}/‖s(s + 1)‖`. -/
lemma norm_F {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖F x s‖ = ‖deriv ζ s / ζ s‖ * (x ^ s.re / ‖s * (s + 1)‖) := by
  simp only [F, norm_mul, norm_neg, norm_div, norm_cpow_eq_rpow_re_of_pos hx]

/-- On a horizontal line at height `y`, `|y| ≥ 1`: `‖F‖ ≤ ‖ζ'/ζ‖ X/y²`. -/
lemma norm_F_horiz_le {x : ℝ} (hx : 0 < x) {σ y : ℝ} (h1 : -1 / 2 ≤ σ) (h2 : σ ≤ 2)
    (hy : 1 ≤ |y|) :
    ‖F x ((σ : ℂ) + y * I)‖ ≤ ‖deriv ζ ((σ : ℂ) + y * I) / ζ ((σ : ℂ) + y * I)‖ * (Xb x / y ^ 2) := by
  rw [norm_F hx]
  have hre : ((σ : ℂ) + y * I).re = σ := by simp
  have hy2 : y ^ 2 ≤ ‖((σ : ℂ) + y * I) * ((σ : ℂ) + y * I + 1)‖ := by
    have := norm_mul_add_one_ge ((σ : ℂ) + y * I)
    simpa [sq_abs] using this
  have hy0 : 0 < y ^ 2 := by
    have : 0 < |y| := by linarith
    rw [← sq_abs]; positivity
  rw [hre]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact div_le_div₀ (Xb_pos hx).le (rpow_le_Xb hx h1 h2) hy0 hy2

/-- The horizontal edges at a good height are `O(log² T · X/T²)`. -/
theorem norm_HInt_le {x : ℝ} (hx : 0 < x) {C T T' y : ℝ} (hT : 5 ≤ T) (hTT : T ≤ T')
    (hy : |y| = T')
    (hb : ∀ σ ∈ Icc (-1 / 2 : ℝ) 2,
      ‖deriv ζ ((σ : ℂ) + y * I) / ζ ((σ : ℂ) + y * I)‖ ≤ C * Real.log T ^ 2) :
    ‖HInt x y‖ ≤ C * Real.log T ^ 2 * (Xb x / T ^ 2) * (5 / 2) := by
  unfold HInt
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -1 / 2) (b := 2) (C := C * Real.log T ^ 2 * (Xb x / T ^ 2))
    (f := fun σ : ℝ => F x ((σ : ℂ) + y * I)) ?_
  · rw [show |(2 : ℝ) - -1 / 2| = 5 / 2 by norm_num] at h
    exact h
  intro σ hσ
  rw [uIoc_of_le (by norm_num)] at hσ
  have hσ' : σ ∈ Icc (-1 / 2 : ℝ) 2 := ⟨hσ.1.le, hσ.2⟩
  have hy1 : 1 ≤ |y| := by rw [hy]; linarith
  refine (norm_F_horiz_le hx hσ'.1 hσ'.2 hy1).trans ?_
  have hX := Xb_pos hx
  have hT0 : 0 < T := by linarith
  have hyT : T ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y, hy]; exact pow_le_pow_left₀ hT0.le hTT 2
  calc ‖deriv ζ ((σ : ℂ) + y * I) / ζ ((σ : ℂ) + y * I)‖ * (Xb x / y ^ 2)
      ≤ C * Real.log T ^ 2 * (Xb x / y ^ 2) := by gcongr; exact hb σ hσ'
    _ ≤ C * Real.log T ^ 2 * (Xb x / T ^ 2) := by
        have : 0 ≤ C * Real.log T ^ 2 := le_trans (norm_nonneg _) (hb σ hσ')
        gcongr

lemma continuous_F_line {x : ℝ} (hx : 0 < x) {σ : ℝ} (h0 : σ ≠ 0) (hm1 : σ ≠ -1) (h1 : σ ≠ 1)
    (hz : ∀ t : ℝ, ζ ((σ : ℂ) + t * I) ≠ 0) : Continuous (fun t : ℝ => F x ((σ : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne : ∀ a : ℝ, σ ≠ a → (σ : ℂ) + t * I ≠ a := by
    intro a ha h; apply ha; have := congr_arg re h; simpa using this
  have hA := analyticAt_F hx (by simpa using hne 0 h0) (by simpa using hne (-1) hm1)
    (by simpa using hne 1 h1) (hz t)
  exact ContinuousAt.comp (g := F x) (f := fun t : ℝ => (σ : ℂ) + t * I) hA.continuousAt
    (by fun_prop)

/-- The exact local Selberg decay gives absolute integrability of the left line. -/
theorem integrable_left {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => F x (((-1 / 2 : ℝ) : ℂ) + t * I)) := by
  obtain ⟨A, hA, h⟩ := leftLineDecay
  have hg : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by norm_num [Module.finrank_self])
  refine (hg.const_mul (x ^ (-1 / 2 : ℝ) * A)).mono'
    (continuous_F_line hx (by norm_num) (by norm_num) (by norm_num)
      leftLine_zeta_ne_zero).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  change ‖F x (sl t)‖ ≤ _
  have hF : F x (sl t) = (x : ℂ) ^ (sl t) * Fg (sl t) := by
    unfold F Fg
    ring
  rw [hF, norm_mul, norm_cpow_eq_rpow_re_of_pos hx,
    show (sl t).re = -1 / 2 by simp [sl]]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (h t) (Real.rpow_nonneg hx.le _)

/-- **The right line** is integrable: `‖F(2 + it)‖ ≤ ‖ζ'(2)/ζ(2)‖ x² (1 + t²)⁻¹`. -/
theorem integrable_right {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => F x (((2 : ℝ) : ℂ) + t * I)) := by
  set D := ‖deriv ζ ((2 : ℝ) : ℂ) / ζ ((2 : ℝ) : ℂ)‖
  have hg : Integrable (fun t : ℝ => D * x ^ (2 : ℝ) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hz : ∀ t : ℝ, ζ (((2 : ℝ) : ℂ) + t * I) ≠ 0 := fun t =>
    riemannZeta_ne_zero_of_one_le_re (by simp)
  refine hg.mono'
    (continuous_F_line hx (by norm_num) (by norm_num) (by norm_num) hz).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_F hx]
  have hre : (((2 : ℝ) : ℂ) + t * I).re = 2 := by simp
  rw [hre]
  have hdl := norm_logDeriv_riemannZeta_le_of_one_lt_re
    (z := (((2 : ℝ) : ℂ) + t * I)) (by rw [hre]; norm_num)
  rw [hre, logDeriv_apply, logDeriv_apply] at hdl
  have hk := ZetaZeros.norm_inv_kernel_le (σ := 2) (by norm_num) t
  rw [norm_div, norm_one] at hk
  have hxp : 0 ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hx.le _
  calc ‖deriv ζ (((2 : ℝ) : ℂ) + t * I) / ζ (((2 : ℝ) : ℂ) + t * I)‖ *
        (x ^ (2 : ℝ) / ‖(((2 : ℝ) : ℂ) + t * I) * (((2 : ℝ) : ℂ) + t * I + 1)‖)
      ≤ D * (x ^ (2 : ℝ) * (1 + t ^ 2)⁻¹) := by
        have hkx : x ^ (2 : ℝ) / ‖(((2 : ℝ) : ℂ) + t * I) * (((2 : ℝ) : ℂ) + t * I + 1)‖ ≤
            x ^ (2 : ℝ) * (1 + t ^ 2)⁻¹ := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hk hxp
        exact mul_le_mul hdl hkx (by positivity) (norm_nonneg _)
    _ = D * x ^ (2 : ℝ) * (1 + t ^ 2)⁻¹ := by ring

/-- **Perron on `Re s = 2`**: `Σ Λ(n) max(0, 1 - n/x) = (1/2π) ∫ F(2 + it) dt`. -/
theorem perron_F {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * ZetaZeros.w1 (n / x) =
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, F x (((2 : ℝ) : ℂ) + t * I) := by
  rw [ZetaZeros.psi1_perron_zeta hx (σ := 2) (by norm_num)]
  congr 2
  funext t
  simp only [F, ZetaZeros.Kσ]
  ring

end LeanLab.PNTPort.ExplicitPsi1
