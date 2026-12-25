/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergZeros
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Zeros. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Modified port of GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/Count.lean
--   PNTPort/Selberg/Weighted.lean
--   PNTPort/Selberg/Sharp1.lean
--   PNTPort/Selberg/Sharp2.lean
--   PNTPort/Selberg/Sharp3.lean
--   PNTPort/Selberg/MeanSquare.lean
--   PNTPort/ZetaZeros/GoodHeight.lean
-- Modified by factoring head count and finite Gaussian mean inputs and adapting coefficient summability.
-- License and notice: docs/reports/third-party/goldbach-lean/.
module

public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergSharp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted excerpts from Steve Hubbard's GoldbachLean, Apache-2.0.
-- Commit 05fe86a4649a4bb2728244a8805ec6bbc822d250. License and notice: docs/reports/third-party/goldbach-lean/.
@[expose] public section

namespace PetojevicTamura.SelbergPort

open Complex Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction Chebyshev

local notation "ζ" => riemannZeta
noncomputable def mz (ρ : ℂ) : ℝ := (analyticOrderNatAt ζ ρ : ℝ)

lemma mz_nonneg (ρ : ℂ) : 0 ≤ mz ρ := by unfold mz; positivity

lemma one_le_log_add_four {r : ℝ} (hr : 0 ≤ r) : 1 ≤ Real.log (r + 4) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

lemma log_ratio_le {T r : ℝ} (hT : 0 < T) (hr : T ≤ r) :
    T * Real.log (r + 4) ≤ r * Real.log (T + 4) := by
  have h1 : Real.log (r + 4) - Real.log (T + 4) ≤ (r - T) / (T + 4) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < (r + 4) / (T + 4) from div_pos (by linarith) (by linarith))
    have e : (r + 4) / (T + 4) - 1 = (r - T) / (T + 4) := by field_simp; ring
    linarith
  have hL := one_le_log_add_four hT.le
  have h2 : T * ((r - T) / (T + 4)) ≤ (r - T) * Real.log (T + 4) := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hT.le]
  nlinarith

private theorem ord_pos {ρ : ℂ} (hρ : ζ ρ = 0) (h1 : ρ ≠ 1) : 1 ≤ analyticOrderNatAt ζ ρ := by
  have hU : AnalyticOnNhd ℂ ζ ({1}ᶜ : Set ℂ) := analyticOn_riemannZeta
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      (1 : ℂ)).isPreconnected
  have h2 : analyticOrderAt ζ 2 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))]
    simp
  have htop : analyticOrderAt ζ ρ ≠ ⊤ :=
    hU.analyticOrderAt_ne_top_of_isPreconnected hconn (x := 2) (y := ρ)
      (by simp) (by simpa using h1) h2
  have h0 : analyticOrderAt ζ ρ ≠ 0 := by
    rw [ne_eq, analyticOrderAt_eq_zero]
    push Not
    exact ⟨analyticOn_riemannZeta ρ (by simpa using h1), hρ⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast]
  rw [← hn] at h0
  exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0)

lemma norm_le_norm_add_one {ρ : ℂ} (h : 0 ≤ ρ.re) : ‖ρ‖ ≤ ‖ρ + 1‖ := by
  have h2 : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

/-- **Coefficient bound** under RH: `‖cf λ ρ‖ ≤ 36 m(ρ) min(λ², ‖ρ‖⁻²)`. -/

lemma norm_bq_le (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {ρ : ℂ}
    (hρ : NZ ρ) : ‖bq η ρ‖ ≤ 6 * mz ρ / ‖ρ‖ := by
  have hr := re_half hRH hρ
  have hn : 1 / 2 ≤ ‖ρ‖ := by rw [← hr]; exact (le_abs_self _).trans (abs_re_le_norm ρ)
  have hp : 0 < ‖ρ‖ := by linarith
  have h1 : ‖ρ‖ ≤ ‖ρ + 1‖ := norm_le_norm_add_one (by rw [hr]; norm_num)
  have hp1 : 0 < ‖ρ + 1‖ := lt_of_lt_of_le hp h1
  have hz : |((η : ℂ) * (ρ + 1)).re| ≤ 3 / 2 := by
    have : ((η : ℂ) * (ρ + 1)).re = η * (3 / 2) := by
      simp only [mul_re, ofReal_re, ofReal_im, add_re, one_re, add_im, one_im, zero_mul,
        sub_zero, hr]
      ring
    rw [this, abs_of_nonneg (by positivity)]; nlinarith
  have hE := norm_exp_sub_one_le_six hz
  have hzn : ‖(η : ℂ) * (ρ + 1)‖ = η * ‖ρ + 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  rw [hzn] at hE
  have hE' : ‖cexp (η * (ρ + 1)) - 1‖ ≤ 6 * (η * ‖ρ + 1‖) := hE.trans (by
    gcongr; exact min_le_left _ _)
  have hη' : η ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hηpos : 0 < Real.exp η - 1 := by linarith
  have hm := mz_nonneg ρ
  unfold bq
  rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hηpos]
  rw [le_div_iff₀ hp]
  have hden : 0 < (Real.exp η - 1) * (‖ρ‖ * ‖ρ + 1‖) := by positivity
  calc (analyticOrderNatAt ζ ρ : ℝ) *
        (‖cexp (η * (ρ + 1)) - 1‖ / ((Real.exp η - 1) * (‖ρ‖ * ‖ρ + 1‖))) * ‖ρ‖
      ≤ (analyticOrderNatAt ζ ρ : ℝ) *
        (6 * (η * ‖ρ + 1‖) / (η * (‖ρ‖ * ‖ρ + 1‖))) * ‖ρ‖ := by
        gcongr
    _ = 6 * mz ρ := by unfold mz; field_simp

noncomputable def bq0 (η : ℝ) (ρ : ℂ) : ℂ :=
  (cexp (η * (ρ + 1)) - 1) / (((Real.exp η - 1 : ℝ) : ℂ) * (ρ * (ρ + 1)))

lemma bq_eq (η : ℝ) (ρ : ℂ) : bq η ρ = (mz ρ : ℂ) * bq0 η ρ := by
  unfold bq bq0 mz; push_cast; ring

lemma mz_ge_one {ρ : ℂ} (hρ : NZ ρ) : 1 ≤ mz ρ := by
  have hk1 : ρ ≠ 1 := by
    intro e; have := hρ.2.2; rw [e, one_re] at this; exact lt_irrefl _ this
  unfold mz; exact_mod_cast ord_pos hρ.1 hk1

lemma norm_bq0_le (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {ρ : ℂ}
    (hρ : NZ ρ) : ‖bq0 η ρ‖ ≤ 6 / ‖ρ‖ := by
  have h := norm_bq_le hRH hη hη1 hρ
  rw [bq_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mz_nonneg ρ)] at h
  have hm := mz_ge_one hρ
  have hp : 0 < ‖ρ‖ := norm_pos_iff.mpr (NZ_ne_zero hρ)
  rw [le_div_iff₀ hp]
  rw [le_div_iff₀ hp] at h
  nlinarith [norm_nonneg (bq0 η ρ)]

private lemma summable_bq (summable_hw_NZs : Summable (fun ρ : NZs => hw ρ.1)) (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Summable (fun ρ : NZs => ‖bq η ρ.1‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => norm_bq_le_hw hRH hη hη1 ρ.2)
    (summable_hw_NZs.mul_left _)

private lemma summable_dW (summable_hw_NZs : Summable (fun ρ : NZs => hw ρ.1)) (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {w₁ w₂ : ℝ}
    (h1 : |w₁| ≤ 1) (h2 : |w₂| ≤ 1) : Summable (fun ρ : NZs => ‖dW η w₁ w₂ ρ.1‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
    ((summable_bq summable_hw_NZs hRH hη hη1).mul_left 4)
  unfold dW
  rw [norm_mul]
  have : ‖cexp (w₁ * ρ.1) - cexp (w₂ * ρ.1)‖ ≤ 4 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_cexp_mul_le hRH ρ.2 h1, norm_cexp_mul_le hRH ρ.2 h2])
  nlinarith [norm_nonneg (bq η ρ.1)]

lemma dW_eq (η w₁ w₂ : ℝ) (ρ : ℂ) :
    dW η w₁ w₂ ρ = (mz ρ : ℂ) * (bq0 η ρ * (cexp (w₁ * ρ) - cexp (w₂ * ρ))) := by
  unfold dW; rw [bq_eq]; ring

lemma norm_c_le (hRH : RiemannHypothesis) {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : δ ≤ 1)
    {w₁ w₂ : ℝ} (h1 : |w₁| ≤ δ) (h2 : |w₂| ≤ δ) {ρ : ℂ} (hρ : NZ ρ) :
    ‖bq0 η ρ * (cexp (w₁ * ρ) - cexp (w₂ * ρ))‖ ≤ 72 * min δ ‖ρ‖⁻¹ := by
  have hr := re_half hRH hρ
  have hp : 0 < ‖ρ‖ := norm_pos_iff.mpr (NZ_ne_zero hρ)
  have hb := norm_bq0_le hRH hη hη1 hρ
  have hone : ∀ w : ℝ, |w| ≤ δ → ‖cexp (w * ρ) - 1‖ ≤ 6 * min (δ * ‖ρ‖) 1 := by
    intro w hw
    have hz : |((w : ℂ) * ρ).re| ≤ 3 / 2 := by
      have : ((w : ℂ) * ρ).re = w / 2 := by simp [hr]; ring
      rw [this, abs_div, abs_two]; linarith
    refine (norm_exp_sub_one_le_six hz).trans ?_
    gcongr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg ρ)
  have hdiff : ‖cexp (w₁ * ρ) - cexp (w₂ * ρ)‖ ≤ 12 * min (δ * ‖ρ‖) 1 := by
    have e : cexp (w₁ * ρ) - cexp (w₂ * ρ) = (cexp (w₁ * ρ) - 1) - (cexp (w₂ * ρ) - 1) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hone w₁ h1, hone w₂ h2]
  rw [norm_mul]
  have hmin : 6 / ‖ρ‖ * (12 * min (δ * ‖ρ‖) 1) = 72 * min δ ‖ρ‖⁻¹ := by
    rcases le_total (δ * ‖ρ‖) 1 with hc | hc
    · have : δ ≤ ‖ρ‖⁻¹ := by rw [← one_div, le_div_iff₀ hp]; linarith
      rw [min_eq_left hc, min_eq_left this]; field_simp; ring
    · have : ‖ρ‖⁻¹ ≤ δ := by
        rw [inv_le_iff_one_le_mul₀ hp]; linarith
      rw [min_eq_right hc, min_eq_right this]; field_simp; norm_num
  rw [← hmin]
  exact mul_le_mul hb hdiff (norm_nonneg _) (by positivity)

lemma integrable_sq_gw {h : ℝ → ℂ} (hc : Continuous h) {M : ℝ} (hM : ∀ u, ‖h u‖ ≤ M) (U : ℝ) :
    Integrable (fun u => ‖h u‖ ^ 2 * gw U u) := by
  refine ((gw_integrable U).const_mul (M ^ 2)).mono'
    ((hc.norm.pow 2).mul (gw_continuous U)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_nonneg U u))]
  have := gw_nonneg U u
  gcongr
  exact hM u

lemma log_div_sq_le {T r : ℝ} (hT : 0 < T) (hr : T ≤ r) :
    Real.log (r + 4) / r ^ 2 ≤ Real.log (T + 4) / T ^ 2 := by
  have hp : 0 < r := lt_of_lt_of_le hT hr
  have hrat := log_ratio_le hT hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hL0 : 0 ≤ Real.log (r + 4) := Real.log_nonneg (by linarith)
  have hLT : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have h1 : T * Real.log (r + 4) * T ≤ r * Real.log (T + 4) * T :=
    mul_le_mul_of_nonneg_right hrat hT.le
  have h2 : r * Real.log (T + 4) * T ≤ r * Real.log (T + 4) * r :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  nlinarith

def ZeroHeadCount := ∃ H : ℝ, 0 ≤ H ∧ ∀ T : ℝ, 6 ≤ T → ∀ S : Finset ℂ,
    (∀ ρ ∈ S, NZ ρ ∧ ‖ρ‖ ≤ T) → ∑ ρ ∈ S, mz ρ ≤ H * T * (Real.log T + 2)

def FiniteZeroMeanBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℂ), (∀ ρ ∈ S, NZ ρ) →
    ∀ (c : ℂ → ℂ) (U : ℝ),
    ∫ u : ℝ, ‖∑ ρ ∈ S, (mz ρ : ℂ) * c ρ * cexp (ρ.im * u * I)‖ ^ 2 * gw U u
      ≤ C * ∑ ρ ∈ S, mz ρ * ‖c ρ‖ ^ 2 * Real.log (‖ρ‖ + 4)

theorem tail_log_sum (head_count : ZeroHeadCount) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 6 ≤ T → ∀ S : Finset ℂ,
    (∀ ρ ∈ S, NZ ρ ∧ T < ‖ρ‖) →
    ∑ ρ ∈ S, mz ρ * Real.log (‖ρ‖ + 4) / ‖ρ‖ ^ 2 ≤ C * (Real.log (T + 4) + 3) ^ 2 / T := by
  obtain ⟨H, hH, hhead⟩ := head_count
  set Φ : ℝ → ℝ := fun T => 10 * H * (Real.log (T + 4) + 3) ^ 2 / T with hΦ
  -- one shell
  have hshell : ∀ T : ℝ, 6 ≤ T → ∀ S : Finset ℂ, (∀ ρ ∈ S, NZ ρ ∧ T < ‖ρ‖ ∧ ‖ρ‖ ≤ 2 * T) →
      ∑ ρ ∈ S, mz ρ * Real.log (‖ρ‖ + 4) / ‖ρ‖ ^ 2 ≤ 2 * H * (Real.log (T + 4) + 3) ^ 2 / T := by
    intro T hT S hS
    have hT0 : 0 < T := by linarith
    set L := Real.log (T + 4)
    have hL1 : 1 ≤ L := one_le_log_add_four hT0.le
    calc ∑ ρ ∈ S, mz ρ * Real.log (‖ρ‖ + 4) / ‖ρ‖ ^ 2
        ≤ ∑ ρ ∈ S, mz ρ * (L / T ^ 2) := by
          refine sum_le_sum fun ρ hρ => ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (log_div_sq_le hT0 (hS ρ hρ).2.1.le) (mz_nonneg ρ)
      _ = (∑ ρ ∈ S, mz ρ) * (L / T ^ 2) := by rw [sum_mul]
      _ ≤ (H * (2 * T) * (Real.log (2 * T) + 2)) * (L / T ^ 2) := by
          gcongr
          exact hhead (2 * T) (by linarith) S fun ρ hρ => ⟨(hS ρ hρ).1, (hS ρ hρ).2.2⟩
      _ ≤ (H * (2 * T) * (L + 3)) * ((L + 3) / T ^ 2) := by
          have h2 : Real.log (2 * T) ≤ L + 1 := by
            rw [Real.log_mul (by norm_num) hT0.ne']
            have h3 : Real.log T ≤ Real.log (T + 4) := Real.log_le_log hT0 (by linarith)
            have h4 : Real.log 2 < 1 := by
              have := Real.log_two_lt_d9; linarith
            linarith
          have h0 : 0 ≤ Real.log (2 * T) + 2 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T by linarith); linarith
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * H * (L + 3) ^ 2 / T := by field_simp
  have hstep : ∀ T : ℝ, 6 ≤ T → 2 * H * (Real.log (T + 4) + 3) ^ 2 / T + Φ (2 * T) ≤ Φ T := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log (T + 4) := one_le_log_add_four hT0.le
    have hL2 : Real.log (2 * T + 4) ≤ Real.log (T + 4) + 1 := by
      have h5 : Real.log (2 * T + 4) ≤ Real.log (2 * (T + 4)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h5
      have h6 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have hl0 : 0 ≤ Real.log (2 * T + 4) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (2 * T + 4) + 3) ^ 2 ≤ 25 / 16 * (Real.log (T + 4) + 3) ^ 2 := by
      have : Real.log (2 * T + 4) + 3 ≤ 5 / 4 * (Real.log (T + 4) + 3) := by linarith
      nlinarith
    have h1 : Φ (2 * T) ≤ 10 * H * (25 / 16 * (Real.log (T + 4) + 3) ^ 2) / (2 * T) := by
      simp only [hΦ]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
    have e : 2 * H * (Real.log (T + 4) + 3) ^ 2 / T +
        10 * H * (25 / 16 * (Real.log (T + 4) + 3) ^ 2) / (2 * T)
        = (157 / 16) * (H * (Real.log (T + 4) + 3) ^ 2) / T := by field_simp; ring
    have hH0 : 0 ≤ H * (Real.log (T + 4) + 3) ^ 2 / T := by positivity
    have e2 : Φ T = 10 * (H * (Real.log (T + 4) + 3) ^ 2) / T := by simp only [hΦ]; ring
    rw [e2]
    have : (157 / 16) * (H * (Real.log (T + 4) + 3) ^ 2) / T ≤
        10 * (H * (Real.log (T + 4) + 3) ^ 2) / T := by
      apply div_le_div_of_nonneg_right _ hT0.le
      have : 0 ≤ H * (Real.log (T + 4) + 3) ^ 2 := by positivity
      linarith
    linarith
  -- induction on the dyadic range
  have hind : ∀ k : ℕ, ∀ T : ℝ, 6 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, NZ ρ ∧ T < ‖ρ‖ ∧ ‖ρ‖ ≤ 2 ^ k * T) →
      ∑ ρ ∈ S, mz ρ * Real.log (‖ρ‖ + 4) / ‖ρ‖ ^ 2 ≤ Φ T := by
    intro k
    induction k with
    | zero =>
      intro T hT S hS
      have : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ρ hρ
        have := hS ρ hρ
        simp at this; linarith [this.2.1, this.2.2]
      rw [this, sum_empty]
      simp only [hΦ]
      have hT0 : 0 < T := by linarith
      have := one_le_log_add_four hT0.le
      positivity
    | succ k ih =>
      intro T hT S hS
      rw [← sum_filter_add_sum_filter_not S (fun ρ => ‖ρ‖ ≤ 2 * T)]
      have h1 := hshell T hT (S.filter (fun ρ => ‖ρ‖ ≤ 2 * T)) fun ρ hρ => by
        rw [mem_filter] at hρ; exact ⟨(hS ρ hρ.1).1, (hS ρ hρ.1).2.1, hρ.2⟩
      have h2 := ih (2 * T) (by linarith) (S.filter (fun ρ => ¬ ‖ρ‖ ≤ 2 * T)) fun ρ hρ => by
        rw [mem_filter] at hρ
        refine ⟨(hS ρ hρ.1).1, lt_of_not_ge hρ.2, ?_⟩
        have := (hS ρ hρ.1).2.2
        rw [pow_succ] at this; linarith
      linarith [hstep T hT]
  refine ⟨10 * H, by positivity, fun T hT S hS => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ ρ ∈ S, ‖ρ‖) / T) (by norm_num : (1 : ℝ) < 2)
  have hT0 : 0 < T := by linarith
  have := hind k T hT S fun ρ hρ => by
    refine ⟨(hS ρ hρ).1, (hS ρ hρ).2, ?_⟩
    have h1 : ‖ρ‖ ≤ ∑ ρ ∈ S, ‖ρ‖ := single_le_sum (fun ρ _ => norm_nonneg ρ) hρ
    rw [div_lt_iff₀ hT0] at hk
    linarith
  simpa [hΦ, mul_div_assoc] using this

private theorem key_sum_two (head_count : ZeroHeadCount) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ S : Finset ℂ,
    (∀ ρ ∈ S, NZ ρ) →
    ∑ ρ ∈ S, mz ρ * min (δ ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4)
      ≤ C * δ * (Real.log (1 / δ) + 3) ^ 2 := by
  obtain ⟨C₃, hC₃, htail⟩ := tail_log_sum head_count
  obtain ⟨H, hH, hhead⟩ := head_count
  refine ⟨12 * H + 4 * C₃, by positivity, fun l hl0 hl1 S hS => ?_⟩
  set T := 6 / l with hT
  have hT6 : 6 ≤ T := by rw [hT, le_div_iff₀ hl0]; linarith
  have hT0 : 0 < T := by linarith
  set A := Real.log (1 / l) + 3 with hA
  have hlA : 0 ≤ Real.log (1 / l) := Real.log_nonneg (by rw [le_div_iff₀ hl0]; linarith)
  set LT := Real.log (T + 4) with hLT
  have hLT1 : 1 ≤ LT := one_le_log_add_four (by linarith)
  have hLTA : LT ≤ A := by
    have : T + 4 ≤ 10 * (1 / l) := by
      rw [hT]; have : 4 ≤ 4 / l := by rw [le_div_iff₀ hl0]; linarith
      have e : 6 / l + 4 / l = 10 * (1 / l) := by ring
      linarith
    have h10 : Real.log 10 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.exp_one_gt_d9
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
      have : (10 : ℝ) < 2.7182818283 ^ 3 := by norm_num
      linarith
    calc LT ≤ Real.log (10 * (1 / l)) := Real.log_le_log (by linarith) this
      _ = Real.log 10 + Real.log (1 / l) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ A := by rw [hA]; linarith
  have hlogT : Real.log T + 2 ≤ 2 * A := by
    have : Real.log T = Real.log 6 + Real.log (1 / l) := by
      rw [hT, div_eq_mul_one_div, Real.log_mul (by norm_num) (by positivity)]
    have h6 : Real.log 6 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h.le 2
      have : (6 : ℝ) < 2.7182818283 ^ 2 := by norm_num
      linarith
    rw [hA]; linarith
  rw [← sum_filter_add_sum_filter_not S (fun ρ => ‖ρ‖ ≤ T)]
  have hhd : ∑ ρ ∈ S.filter (fun ρ => ‖ρ‖ ≤ T),
      mz ρ * min (l ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4) ≤ 12 * H * l * A ^ 2 := by
    calc _ ≤ ∑ ρ ∈ S.filter (fun ρ => ‖ρ‖ ≤ T), mz ρ * (l ^ 2 * LT) := by
          refine sum_le_sum fun ρ hρ => ?_
          rw [mem_filter] at hρ
          have hlog : Real.log (‖ρ‖ + 4) ≤ LT := Real.log_le_log (by positivity) (by linarith)
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (mz_nonneg ρ)
          exact mul_le_mul (min_le_left _ _) hlog
            (Real.log_nonneg (by linarith [norm_nonneg ρ])) (by positivity)
      _ = (∑ ρ ∈ S.filter (fun ρ => ‖ρ‖ ≤ T), mz ρ) * (l ^ 2 * LT) := by rw [sum_mul]
      _ ≤ (H * T * (Real.log T + 2)) * (l ^ 2 * LT) := by
          gcongr
          exact hhead T hT6 _ (fun ρ hρ => by
            rw [mem_filter] at hρ; exact ⟨hS ρ hρ.1, hρ.2⟩)
      _ ≤ (H * T * (2 * A)) * (l ^ 2 * A) := by gcongr
      _ = 12 * H * l * A ^ 2 := by rw [hT]; field_simp; ring
  have htl : ∑ ρ ∈ S.filter (fun ρ => ¬ ‖ρ‖ ≤ T),
      mz ρ * min (l ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4) ≤ 4 * C₃ * l * A ^ 2 := by
    calc _ ≤ ∑ ρ ∈ S.filter (fun ρ => ¬ ‖ρ‖ ≤ T), mz ρ * Real.log (‖ρ‖ + 4) / ‖ρ‖ ^ 2 := by
          refine sum_le_sum fun ρ hρ => ?_
          have hm := mz_nonneg ρ
          have hL := Real.log_nonneg (show (1 : ℝ) ≤ ‖ρ‖ + 4 by linarith [norm_nonneg ρ])
          calc mz ρ * min (l ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4)
              ≤ mz ρ * (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4) := by
                gcongr; exact min_le_right _ _
            _ = _ := by rw [inv_pow]; ring
      _ ≤ C₃ * (LT + 3) ^ 2 / T := htail T hT6 _ fun ρ hρ => by
          rw [mem_filter] at hρ; exact ⟨hS ρ hρ.1, lt_of_not_ge hρ.2⟩
      _ ≤ C₃ * (2 * A) ^ 2 / T := by
          gcongr; linarith
      _ = 4 * C₃ * l * A ^ 2 / 6 := by rw [hT]; field_simp; ring
      _ ≤ 4 * C₃ * l * A ^ 2 := by
          have : 0 ≤ 4 * C₃ * l * A ^ 2 := by positivity
          linarith
  calc _ ≤ 12 * H * l * A ^ 2 + 4 * C₃ * l * A ^ 2 := add_le_add hhd htl
    _ = (12 * H + 4 * C₃) * l * A ^ 2 := by ring

/-- The coefficient estimate at δ = 1 also supplies absolute summability. -/
theorem summableWeights_of_headCount (rh : RiemannHypothesis) (headCount : ZeroHeadCount) :
    Summable (fun ρ : NZs => hw ρ.1) := by
  obtain ⟨C, _, hC⟩ := key_sum_two headCount
  refine summable_of_sum_le (c := 36 * C) (fun ρ => by unfold hw; positivity) ?_
  intro s
  let S := s.map (Function.Embedding.subtype (fun ρ => NZ ρ))
  have hS : ∀ ρ ∈ S, NZ ρ := by
    intro ρ hρ
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hρ
    exact z.2
  have hC' := hC 1 one_pos le_rfl S hS
  simp only [one_pow, div_one, Real.log_one, zero_add] at hC'
  have hterm (ρ : ℂ) (hρ : NZ ρ) :
      hw ρ ≤ 4 * (mz ρ * min 1 (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4)) := by
    have hhalf : 1 / 2 ≤ ‖ρ‖ := by
      rw [← re_half rh hρ]
      exact (le_abs_self _).trans (abs_re_le_norm _)
    have hp : 0 < ‖ρ‖ := by linarith
    have hnorm : ‖ρ‖ ≤ ‖ρ + 1‖ := norm_le_norm_add_one hρ.2.1.le
    have hinv : ‖ρ‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).2 (by linarith)
    have hinv2 : ‖ρ‖⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr hp.le]
    have hmin : ‖ρ‖⁻¹ ^ 2 ≤ 4 * min 1 (‖ρ‖⁻¹ ^ 2) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      exact le_min (by simpa using hinv2) (by nlinarith [sq_nonneg (‖ρ‖⁻¹)])
    have hlog : 1 ≤ Real.log (‖ρ‖ + 4) := one_le_log_add_four (norm_nonneg _)
    calc hw ρ ≤ mz ρ / ‖ρ‖ ^ 2 := by
           unfold hw mz
           rw [norm_mul, pow_two]
           apply div_le_div_of_nonneg_left (by positivity) (mul_pos hp hp)
           exact mul_le_mul_of_nonneg_left hnorm hp.le
      _ = mz ρ * ‖ρ‖⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ mz ρ * (4 * min 1 (‖ρ‖⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmin (mz_nonneg _)
      _ = 4 * (mz ρ * min 1 (‖ρ‖⁻¹ ^ 2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_mul_of_one_le_right (mul_nonneg (mz_nonneg _) (le_min zero_le_one (sq_nonneg _))) hlog
  calc ∑ ρ ∈ s, hw ρ.1 = ∑ ρ ∈ S, hw ρ :=
         (Finset.sum_map s (Function.Embedding.subtype (fun ρ => NZ ρ)) hw).symm
    _ ≤ 4 * ∑ ρ ∈ S, mz ρ * min 1 (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun ρ hρ => hterm ρ (hS ρ hρ))
    _ ≤ 36 * C := by nlinarith only [hC']

theorem zs_mean (d : ℂ → ℂ) (hd : Summable (fun ρ : NZs => ‖d ρ.1‖)) (U B : ℝ)
    (hfin : ∀ s : Finset NZs,
      ∫ u : ℝ, ‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ ^ 2 * gw U u ≤ B) :
    Integrable (fun u => ‖fS d u‖ ^ 2 * gw U u) ∧ ∫ u, ‖fS d u‖ ^ 2 * gw U u ≤ 2 * B := by
  have hcont : Continuous (fS d) := by
    unfold fS
    refine continuous_tsum (fun ρ => by fun_prop) hd (fun ρ u => ?_)
    rw [norm_mul, norm_cexp_im, mul_one]
  have hbd : ∀ u, ‖fS d u‖ ≤ ∑' ρ : NZs, ‖d ρ.1‖ := by
    intro u
    unfold fS
    have hs : Summable (fun ρ : NZs => ‖d ρ.1 * cexp (ρ.1.im * u * I)‖) := by
      simp_rw [norm_mul, norm_cexp_im, mul_one]; exact hd
    refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
    simp_rw [norm_mul, norm_cexp_im, mul_one]
  have hint := integrable_sq_gw hcont hbd U
  refine ⟨hint, ?_⟩
  set cG := ∫ u, gw U u with hcG
  have hcG0 : 0 ≤ cG := integral_nonneg (gw_nonneg U)
  set g : NZs → ℝ := fun ρ => ‖d ρ.1‖ with hg
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ := min 1 (ε / (2 * (cG + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : 2 * δ ^ 2 * cG ≤ ε := by
    have h1 : δ ≤ ε / (2 * (cG + 1)) := min_le_right _ _
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    have h3 : 2 * δ * (cG + 1) ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith
  obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero g)).2 δ hδ0).exists
  have hpt : ∀ u : ℝ, ‖fS d u‖ ^ 2 * gw U u ≤
      2 * (‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ ^ 2 * gw U u) + 2 * δ ^ 2 * gw U u := by
    intro u
    have hsu : Summable (fun ρ : NZs => d ρ.1 * cexp (ρ.1.im * u * I)) := by
      refine Summable.of_norm_bounded hd (fun ρ => ?_)
      rw [norm_mul, norm_cexp_im, mul_one]
    have hsplit := hsu.sum_add_tsum_subtype_compl s
    have htail : ‖∑' ρ : {ρ // ρ ∉ s}, d ρ.1.1 * cexp (ρ.1.1.im * u * I)‖ ≤ δ := by
      have hn : Summable (fun ρ : {ρ // ρ ∉ s} => ‖d ρ.1.1 * cexp (ρ.1.1.im * u * I)‖) := by
        simp_rw [norm_mul, norm_cexp_im, mul_one]; exact hd.subtype _
      refine (norm_tsum_le_tsum_norm hn).trans ?_
      simp_rw [norm_mul, norm_cexp_im, mul_one]
      exact hs.le
    have : ‖fS d u‖ ≤ ‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ + δ := by
      unfold fS; rw [← hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have hgw := gw_nonneg U u
    have h2 : ‖fS d u‖ ^ 2 ≤ 2 * ‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ ^ 2 + 2 * δ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ - δ)]
    nlinarith
  have hint_s : Integrable
      (fun u : ℝ => ‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ ^ 2 * gw U u) :=
    integrable_sq_gw (continuous_finsetSum _ (fun ρ _ => by fun_prop))
      (M := ∑ ρ ∈ s, ‖d ρ.1‖)
      (fun u => (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul, norm_cexp_im, mul_one])) U
  calc ∫ u, ‖fS d u‖ ^ 2 * gw U u
      ≤ ∫ u : ℝ, (2 * (‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ ^ 2 * gw U u)
          + 2 * δ ^ 2 * gw U u) :=
        integral_mono hint ((hint_s.const_mul 2).add ((gw_integrable U).const_mul _)) hpt
    _ = 2 * (∫ u : ℝ, ‖∑ ρ ∈ s, d ρ.1 * cexp (ρ.1.im * u * I)‖ ^ 2 * gw U u) + 2 * δ ^ 2 * cG := by
        rw [integral_add (hint_s.const_mul 2) ((gw_integrable U).const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * B + ε := by have := hfin s; linarith

theorem zeroWindowMean_of_finiteBounds (hRH : RiemannHypothesis)
    (summable_hw_NZs : Summable (fun ρ : NZs => hw ρ.1))
    (head_count : ZeroHeadCount) (zero_mean_value_mult : FiniteZeroMeanBound) : ZeroWindowMeanBound := by
  obtain ⟨Cmv, hCmv, hmv⟩ := zero_mean_value_mult
  obtain ⟨Ck, hCk, hkey⟩ := key_sum_two head_count
  refine ⟨2 * (Cmv * (5184 * Ck)), by positivity, fun δ η hη hη1 hδ0 hδ1 w₁ w₂ h1 h2 U => ?_⟩
  have h1' : |w₁| ≤ 1 := h1.trans hδ1
  have h2' : |w₂| ≤ 1 := h2.trans hδ1
  have := zs_mean (dW η w₁ w₂) (summable_dW summable_hw_NZs hRH hη hη1 h1' h2') U
    (Cmv * (5184 * Ck) * δ * (Real.log (1 / δ) + 3) ^ 2) (fun s => ?_)
  · refine ⟨this.1, this.2.trans_eq (by ring)⟩
  set S := s.map (Function.Embedding.subtype _)
  have hS : ∀ ρ ∈ S, NZ ρ := by
    intro ρ hρ
    obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp hρ
    exact σ.2
  set c : ℂ → ℂ := fun ρ => bq0 η ρ * (cexp (w₁ * ρ) - cexp (w₂ * ρ)) with hc
  have e : ∀ u : ℝ, ∑ ρ ∈ s, dW η w₁ w₂ ρ.1 * cexp (ρ.1.im * u * I)
      = ∑ ρ ∈ S, (mz ρ : ℂ) * c ρ * cexp (ρ.im * u * I) := fun u => by
    rw [Finset.sum_map]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [Function.Embedding.coe_subtype, hc]
    rw [dW_eq]
  simp_rw [e]
  refine (hmv S hS c U).trans ?_
  have hb : ∀ ρ ∈ S, mz ρ * ‖c ρ‖ ^ 2 * Real.log (‖ρ‖ + 4)
      ≤ 5184 * (mz ρ * min (δ ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4)) := by
    intro ρ hρ
    have h := norm_c_le hRH hη hη1 hδ1 h1 h2 (hS ρ hρ)
    have hmin : 0 ≤ min δ ‖ρ‖⁻¹ := le_min hδ0.le (by positivity)
    have hsq : ‖c ρ‖ ^ 2 ≤ (72 * min δ ‖ρ‖⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hmin2 : min δ ‖ρ‖⁻¹ ^ 2 ≤ min (δ ^ 2) (‖ρ‖⁻¹ ^ 2) := by
      apply le_min
      · exact pow_le_pow_left₀ hmin (min_le_left _ _) 2
      · exact pow_le_pow_left₀ hmin (min_le_right _ _) 2
    have hL := one_le_log_add_four (norm_nonneg ρ)
    have hm := mz_nonneg ρ
    calc mz ρ * ‖c ρ‖ ^ 2 * Real.log (‖ρ‖ + 4)
        ≤ mz ρ * (72 * min δ ‖ρ‖⁻¹) ^ 2 * Real.log (‖ρ‖ + 4) := by gcongr
      _ = 5184 * mz ρ * (min δ ‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4) := by ring
      _ ≤ 5184 * mz ρ * min (δ ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4) := by gcongr
      _ = _ := by ring
  calc Cmv * ∑ ρ ∈ S, mz ρ * ‖c ρ‖ ^ 2 * Real.log (‖ρ‖ + 4)
      ≤ Cmv * ∑ ρ ∈ S, 5184 * (mz ρ * min (δ ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hb) hCmv.le
    _ = Cmv * (5184 * ∑ ρ ∈ S, mz ρ * min (δ ^ 2) (‖ρ‖⁻¹ ^ 2) * Real.log (‖ρ‖ + 4)) := by
        rw [← mul_sum]
    _ ≤ Cmv * (5184 * (Ck * δ * (Real.log (1 / δ) + 3) ^ 2)) := by
        gcongr; exact hkey δ hδ0 hδ1 S hS
    _ = Cmv * (5184 * Ck) * δ * (Real.log (1 / δ) + 3) ^ 2 := by ring

end PetojevicTamura.SelbergPort
