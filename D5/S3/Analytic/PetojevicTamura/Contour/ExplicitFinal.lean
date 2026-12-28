/- GID: D5/S3/Analytic/PetojevicTamura/Contour/ExplicitFinal
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit Final. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Adapted from https://github.com/sthubbar/goldbach-lean/blob/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/PNTPort/ExplicitPsi1/Final.lean
-- Modified to use the open-strip zero subtype, multiplicities and separately supplied heights and weights.
-- License and notice: docs/reports/third-party/goldbach-lean/.
import D5.S3.Analytic.PetojevicTamura.Contour.ExplicitEdges

namespace LeanLab.PNTPort.ExplicitPsi1

open Complex Filter Topology Set MeasureTheory
open scoped Real
open PetojevicTamura.SelbergPort

local notation "ζ" => riemannZeta

def GoodHorizontalHeights : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ → ℝ, ∀ n : ℕ,
    T n ∈ Icc ((n : ℝ) + 7) ((n : ℝ) + 7 + 1) ∧
    ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T n, -T n} : Set ℝ),
      ζ ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv ζ ((σ : ℂ) + y * I) / ζ ((σ : ℂ) + y * I)‖ ≤ C * Real.log ((n : ℝ) + 7) ^ 2

private theorem nz_of_left_le {s : ℂ} (hz : ζ s = 0) (hs : -1 / 2 ≤ s.re) :
    ζ s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have h1 : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  refine ⟨hz, lt_of_not_ge fun h => ?_, h1⟩
  have hn (n : ℕ) : s ≠ -(n : ℂ) := by
    intro he
    cases n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero] at he
      rw [he, riemannZeta_zero] at hz
      norm_num at hz
    | succ n =>
      have hre := congrArg Complex.re he
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : s ≠ 1 := by intro he; simp [he] at h1
  apply riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simp; linarith)
  rw [riemannZeta_one_sub hn hs1, hz, mul_zero]

/-- The zero term `m(ρ) x^ρ/(ρ(ρ + 1))`. -/
noncomputable def zterm (x : ℝ) (ρ : ℂ) : ℂ :=
  (analyticOrderNatAt ζ ρ : ℂ) * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)))

private theorem summable_zterm (weights : Summable (fun ρ : NZs => hw ρ.1))
    {x : ℝ} (hx : 0 < x) : Summable (fun ρ : NZs => zterm x ρ) := by
  refine Summable.of_norm_bounded (weights.mul_left (Xb x)) fun ρ => ?_
  unfold zterm hw
  rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_natCast]
  calc (analyticOrderNatAt ζ ρ : ℝ) * (x ^ (ρ : ℂ).re / ‖(ρ : ℂ) * (ρ + 1)‖)
      = x ^ (ρ : ℂ).re * ((analyticOrderNatAt ζ ρ : ℝ) / ‖(ρ : ℂ) * (ρ + 1)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_Xb hx (by linarith [ρ.2.2.1])
      (by linarith [ρ.2.2.2])) (by positivity)

lemma log_sq_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ y) (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h3 : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by
    have : y ^ (1 / 2 : ℝ) / (1 / 2) = 2 * y ^ (1 / 2 : ℝ) := by ring
    linarith
  calc Real.log y ^ 2 ≤ (2 * y ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ = 4 * y := by rw [mul_pow, h2]; ring

/-- **The explicit formula for `ψ₁(x)/x`**, exact, with the left line integral kept. -/
theorem explicit_formula_psi1_from_inputs
    (good : GoodHorizontalHeights)
    (weights : Summable (fun ρ : NZs => hw ρ.1))
    {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * ZetaZeros.w1 (n / x) =
      x / 2 - deriv ζ 0 / ζ 0 - ∑' ρ : NZs, zterm x ρ +
        (1 / (2 * π) : ℂ) * ∫ t : ℝ, F x (sl t) := by
  obtain ⟨C, hC, T, hgood⟩ := good
  have hT5 : ∀ n : ℕ, (5 : ℝ) ≤ (n : ℝ) + 7 := by intro n; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hTI : ∀ n : ℕ, T n ∈ Icc (((n : ℝ) + 7)) (((n : ℝ) + 7) + 1) := fun n => (hgood n).1
  have hTge : ∀ n : ℕ, (n : ℝ) ≤ T n := fun n => (by linarith [(hTI n).1])
  have hTpos : ∀ n : ℕ, 0 < T n := fun n => by linarith [(hTI n).1, hT5 n]
  have hTtop : Tendsto T atTop atTop := tendsto_atTop_mono hTge tendsto_natCast_atTop_atTop
  have hTb : ∀ n : ℕ, ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T n, -T n} : Set ℝ),
      ζ ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv ζ ((σ : ℂ) + y * I) / ζ ((σ : ℂ) + y * I)‖ ≤ C * Real.log (((n : ℝ) + 7)) ^ 2 :=
    fun n => (hgood n).2
  -- the border of each rectangle is free of zeros
  have hborder : ∀ n : ℕ, ∀ z ∈ RectangleBorder (⟨-1 / 2, -T n⟩ : ℂ) ⟨2, T n⟩, ζ z ≠ 0 := by
    intro n z hz
    have hzR := rectangleBorder_subset_rectangle _ _ hz
    rw [mem_rect (by norm_num) (hTpos n).le] at hzR
    obtain ⟨⟨hr1, hr2⟩, _, _⟩ := hzR
    have hzz : z = (z.re : ℂ) + (z.im : ℂ) * I := (re_add_im z).symm
    rcases border_cases hz with h | h | h | h
    · rw [hzz, h]; exact (hTb n z.re ⟨hr1, hr2⟩ (-T n) (by simp)).1
    · rw [hzz, h]; exact leftLine_zeta_ne_zero z.im
    · rw [hzz, h]; exact (hTb n z.re ⟨hr1, hr2⟩ (T n) (by simp)).1
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [h]; norm_num)
  have hid : ∀ n : ℕ, (1 / (2 * π) : ℂ) * (VInt x 2 (T n) - VInt x (-1 / 2) (T n)) +
      (1 / (2 * π * I)) * (HInt x (-T n) - HInt x (T n)) =
        x / 2 - deriv ζ 0 / ζ 0 - ∑ ρ ∈ (zeros_rect_finite 2 (T n)).toFinset, zterm x ρ := by
    intro n
    rw [← rect_decomp]
    exact rect_explicit hx (by norm_num) (hTpos n) (hborder n)
  -- the vertical integrals converge
  have hV2 : Tendsto (fun n => VInt x 2 (T n)) atTop
      (𝓝 (∫ t : ℝ, F x (((2 : ℝ) : ℂ) + t * I))) :=
    intervalIntegral_tendsto_integral (integrable_right hx)
      (tendsto_neg_atTop_atBot.comp hTtop) hTtop
  have hVL : Tendsto (fun n => VInt x (-1 / 2) (T n)) atTop
      (𝓝 (∫ t : ℝ, F x (((-1 / 2 : ℝ) : ℂ) + t * I))) :=
    intervalIntegral_tendsto_integral (integrable_left hx)
      (tendsto_neg_atTop_atBot.comp hTtop) hTtop
  -- the horizontal integrals tend to 0
  have hHb : ∀ n : ℕ, ‖HInt x (-T n) - HInt x (T n)‖ ≤ 2 * (10 * C * Xb x / ((n : ℝ) + 7)) := by
    intro n
    have hy5 := hT5 n
    have hlog := log_sq_le (by linarith : (1 : ℝ) ≤ ((n : ℝ) + 7))
    have hX := Xb_pos hx
    have hb : ∀ y ∈ ({T n, -T n} : Set ℝ), ‖HInt x y‖ ≤ 10 * C * Xb x / ((n : ℝ) + 7) := by
      intro y hy
      have hyabs : |y| = T n := by
        rcases hy with rfl | rfl
        · exact abs_of_pos (hTpos n)
        · rw [abs_neg]; exact abs_of_pos (hTpos n)
      refine (norm_HInt_le hx hy5 (hTI n).1 hyabs (fun σ hσ => (hTb n σ hσ y hy).2)).trans ?_
      have hm : 0 < ((n : ℝ) + 7) := by linarith
      rw [le_div_iff₀ hm]
      have e : C * Real.log (((n : ℝ) + 7)) ^ 2 * (Xb x / ((n : ℝ) + 7) ^ 2) * (5 / 2) *
          ((n : ℝ) + 7) = (5 / 2) * C * Xb x * (Real.log (((n : ℝ) + 7)) ^ 2 / ((n : ℝ) + 7)) := by
        field_simp
      rw [e]
      have : Real.log (((n : ℝ) + 7)) ^ 2 / ((n : ℝ) + 7) ≤ 4 := by
        rw [div_le_iff₀ hm]; linarith
      calc (5 / 2) * C * Xb x * (Real.log (((n : ℝ) + 7)) ^ 2 / ((n : ℝ) + 7))
          ≤ (5 / 2) * C * Xb x * 4 := by gcongr
        _ = 10 * C * Xb x := by ring
    calc ‖HInt x (-T n) - HInt x (T n)‖ ≤ ‖HInt x (-T n)‖ + ‖HInt x (T n)‖ := norm_sub_le _ _
      _ ≤ 10 * C * Xb x / ((n : ℝ) + 7) + 10 * C * Xb x / ((n : ℝ) + 7) :=
          add_le_add (hb _ (by simp)) (hb _ (by simp))
      _ = 2 * (10 * C * Xb x / ((n : ℝ) + 7)) := by ring
  have hH : Tendsto (fun n => HInt x (-T n) - HInt x (T n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm hHb
    have hmax : Tendsto (fun n : ℕ => ((n : ℝ) + 7)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := 10 * C * Xb x)).div_atTop hmax
    simpa using this.const_mul 2
  -- the zero sums converge
  classical
  set fs : ℕ → Finset NZs := fun n => (zeros_rect_finite 2 (T n)).toFinset.subtype (fun ρ => ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1)
  have hfs : ∀ n : ℕ, ∑ ρ ∈ (zeros_rect_finite 2 (T n)).toFinset, zterm x ρ =
      ∑ ρ ∈ fs n, zterm x ρ := by
    intro n
    rw [Finset.sum_subtype_of_mem]
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    have := (mem_rect (by norm_num) (hTpos n).le).mp hρ.1
    exact nz_of_left_le hρ.2 this.1.1
  have hfs_top : Tendsto fs atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    set M := ∑ ρ ∈ b, |(ρ : ℂ).im|
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with n hn
    intro ρ hρ
    rw [Finset.mem_subtype, Set.Finite.mem_toFinset]
    have him : |(ρ : ℂ).im| ≤ M :=
      Finset.single_le_sum (f := fun ρ : NZs => |(ρ : ℂ).im|) (fun _ _ => abs_nonneg _) hρ
    refine ⟨(mem_rect (by norm_num) (hTpos n).le).mpr
      ⟨⟨by linarith [ρ.2.2.1], by linarith [ρ.2.2.2]⟩, abs_le.mp ?_⟩, ρ.2.1⟩
    linarith [hTge n]
  have hS : Tendsto (fun n => ∑ ρ ∈ (zeros_rect_finite 2 (T n)).toFinset, zterm x ρ) atTop
      (𝓝 (∑' ρ : NZs, zterm x ρ)) := by
    simp_rw [hfs]
    exact (summable_zterm weights hx).hasSum.comp hfs_top
  -- pass to the limit
  have hlim1 : Tendsto (fun n => (1 / (2 * π) : ℂ) * (VInt x 2 (T n) - VInt x (-1 / 2) (T n)) +
      (1 / (2 * π * I)) * (HInt x (-T n) - HInt x (T n))) atTop
      (𝓝 ((1 / (2 * π) : ℂ) * ((∫ t : ℝ, F x (((2 : ℝ) : ℂ) + t * I)) -
        ∫ t : ℝ, F x (((-1 / 2 : ℝ) : ℂ) + t * I)) + (1 / (2 * π * I)) * 0)) :=
    ((hV2.sub hVL).const_mul _).add (hH.const_mul _)
  have hlim2 : Tendsto (fun n => (1 / (2 * π) : ℂ) * (VInt x 2 (T n) - VInt x (-1 / 2) (T n)) +
      (1 / (2 * π * I)) * (HInt x (-T n) - HInt x (T n))) atTop
      (𝓝 (x / 2 - deriv ζ 0 / ζ 0 - ∑' ρ : NZs, zterm x ρ)) := by
    simp_rw [hid]
    exact tendsto_const_nhds.sub hS
  have heq := tendsto_nhds_unique hlim1 hlim2
  unfold sl
  rw [perron_F hx]
  rw [mul_zero, add_zero] at heq
  linear_combination heq

end LeanLab.PNTPort.ExplicitPsi1
