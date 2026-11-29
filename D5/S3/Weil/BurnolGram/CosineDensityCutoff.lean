/- GID: D5/S3/Weil/BurnolGram/CosineDensityCutoff
   generality: I
   mirror-B: D5/B/S3/Weil/BurnolGram/CosineDensityCutoff
   mirror-E: none(waiver:analytic-density-cutoff)
   anchors: []
   utility: none
   digest: Exponential density cutoffs control complete multiplicity-weighted cosine squares and transfer nonnegativity to their limits. -/

import OmegaBuild.Commands
import D5.S3.Weil.BurnolGram.FiniteMixedWeilMajorant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp

compile_only_with_mathlib

/-!
# Exponential cutoffs of complete cosine squares

A cosine mixture retains its constant atom while truncating its density.
An exponential moment above the zero strip controls the omitted density,
uniformly at every complex spectral node. Factoring the difference of two
squares then controls the complete multiplicity-weighted series.

The nonnegativity theorem assumes nonnegativity at arbitrarily large integer cutoffs.
It does not construct a positive Gram representation or identify a spectral
multiplier with an averaged compact smooth test.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.BurnolGram.CosineDensityCutoff

open MeasureTheory Filter Set
open D5.S3.Weil.ZeroSum D5.S3.Weil.TestFunctions
open D5.S3.Weil.BurnolGram.FiniteMixedWeilMajorant

/-- The exponential absolute moment of a complex density. -/
def exponentialMass (μ : ℝ → ℂ) (a : ℝ) : ℝ :=
  ∫ t : ℝ, ‖μ t‖ * Real.exp (a * |t|)

/-- A cosine mixture with its constant atom retained separately. -/
def cosineMixture (c : ℂ) (μ : ℝ → ℂ) (z : ℂ) : ℂ :=
  c + ∫ t : ℝ, μ t * Complex.cos ((t : ℂ) * z)

/-- The density is restricted to a compact interval; the atom is unchanged. -/
def cutoffCosineMixture (c : ℂ) (μ : ℝ → ℂ) (L : ℝ) (z : ℂ) : ℂ :=
  c + ∫ t in Icc (-L) L, μ t * Complex.cos ((t : ℂ) * z)

private theorem norm_cos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hp : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp_mul_I]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have hm : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have h := (norm_add_le (Complex.exp (z * Complex.I))
    (Complex.exp (-z * Complex.I))).trans (add_le_add hp hm)
  rw [← Complex.two_cos, norm_mul] at h
  norm_num at h
  linarith

private theorem norm_cos_strip (a t : ℝ) (z : ℂ) (hz : |z.im| ≤ a) :
    ‖Complex.cos ((t : ℂ) * z)‖ ≤ Real.exp (a * |t|) := by
  refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, abs_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hz (abs_nonneg t)

private theorem lower_mass_integrable (μ : ℝ → ℂ) (a b : ℝ)
    (hμ : AEStronglyMeasurable μ) (hb : Integrable (fun t => ‖μ t‖ * Real.exp (b * |t|)))
    (hab : a ≤ b) : Integrable (fun t => ‖μ t‖ * Real.exp (a * |t|)) := by
  refine hb.mono' (hμ.norm.mul (by fun_prop)) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (abs_nonneg t))) (norm_nonneg _)

private theorem mixture_strip_bounds (c : ℂ) (μ : ℝ → ℂ) (a b L : ℝ)
    (hμ : AEStronglyMeasurable μ)
    (hb : Integrable (fun t => ‖μ t‖ * Real.exp (b * |t|)))
    (hab : a ≤ b) (z : ℂ) (hz : |z.im| ≤ a) :
    ‖cosineMixture c μ z‖ ≤ ‖c‖ + exponentialMass μ a ∧
      ‖cutoffCosineMixture c μ L z‖ ≤ ‖c‖ + exponentialMass μ a ∧
      ‖cosineMixture c μ z - cutoffCosineMixture c μ L z‖ ≤
        exponentialMass μ b * Real.exp (-(b - a) * L) := by
  let f : ℝ → ℂ := fun t => μ t * Complex.cos ((t : ℂ) * z)
  have ha := lower_mass_integrable μ a b hμ hb hab
  have hfbound (t : ℝ) : ‖f t‖ ≤ ‖μ t‖ * Real.exp (a * |t|) := by
    rw [f, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_cos_strip a t z hz) (norm_nonneg _)
  have hf : Integrable f := by
    refine ha.mono' (hμ.mul (by fun_prop)) ?_
    exact Filter.Eventually.of_forall hfbound
  have hmass : ∀ t : ℝ, 0 ≤ ‖μ t‖ * Real.exp (a * |t|) := by
    intro t; positivity
  have hfull : ‖∫ t, f t‖ ≤ exponentialMass μ a :=
    norm_integral_le_of_norm_le ha (Filter.Eventually.of_forall hfbound)
  have hcut : ‖∫ t in Icc (-L) L, f t‖ ≤ exponentialMass μ a := by
    refine (norm_integral_le_of_norm_le ha.integrableOn
      (Filter.Eventually.of_forall hfbound)).trans ?_
    exact setIntegral_le_integral ha (Filter.Eventually.of_forall hmass)
  refine ⟨(norm_add_le _ _).trans (add_le_add_left hfull _),
    (norm_add_le _ _).trans (add_le_add_left hcut _), ?_⟩
  change ‖(c + ∫ t, f t) - (c + ∫ t in Icc (-L) L, f t)‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← setIntegral_compl measurableSet_Icc hf]
  have htail : ∀ᵐ t ∂volume.restrict (Icc (-L) L)ᶜ,
      ‖f t‖ ≤ Real.exp (-(b - a) * L) * (‖μ t‖ * Real.exp (b * |t|)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have hLt : L ≤ |t| := by
      by_contra h
      apply ht
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hexp : Real.exp (a * |t|) ≤
        Real.exp (-(b - a) * L) * Real.exp (b * |t|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hLt)]
    calc
      ‖f t‖ ≤ ‖μ t‖ * Real.exp (a * |t|) := hfbound t
      _ ≤ ‖μ t‖ * (Real.exp (-(b - a) * L) * Real.exp (b * |t|)) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = _ := by ring
  calc
    ‖∫ t in (Icc (-L) L)ᶜ, f t‖ ≤
        ∫ t in (Icc (-L) L)ᶜ,
          Real.exp (-(b - a) * L) * (‖μ t‖ * Real.exp (b * |t|)) :=
      norm_integral_le_of_norm_le (hb.const_mul _).integrableOn htail
    _ ≤ ∫ t : ℝ, Real.exp (-(b - a) * L) * (‖μ t‖ * Real.exp (b * |t|)) :=
      setIntegral_le_integral (hb.const_mul _)
        (Filter.Eventually.of_forall fun t => by positivity)
    _ = exponentialMass μ b * Real.exp (-(b - a) * L) := by
      rw [integral_const_mul, exponentialMass]
      ring

private theorem gamma_strip (Z : ZeroData) (n : ℕ) : |(Z.gamma n).im| ≤ (1 / 2 : ℝ) := by
  have h := Zeta23.WeilEF.abs_gammaOf_im_lt
    ⟨(Z.zero_isNontrivial n).2.1, (Z.zero_isNontrivial n).2.2⟩
  rw [D5.S3.Weil.ZetaBridge.ClassicExplicitFormula.gammaOf_eq_spectralParameter] at h
  exact h.le

/-- Both complete squares are absolutely summable, and their difference has
an exponential bound. The entire constant atom cancels from the tail budget. -/
theorem full_cosine_square_cutoff (Z : ZeroData) (seed : WeilTestFunction)
    (c : ℂ) (μ : ℝ → ℂ) (b L : ℝ) (hb : (1 / 2 : ℝ) ≤ b)
    (hμ : AEStronglyMeasurable μ)
    (hint : Integrable (fun t => ‖μ t‖ * Real.exp (b * |t|))) :
    Summable (fun n => mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2) ∧
    Summable (fun n => mixedWeilSummand Z seed seed n * cutoffCosineMixture c μ L (Z.gamma n) ^ 2) ∧
    ‖(∑' n, mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2) -
      (∑' n, mixedWeilSummand Z seed seed n * cutoffCosineMixture c μ L (Z.gamma n) ^ 2)‖ ≤
      2 * (∑' n, ‖mixedWeilSummand Z seed seed n‖) *
        (‖c‖ + exponentialMass μ (1 / 2)) * exponentialMass μ b *
          Real.exp (-(b - 1 / 2) * L) := by
  let A := ‖c‖ + exponentialMass μ (1 / 2)
  let B := exponentialMass μ b * Real.exp (-(b - 1 / 2) * L)
  have hA : 0 ≤ A := add_nonneg (norm_nonneg _) (integral_nonneg fun t => by positivity)
  have hB : 0 ≤ B := mul_nonneg (integral_nonneg fun t => by positivity) (Real.exp_pos _).le
  have hbounds (n : ℕ) := mixture_strip_bounds c μ (1 / 2) b L hμ hint hb
    (Z.gamma n) (gamma_strip Z n)
  have hw := (mixedWeilSummand_summable Z seed seed).norm
  have hs (E : ℕ → ℂ) (hE : ∀ n, ‖E n‖ ≤ A) :
      Summable (fun n => mixedWeilSummand Z seed seed n * E n ^ 2) := by
    apply Summable.of_norm_bounded (hw.mul_right (A ^ 2))
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE n) 2)
      (norm_nonneg _)
  have hfull := hs _ fun n => (hbounds n).1
  have hcut := hs _ fun n => (hbounds n).2.1
  refine ⟨hfull, hcut, ?_⟩
  rw [← hfull.tsum_sub hcut]
  have hpoint (n : ℕ) :
      ‖mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2 -
          mixedWeilSummand Z seed seed n * cutoffCosineMixture c μ L (Z.gamma n) ^ 2‖ ≤
        ‖mixedWeilSummand Z seed seed n‖ * (B * (2 * A)) := by
    rw [← mul_sub, show cosineMixture c μ (Z.gamma n) ^ 2 -
        cutoffCosineMixture c μ L (Z.gamma n) ^ 2 =
        (cosineMixture c μ (Z.gamma n) - cutoffCosineMixture c μ L (Z.gamma n)) *
        (cosineMixture c μ (Z.gamma n) + cutoffCosineMixture c μ L (Z.gamma n)) by ring,
      norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul (hbounds n).2.2 _ (norm_nonneg _) hB
    exact (norm_add_le _ _).trans (by linarith [(hbounds n).1, (hbounds n).2.1])
  have htotal := tsum_of_norm_bounded (hw.hasSum.mul_right (B * (2 * A))) hpoint
  convert htotal using 1 <;> dsimp [A, B] <;> ring

/-- Nonnegative complete cosine squares at arbitrarily large integer density cutoffs
remain nonnegative after the density cutoff is removed. -/
theorem full_cosine_square_nonneg_of_cutoffs (Z : ZeroData) (seed : WeilTestFunction)
    (c : ℂ) (μ : ℝ → ℂ) (b : ℝ) (hb : (1 / 2 : ℝ) < b)
    (hμ : AEStronglyMeasurable μ)
    (hint : Integrable (fun t => ‖μ t‖ * Real.exp (b * |t|)))
    (hpos : ∃ᶠ L : ℕ in atTop, 0 ≤ (∑' n, mixedWeilSummand Z seed seed n *
      cutoffCosineMixture c μ L (Z.gamma n) ^ 2).re) :
    0 ≤ (∑' n, mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2).re := by
  let Q : ℂ := ∑' n, mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2
  let QL : ℕ → ℂ := fun L => ∑' n, mixedWeilSummand Z seed seed n *
    cutoffCosineMixture c μ L (Z.gamma n) ^ 2
  let C : ℝ := 2 * (∑' n, ‖mixedWeilSummand Z seed seed n‖) *
    (‖c‖ + exponentialMass μ (1 / 2)) * exponentialMass μ b
  have hexp : Tendsto (fun L : ℕ => Real.exp (-(b - 1 / 2) * (L : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < b - 1 / 2))
  have herr : Tendsto (fun L : ℕ => ‖Q - QL L‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun L => norm_nonneg _)
      (fun L => (full_cosine_square_cutoff Z seed c μ b L hb.le hμ hint).2.2)
    simpa only [mul_zero] using hexp.const_mul C
  have hQL : Tendsto QL atTop (𝓝 Q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using herr
  exact ge_of_tendsto_of_frequently (Complex.continuous_re.tendsto Q |>.comp hQL) hpos

end D5.S3.Weil.BurnolGram.CosineDensityCutoff
