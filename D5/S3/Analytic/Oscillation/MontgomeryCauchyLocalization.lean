/- GID: D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/Oscillation/MontgomeryCauchyLocalization
   mirror-E: none(waiver:noncomputational-exterior-energy-estimate)
   anchors: []
   utility: none
   digest: Unit-window counts control the Cauchy energy outside the Montgomery cutoff. -/

import D5.S3.Analytic.Asymptotics.DirichletPolynomialMeanSquare
import D5.S3.Analytic.Oscillation.MontgomeryWindow
import D5.S3.Fourier.Concentration.CauchyPairEnergy
import D5.S3.Weil.ZeroData.CenteredLi.Packet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Localization of the finite Cauchy energy at a positive ordinate cutoff. -/

namespace D5.S3.Analytic.Oscillation.MontgomeryCauchyLocalization

open D5.S3.Fourier.Concentration.CauchyPairEnergy
open D5.S3.Analytic.Oscillation.MontgomeryWindow (montgomery pairCos montgomery_normalization)
open D5.S3.Weil.DirichletPolynomialMeanSquare (phase norm_phase)
open scoped ComplexConjugate

open Finset

private theorem finite_cauchy_tail {J : Type*} (s : Finset J) (bin : J → ℕ)
    (distance weight : J → ℝ) {B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hweight : ∀ j ∈ s, 0 ≤ weight j)
    (hdistance : ∀ j ∈ s, (bin j : ℝ) ≤ distance j)
    (hmass : ∀ k : ℕ, ∑ j ∈ s.filter (fun j => bin j = k), weight j ≤ B) :
    (∑ j ∈ s, weight j / (1 + (d + distance j) ^ 2)) ≤ 4 * B / (1 + d) := by
  let n := s.sup bin + 1
  let q (k : ℕ) : ℝ := (1 + d + k)⁻¹
  have hb : ∀ j ∈ s, bin j ∈ range n :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup hj))
  have hrec (k : ℕ) :
      (1 + (d + k) ^ 2)⁻¹ ≤ 4 * (q k - q (k + 1)) := by
    let v := d + (k : ℝ)
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hl : 0 < 1 + v := by positivity
    have hr : 0 < 2 + v := by positivity
    have ha : 0 < 1 + v ^ 2 := by positivity
    have hq : q k - q (k + 1) = ((1 + v) * (2 + v))⁻¹ := by
      dsimp [q, v]
      push_cast
      have h₁ : 1 + d + (k : ℝ) ≠ 0 := by positivity
      have h₂ : 1 + d + ((k : ℝ) + 1) ≠ 0 := by positivity
      have h₃ : 1 + (d + (k : ℝ)) ≠ 0 := by positivity
      have h₄ : 2 + (d + (k : ℝ)) ≠ 0 := by positivity
      field_simp [h₁, h₂, h₃, h₄]
      ring
    rw [hq]
    change (1 + v ^ 2)⁻¹ ≤ 4 * ((1 + v) * (2 + v))⁻¹
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ ha (mul_pos hl hr)]
    nlinarith [sq_nonneg (v - 1 / 2)]
  calc
    _ = ∑ k ∈ range n, ∑ j ∈ s.filter (fun j => bin j = k),
        weight j / (1 + (d + distance j) ^ 2) :=
      (Finset.sum_fiberwise_of_maps_to hb _).symm
    _ ≤ ∑ k ∈ range n, B / (1 + (d + k) ^ 2) := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ j ∈ s.filter (fun j => bin j = k), weight j / (1 + (d + k) ^ 2) := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hjs, hbin⟩ := mem_filter.mp hj
          have hle : d + (k : ℝ) ≤ d + distance j := by
            rw [← hbin]
            exact add_le_add_right (hdistance j hjs) d
          have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ d + (k : ℝ)) hle 2
          exact div_le_div_of_nonneg_left (hweight j hjs) (by positivity)
            (add_le_add_right hsq 1)
        _ ≤ _ := by
          rw [← sum_div]
          exact div_le_div_of_nonneg_right (hmass k) (by positivity)
    _ ≤ ∑ k ∈ range n, (4 * B) * (q k - q (k + 1)) := by
      apply sum_le_sum
      intro k _
      rw [div_eq_mul_inv, mul_comm (4 : ℝ) B, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrec k) hB
    _ = (4 * B) * (q 0 - q n) := by
      rw [← mul_sum]
      rw [show (∑ k ∈ range n, (q k - q (k + 1))) = q 0 - q n by
        simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (Finset.sum_range_sub q n)]
    _ ≤ _ := by
      have hqn : 0 ≤ q n := by dsimp [q]; positivity
      rw [div_eq_mul_inv]
      have hq0 : q 0 = (1 + d)⁻¹ := by simp [q]
      rw [hq0]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hqn) (by positivity)


open Set MeasureTheory ProbabilityTheory
open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Analytic.Oscillation.GaussianSpectrum
open D5.S3.Weil.ZeroData.CenteredLi.PacketBounds (mem_cut finite_interval_mass_le)

private theorem clipped_bin_mass (S : Spectrum) {A T lo hi : ℝ}
    (hA : 0 ≤ A)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      (S.N (t + 1) : ℝ) - (S.N t : ℝ) ≤ A * Real.log (t + 3))
    (hT : 1 ≤ T) (hlo : lo ≤ T) (hwidth : hi ≤ lo + 1)
    (s : Finset S.index) (hs : ∀ j ∈ s, lo < S.gamma j ∧ S.gamma j ≤ hi) :
    (∑ j ∈ s, (S.mult j : ℝ)) ≤ A * Real.log (T + 3) := by
  let base := max 0 lo
  have hb₀ : 0 ≤ base := le_max_left _ _
  have hbT : base ≤ T := max_le (by linarith) hlo
  have hmass := finite_interval_mass_le S s (a := base) (b := base + 1)
    (by linarith) (fun j hj => by
      obtain ⟨hleft, hright⟩ := hs j hj
      exact ⟨max_lt (S.gamma_pos j) hleft,
        hright.trans (hwidth.trans (add_le_add_left (le_max_right 0 lo) 1))⟩)
  have hlog := Real.log_le_log (show 0 < base + 3 by linarith)
    (show base + 3 ≤ T + 3 by linarith)
  exact hmass.trans ((hcount base hb₀).trans (mul_le_mul_of_nonneg_left hlog hA))

private theorem cauchy_sum_norm_le_from_bins {J : Type*} (s : Finset J)
    (center : J → ℝ) (coeff : J → ℂ) (bin : J → ℕ) (distance weight : J → ℝ)
    {B d t : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hcoeff : ∀ j ∈ s, ‖coeff j‖ ≤ weight j)
    (hdistance : ∀ j ∈ s, (bin j : ℝ) ≤ distance j)
    (hsquare : ∀ j ∈ s, (t - center j) ^ 2 = (d + distance j) ^ 2)
    (hmass : ∀ k : ℕ, ∑ j ∈ s.filter (fun j => bin j = k), weight j ≤ B) :
    ‖∑ j ∈ s, coeff j * (cauchyPDFReal (center j) 1 t : ℂ)‖ ≤
      4 * B / Real.pi / (1 + d) := by
  calc
    _ ≤ ∑ j ∈ s, ‖coeff j * (cauchyPDFReal (center j) 1 t : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, Real.pi⁻¹ * (weight j / (1 + (d + distance j)^2)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cauchyPDF_pos _ one_ne_zero _).le]
      calc
        _ ≤ weight j * cauchyPDFReal (center j) 1 t :=
          mul_le_mul_of_nonneg_right (hcoeff j hj) (cauchyPDF_pos _ one_ne_zero _).le
        _ = _ := by
          simp only [cauchyPDFReal_def, NNReal.coe_one, mul_one, one_pow, hsquare j hj]
          ring
    _ = Real.pi⁻¹ * (∑ j ∈ s, weight j / (1 + (d + distance j)^2)) := by
      rw [Finset.mul_sum]
    _ ≤ Real.pi⁻¹ * (4 * B / (1 + d)) :=
      mul_le_mul_of_nonneg_left
        (finite_cauchy_tail s bin distance weight hB hd
          (fun j hj => (norm_nonneg _).trans (hcoeff j hj)) hdistance hmass)
        (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by ring

private theorem spectrum_cauchy_exterior_norms (S : Spectrum) (hlocal : LocalCount S) :
    ∃ A > (0 : ℝ), ∀ T ≥ 1, ∀ a : S.index → ℂ,
      (∀ j ∈ S.cut T, ‖a j‖ ≤ (S.mult j : ℝ)) →
      ∀ d ≥ 0,
        ‖∑ j ∈ S.cut T, a j * (cauchyPDFReal (S.gamma j) 1 (-d) : ℂ)‖ ≤
            4 * A * Real.log (T + 3) / Real.pi / (1 + d) ∧
        ‖∑ j ∈ S.cut T, a j * (cauchyPDFReal (S.gamma j) 1 (T + d) : ℂ)‖ ≤
            4 * A * Real.log (T + 3) / Real.pi / (1 + d) := by
  obtain ⟨A, hA, hcount⟩ := hlocal
  have hA₀ : 0 < A := by linarith
  refine ⟨A, hA₀, fun T hT a ha d hd => ?_⟩
  let B := A * Real.log (T + 3)
  have hB : 0 ≤ B := mul_nonneg hA₀.le (Real.log_nonneg (by linarith))
  let left (j : S.index) := ⌈S.gamma j⌉₊ - 1
  let right (j : S.index) := ⌊T - S.gamma j⌋₊
  have hleftNonzero (j : S.index) : ⌈S.gamma j⌉₊ ≠ 0 := by
    have := (S.gamma_pos j).trans_le (Nat.le_ceil (S.gamma j))
    exact_mod_cast this.ne'
  have hleft (j : S.index) : (left j : ℝ) < S.gamma j ∧
      S.gamma j ≤ (left j : ℝ) + 1 := by
    have heq : left j + 1 = ⌈S.gamma j⌉₊ :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hleftNonzero j))
    have heq' : (left j : ℝ) + 1 = (⌈S.gamma j⌉₊ : ℝ) := by exact_mod_cast heq
    constructor
    · have h := Nat.ceil_lt_add_one (S.gamma_pos j).le
      linarith
    · simpa only [heq'] using Nat.le_ceil (S.gamma j)
  have hright (j : S.index) (hj : j ∈ S.cut T) :
      (right j : ℝ) ≤ T - S.gamma j ∧ T - S.gamma j < (right j : ℝ) + 1 := by
    have hz : 0 ≤ T - S.gamma j := sub_nonneg.mpr ((mem_cut S T j).mp hj)
    exact ⟨Nat.floor_le hz, Nat.lt_floor_add_one _⟩
  have hscale : 4 * B = 4 * A * Real.log (T + 3) := by dsimp [B]; ring
  rw [← hscale]
  constructor
  · refine cauchy_sum_norm_le_from_bins (S.cut T) S.gamma a left S.gamma
      (fun j => (S.mult j : ℝ)) hB hd ha
      (fun j _ => (hleft j).1.le) (fun j _ => by ring) ?_
    intro k
    let s := (S.cut T).filter (fun j => left j = k)
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj⟩ := hs
      obtain ⟨hjT, hbin⟩ := Finset.mem_filter.mp hj
      have hkT := (hleft j).1.le.trans ((mem_cut S T j).mp hjT)
      rw [hbin] at hkT
      exact clipped_bin_mass S hA₀.le hcount hT hkT (by rfl) s (fun i hi => by
        have hi' := (Finset.mem_filter.mp hi).2
        simpa only [hi'] using hleft i)
    · change (∑ j ∈ s, (S.mult j : ℝ)) ≤ B
      rw [show s = ∅ from Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact hB
  · refine cauchy_sum_norm_le_from_bins (S.cut T) S.gamma a right
      (fun j => T - S.gamma j) (fun j => (S.mult j : ℝ))
      hB hd ha (fun j hj => (hright j hj).1) (fun j _ => by ring) ?_
    intro k
    exact clipped_bin_mass S hA₀.le hcount hT
      (show T - (k : ℝ) - 1 ≤ T by linarith [Nat.cast_nonneg (α := ℝ) k])
      (show T - (k : ℝ) ≤ T - k - 1 + 1 by linarith)
      ((S.cut T).filter (fun j => right j = k)) (fun j hj => by
        obtain ⟨hjT, hbin⟩ := Finset.mem_filter.mp hj
        have h := hright j hjT
        rw [hbin] at h
        constructor <;> linarith [h.1, h.2])




private theorem shifted_inverse_square :
    IntegrableOn (fun d : ℝ => (1 + d)⁻¹ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (∫ d : ℝ in Set.Ioi (0 : ℝ), (1 + d)⁻¹ ^ 2) = 1 := by
  let f (x : ℝ) := x ^ (-2 : ℝ)
  have hpower (x : ℝ) : f x = x⁻¹ ^ 2 := by
    dsimp [f]
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast,
      zpow_neg, zpow_natCast, inv_pow]
  have hpre : (fun d : ℝ => 1 + d) ⁻¹' Ioi 1 = Set.Ioi (0 : ℝ) := by ext d; simp
  have hm := measurePreserving_add_left (volume : Measure ℝ) 1
  have he := (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding
  have hi := (hm.integrableOn_comp_preimage he (f := f) (s := Ioi 1)).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
  rw [hpre] at hi
  have hInt := hm.setIntegral_preimage_emb he f (Ioi 1)
  rw [hpre] at hInt
  simp only [f, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    zero_lt_one] at hInt
  norm_num at hInt
  change IntegrableOn (fun d => f (1 + d)) (Set.Ioi (0 : ℝ)) at hi
  simp_rw [hpower] at hi
  exact ⟨hi, by simpa only [inv_pow] using hInt⟩

private theorem one_sided_energy (f : ℝ → ℝ) (hf : Continuous f)
    {B : ℝ}
    (hf0 : ∀ d, 0 < d → 0 ≤ f d)
    (hbound : ∀ d, 0 < d → f d ≤ B ^ 2 * (1 + d)⁻¹ ^ 2) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) ∧ (∫ d : ℝ in Set.Ioi (0 : ℝ), f d) ≤ B ^ 2 := by
  have hmajor := shifted_inverse_square.1.const_mul (B ^ 2)
  have hi : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    refine hmajor.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with d hd
    simpa only [Real.norm_of_nonneg (hf0 d hd)] using hbound d hd
  have henergy := setIntegral_mono_on hi hmajor measurableSet_Ioi hbound
  rw [integral_const_mul, shifted_inverse_square.2, mul_one] at henergy
  exact ⟨hi, henergy⟩

theorem cauchy_cutoff_exterior_energy (S : Spectrum) (hlocal : LocalCount S) :
    ∃ C > (0 : ℝ), ∀ T ≥ 1, ∀ a : S.index → ℂ,
      (∀ j ∈ S.cut T, ‖a j‖ ≤ (S.mult j : ℝ)) →
      let E (u : ℝ) := ‖∑ j ∈ S.cut T, a j * (cauchyPDFReal (S.gamma j) 1 u : ℂ)‖ ^ 2
      Integrable E ∧
      (∫ u in (Icc 0 T)ᶜ, E u) ≤ C * Real.log (T + 3) ^ 2 := by
  obtain ⟨A, hA, htail⟩ := spectrum_cauchy_exterior_norms S hlocal
  let C := 2 * (4 * A / Real.pi) ^ 2
  refine ⟨C, by dsimp [C]; positivity, fun T hT a ha => ?_⟩
  let P (u : ℝ) := ∑ j ∈ S.cut T, a j * (cauchyPDFReal (S.gamma j) 1 u : ℂ)
  let E (u : ℝ) := ‖P u‖ ^ 2
  let B := 4 * A * Real.log (T + 3) / Real.pi
  change Integrable E ∧ (∫ u in (Icc 0 T)ᶜ, E u) ≤ C * Real.log (T + 3) ^ 2
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (Complex.continuous_ofReal.comp (cauchy_one_continuous _))
  have hE : Continuous E := hP.norm.pow 2
  have hleft := one_sided_energy (fun d => E (-d)) (hE.comp continuous_neg) (B := B)
    (fun d _ => sq_nonneg _) (fun d hd => by
      have H := pow_le_pow_left₀ (norm_nonneg _) (htail T hT a ha d hd.le).1 2
      simpa only [E, P, B, div_eq_mul_inv, mul_pow, mul_assoc] using H)
  have hright := one_sided_energy (fun d => E (T + d))
    (hE.comp (continuous_const.add continuous_id)) (B := B) (fun d _ => sq_nonneg _) (fun d hd => by
      have H := pow_le_pow_left₀ (norm_nonneg _) (htail T hT a ha d hd.le).2 2
      simpa only [E, P, B, div_eq_mul_inv, mul_pow, mul_assoc] using H)
  have hprel : Neg.neg ⁻¹' Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext d; simp
  have hprer : (fun d : ℝ => T + d) ⁻¹' Ioi T = Set.Ioi (0 : ℝ) := by ext d; simp
  have hml := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hmr := measurePreserving_add_left (volume : Measure ℝ) T
  have hel := (Homeomorph.neg ℝ).measurableEmbedding
  have her := (Homeomorph.addLeft T).measurableEmbedding
  have hil := hml.integrableOn_comp_preimage hel (f := E) (s := Set.Iio (0 : ℝ))
  have hir := hmr.integrableOn_comp_preimage her (f := E) (s := Ioi T)
  rw [hprel] at hil
  rw [hprer] at hir
  have hIntL := hml.setIntegral_preimage_emb hel E (Set.Iio (0 : ℝ))
  have hIntR := hmr.setIntegral_preimage_emb her E (Ioi T)
  rw [hprel] at hIntL
  rw [hprer] at hIntR
  have hext : (Icc 0 T)ᶜ = Set.Iio (0 : ℝ) ∪ Ioi T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdis : Disjoint (Iio (0 : ℝ)) (Ioi T) := by
    refine Set.disjoint_left.mpr fun t ht ht' => ?_
    exact (not_lt_of_ge (show 0 ≤ T by linarith)) (ht'.trans ht)
  have hiC : IntegrableOn E (Icc 0 T) := hE.continuousOn.integrableOn_compact isCompact_Icc
  have hiL := hil.mp hleft.1
  have hiR := hir.mp hright.1
  have hiExt : IntegrableOn E (Icc 0 T)ᶜ := by rw [hext]; exact hiL.union hiR
  have hiAll : Integrable E := by
    have hi := hiC.union hiExt
    rwa [Set.union_compl_self, IntegrableOn, Measure.restrict_univ] at hi
  refine ⟨hiAll, ?_⟩
  rw [hext, setIntegral_union hdis measurableSet_Ioi hiL hiR, ← hIntL, ← hIntR]
  calc
    _ ≤ B ^ 2 + B ^ 2 := add_le_add hleft.2 hright.2
    _ = _ := by dsimp [B, C]; ring


/-- The normalized Montgomery sum is the interior Cauchy energy plus a uniformly small exterior term. -/
theorem montgomery_sub_cauchy_cutoff_energy (S : Spectrum) (hlocal : LocalCount S) :
    ∃ C > (0 : ℝ), ∀ T > 1, ∀ y : ℝ,
      let E (u : ℝ) := ‖∑ j ∈ S.cut T,
        ((S.mult j : ℂ) * phase (S.gamma j) y) * (cauchyPDFReal (S.gamma j) 1 u : ℂ)‖ ^ 2
      let X := T * Real.log T / (2 * Real.pi) * montgomery S (y / Real.log T) T -
        (2 * Real.pi) * ∫ u in Icc 0 T, E u
      0 ≤ X ∧ X ≤ C * Real.log (T + 3) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := cauchy_cutoff_exterior_energy S hlocal
  refine ⟨2 * Real.pi * C, by positivity, fun T hT y => ?_⟩
  let a (j : S.index) := (S.mult j : ℂ) * phase (S.gamma j) y
  let E (u : ℝ) := ‖∑ j ∈ S.cut T, a j * (cauchyPDFReal (S.gamma j) 1 u : ℂ)‖ ^ 2
  have ha (j : S.index) (_ : j ∈ S.cut T) : ‖a j‖ ≤ (S.mult j : ℝ) := by
    simp [a, norm_phase]
  obtain ⟨hi, hE⟩ := hbound T hT.le a ha
  change Integrable E at hi
  change (∫ u in (Icc 0 T)ᶜ, E u) ≤ C * Real.log (T + 3) ^ 2 at hE
  have hpair :
      T * Real.log T / (2 * Real.pi) * montgomery S (y / Real.log T) T =
      (2 * Real.pi) * ∫ u, E u := by
    dsimp only [E]
    rw [cauchy_pair_energy, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul,
      ← montgomery_normalization S hT y]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hphase : phase (S.gamma i) y * conj (phase (S.gamma j) y) =
        phase (S.gamma i - S.gamma j) y := by
      unfold phase
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      push_cast
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hre : a i * conj (a j) =
        (((S.mult i : ℝ) * S.mult j : ℝ) : ℂ) * phase (S.gamma i - S.gamma j) y := by
      rw [Complex.ofReal_mul, ← hphase]
      simp only [a, map_mul, Complex.conj_natCast, Complex.ofReal_natCast]
      ring
    rw [hre, Complex.re_ofReal_mul]
    simp only [pairCos, phase]
    rw [show (↑(S.gamma i - S.gamma j : ℝ) : ℂ) * Complex.I * (y : ℂ) =
      ((S.gamma i - S.gamma j) * y : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    ring
  have hdiff :
      T * Real.log T / (2 * Real.pi) * montgomery S (y / Real.log T) T -
        (2 * Real.pi) * ∫ u in Icc 0 T, E u =
      (2 * Real.pi) * ∫ u in (Icc 0 T)ᶜ, E u := by
    rw [hpair, setIntegral_compl measurableSet_Icc hi, mul_sub]
  change _ ≤ T * Real.log T / (2 * Real.pi) * montgomery S (y / Real.log T) T -
        (2 * Real.pi) * ∫ u in Icc 0 T, E u ∧
      T * Real.log T / (2 * Real.pi) * montgomery S (y / Real.log T) T -
        (2 * Real.pi) * ∫ u in Icc 0 T, E u ≤ _
  rw [hdiff]
  constructor
  · exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc.compl (fun _ _ => sq_nonneg _))
  · have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * Real.pi by positivity)
    simpa only [mul_assoc] using h

end D5.S3.Analytic.Oscillation.MontgomeryCauchyLocalization

