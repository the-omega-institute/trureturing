/- GID: D5/S3/Analytic/Oscillation/MontgomeryCauchyInterior
   generality: I
   mirror-B: D5/B/S3/Analytic/Oscillation/MontgomeryCauchyInterior
   mirror-E: none(waiver:noncomputational-interior-energy-estimate)
   anchors: []
   utility: none
   digest: The signed Cauchy series and its positive cutoff have close interior energies. -/

import D5.S3.Analytic.Oscillation.MontgomeryCauchyLocalization
import D5.S3.Analytic.Oscillation.GaussianSpectrum
import D5.S3.Weil.ZeroData.CenteredLi.Decomposition
import D5.S3.Weil.ZeroData.ZetaSpectrumLocalCount
import D5.S3.Zeros.GRH
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Signed Cauchy localization on the interior of the Montgomery cutoff. -/

set_option autoImplicit false

namespace D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior

open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Analytic.Oscillation.GaussianSpectrum (LocalCount inverse_square_summable)
open D5.S3.Analytic.Oscillation.MontgomeryCauchyLocalization
  (clipped_bin_mass cauchy_sum_norm_le_from_bins spectrum_cauchy_exterior_norms
    montgomery_sub_cauchy_cutoff_energy)
open D5.S3.Analytic.Oscillation.MontgomeryWindow (montgomery)
open D5.S3.Fourier.Concentration.CauchyPairEnergy (cauchy_one_continuous)
open D5.S3.Weil.ZeroData.CenteredLi.PacketBounds (mem_cut)
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

private theorem cauchy_term_norm (γ t : ℝ) (a : ℂ) :
    ‖a * (cauchyPDFReal γ 1 t : ℂ)‖ = ‖a‖ / (Real.pi * (1 + (t - γ) ^ 2)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cauchyPDF_pos _ one_ne_zero _).le,
    cauchyPDFReal_def]
  simp only [NNReal.coe_one, one_pow, mul_one, div_eq_mul_inv, mul_inv, add_comm]

private theorem cauchy_far_term_norm_le {γ t m : ℝ} {a : ℂ}
    (hγ : 0 < ‖γ‖) (ht : ‖t‖ ≤ ‖γ‖ / 2) (ha : ‖a‖ ≤ m) :
    ‖a * (cauchyPDFReal γ 1 t : ℂ)‖ ≤ (4 / Real.pi) * (m / γ ^ 2) := by
  have hd := (abs_norm_sub_norm_le t γ)
  have hrev : ‖γ‖ - ‖t‖ ≤ |‖t‖ - ‖γ‖| := by
    simpa only [neg_sub] using neg_le_abs (‖t‖ - ‖γ‖)
  have hdist : ‖γ‖ / 2 ≤ ‖t - γ‖ :=
    (show ‖γ‖ / 2 ≤ ‖γ‖ - ‖t‖ by linarith).trans (hrev.trans hd)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖γ‖ / 2) hdist 2
  rw [div_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  norm_num at hsq
  have hγ₂ : 0 < γ ^ 2 := by
    have hne : γ ≠ 0 := by simpa only [norm_pos_iff] using hγ
    positivity
  have hm := (norm_nonneg a).trans ha
  rw [cauchy_term_norm]
  calc
    _ ≤ m / (Real.pi * (1 + (t - γ) ^ 2)) := div_le_div_of_nonneg_right ha (by positivity)
    _ ≤ m / (Real.pi * (γ ^ 2 / 4)) := by
      apply div_le_div_of_nonneg_left hm (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    _ = _ := by field_simp [Real.pi_ne_zero, hγ₂.ne']

private theorem cauchy_window_right_norm_le (S : Spectrum) {A b R t : ℝ}
    (hA : 1 ≤ A)
    (hcount : ∀ u ≥ 0, (S.N (u + 1) : ℝ) - (S.N u : ℝ) ≤ A * Real.log (u + 3))
    (hb : 0 ≤ b) (hbR : b ≤ R) (ht : t ≤ b) (s : Finset S.index)
    (hs : ∀ j ∈ s, b < S.gamma j ∧ S.gamma j ≤ R) (a : S.index → ℂ)
    (ha : ∀ j ∈ s, ‖a j‖ ≤ (S.mult j : ℝ)) :
    ‖∑ j ∈ s, a j * (cauchyPDFReal (S.gamma j) 1 t : ℂ)‖ ≤
      4 * (A * Real.log (R + 3)) / Real.pi / (1 + (b - t)) := by
  classical
  let bin (j : S.index) := ⌈S.gamma j - b⌉₊ - 1
  have hR : 0 ≤ R := hb.trans hbR
  have hbin (j : S.index) (hj : j ∈ s) :
      b + (bin j : ℝ) < S.gamma j ∧ S.gamma j ≤ b + (bin j : ℝ) + 1 := by
    have hg : 0 < S.gamma j - b := sub_pos.mpr (hs j hj).1
    have hceil : ⌈S.gamma j - b⌉₊ ≠ 0 := by
      have := hg.trans_le (Nat.le_ceil (S.gamma j - b))
      exact_mod_cast this.ne'
    have hstep : bin j + 1 = ⌈S.gamma j - b⌉₊ :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hceil)
    have hstep' : (bin j : ℝ) + 1 = (⌈S.gamma j - b⌉₊ : ℝ) := by exact_mod_cast hstep
    constructor
    · linarith [Nat.ceil_lt_add_one hg.le]
    · linarith [Nat.le_ceil (S.gamma j - b)]
  have hB : 0 ≤ A * Real.log (R + 3) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  refine cauchy_sum_norm_le_from_bins s S.gamma a bin (fun j => S.gamma j - b)
    (fun j => (S.mult j : ℝ)) hB (sub_nonneg.mpr ht) ha
    (fun j hj => by linarith [(hbin j hj).1]) (fun j _ => by ring) ?_
  intro k
  let fiber := s.filter (fun j => bin j = k)
  by_cases hf : fiber.Nonempty
  · obtain ⟨j, hj⟩ := hf
    obtain ⟨hjs, heq⟩ := Finset.mem_filter.mp hj
    have hlo := (hbin j hjs).1
    rw [heq] at hlo
    have hbR' : b + (k : ℝ) ≤ R := by linarith [(hs j hjs).2]
    refine clipped_bin_mass S (by linarith) hcount hR hbR' (by rfl) fiber ?_
    intro i hi
    obtain ⟨his, hki⟩ := Finset.mem_filter.mp hi
    simpa only [hki] using hbin i his
  · change (∑ j ∈ fiber, (S.mult j : ℝ)) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.sum_empty]
    exact hB

private theorem interior_energy_compare {P Q : ℝ → ℂ} {T B C : ℝ}
    (hT : 2 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hP : ContinuousOn P (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (hPnorm : ∀ t ∈ Icc 0 T, ‖P t‖ ≤ B * Real.log (T + 3))
    (herror : ∀ t ∈ Icc 0 T, ‖Q t - P t‖ ≤ C * Real.log (T + 3) *
        ((1 + t)⁻¹ + (1 + (T - t))⁻¹)) :
    |(∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2)| ≤
      4 * C * (B + C) * Real.log (T + 3) ^ 3 := by
  let L := Real.log (T + 3)
  let r (t : ℝ) := (1 + t)⁻¹
  let H (t : ℝ) := r t + r (T - t)
  let K := 2 * C * (B + C) * L ^ 2
  have hT0 : 0 ≤ T := by linarith
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : ContinuousOn r (Icc 0 T) := by
    apply (continuous_const.add continuous_id).continuousOn.inv₀
    intro t ht
    change 1 + t ≠ 0
    linarith [ht.1]
  have hrc : ContinuousOn (fun t => r (T - t)) (Icc 0 T) := by
    refine hr.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hH : ContinuousOn H (Icc 0 T) := hr.add hrc
  have hQr := (hQ.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hT0
  have hPr := (hP.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hT0
  have hAbs := ((hQ.norm.pow 2).sub (hP.norm.pow 2)).abs.intervalIntegrable_of_Icc (μ := volume) hT0
  have hKH : IntervalIntegrable (fun t => K * H t) volume 0 T :=
    (continuousOn_const.mul hH).intervalIntegrable_of_Icc hT0
  have hRInt : (∫ t in (0 : ℝ)..T, r t) = Real.log (1 + T) := by
    change (∫ t in (0 : ℝ)..T, (1 + t)⁻¹) = _
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹) 1,
      integral_inv_of_pos (by norm_num : (0 : ℝ) < 1 + 0) (by linarith)]
    simp
  have hHInt : (∫ t in (0 : ℝ)..T, H t) = 2 * Real.log (1 + T) := by
    dsimp only [H]
    rw [intervalIntegral.integral_add (hr.intervalIntegrable_of_Icc (μ := volume) hT0)
      (hrc.intervalIntegrable_of_Icc (μ := volume) hT0), intervalIntegral.integral_comp_sub_left,
      sub_self, sub_zero, hRInt]
    ring
  have hLog : Real.log (1 + T) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hDiff : (∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2 - ‖P t‖ ^ 2) =
      (∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2) := by
    exact intervalIntegral.integral_sub hQr hPr
  rw [← hDiff]
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, |‖Q t‖ ^ 2 - ‖P t‖ ^ 2| :=
      intervalIntegral.abs_integral_le_integral_abs hT0
    _ ≤ ∫ t in (0 : ℝ)..T, K * H t := by
      refine intervalIntegral.integral_mono_on hT0 hAbs hKH ?_
      intro t ht
      have hHt : 0 ≤ H t := by
        dsimp [H, r]
        have ht₀ := ht.1
        have htT := sub_nonneg.mpr ht.2
        positivity
      have hHt₂ : H t ≤ 2 := by
        dsimp [H, r]
        have hl : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [ht.1])
        have hr' : (1 + (T - t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [ht.2])
        linarith
      have hsum : ‖Q t‖ + ‖P t‖ ≤ 2 * (B + C) * L := by
        have hQsplit : ‖Q t‖ ≤ ‖Q t - P t‖ + ‖P t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (Q t - P t) (P t)
        have he := (herror t ht).trans (mul_le_mul_of_nonneg_left hHt₂
          (mul_nonneg hC hL))
        linarith [hPnorm t ht]
      rw [show ‖Q t‖ ^ 2 - ‖P t‖ ^ 2 =
        (‖Q t‖ - ‖P t‖) * (‖Q t‖ + ‖P t‖) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖Q t‖ + ‖P t‖)]
      calc
        _ ≤ (C * L * H t) * (2 * (B + C) * L) :=
          mul_le_mul ((abs_norm_sub_norm_le _ _).trans (herror t ht)) hsum
            (by positivity) (by positivity)
        _ = K * H t := by dsimp [K]; ring
    _ = K * (2 * Real.log (1 + T)) := by
      rw [intervalIntegral.integral_const_mul, hHInt]
    _ ≤ K * (2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLog (by norm_num)) hK
    _ = _ := by dsimp [K, L]; ring

private noncomputable def cauchyTerm (S : Spectrum) (a : S.index → ℂ) (σ : ℝ) (j : S.index) (t : ℝ) : ℂ :=
  a j * (cauchyPDFReal (σ * S.gamma j) 1 t : ℂ)

private theorem term_norm_le {S : Spectrum} {a : S.index → ℂ} {σ : ℝ}
    (hσ : ‖σ‖ = 1) (hcap : ∀ j, ‖a j‖ ≤ (S.mult j : ℝ))
    {U : ℝ} (j : S.index) (t : ℝ) (ht : ‖t‖ ≤ U) :
    ‖cauchyTerm S a σ j t‖ ≤
      (4 * (1 + U ^ 2) / Real.pi) * ((S.mult j : ℝ) / (S.gamma j) ^ 2) := by
  have hg := S.gamma_pos j
  have hσabs : ‖σ * S.gamma j‖ = S.gamma j := by rw [norm_mul, hσ, one_mul, Real.norm_eq_abs, abs_of_pos hg]
  have hM : 0 ≤ (S.mult j : ℝ) := Nat.cast_nonneg _
  by_cases hj : 2 * U ≤ S.gamma j
  · have h := cauchy_far_term_norm_le
      (show 0 < ‖σ * S.gamma j‖ by rwa [hσabs])
      (show ‖t‖ ≤ ‖σ * S.gamma j‖ / 2 by rw [hσabs]; linarith)
      (hcap j)
    have hsquare : (σ * S.gamma j) ^ 2 = (S.gamma j) ^ 2 := by
      have := congrArg (fun x : ℝ => x ^ 2) hσabs
      simpa only [Real.norm_eq_abs, sq_abs] using this
    rw [hsquare] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg U]) Real.pi_pos.le) (by positivity))
  · have hsmall : S.gamma j ≤ 2 * U := le_of_not_ge hj
    have hsquare := pow_le_pow_left₀ hg.le hsmall 2
    unfold cauchyTerm
    rw [cauchy_term_norm]
    calc
      _ ≤ (S.mult j : ℝ) / Real.pi := by
        apply (div_le_div_of_nonneg_right (hcap j) (by positivity)).trans
        exact div_le_div_of_nonneg_left hM Real.pi_pos
          (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sq_nonneg (t - σ * S.gamma j))])
      _ ≤ (4 * (1 + U ^ 2) / (S.gamma j) ^ 2) * ((S.mult j : ℝ) / Real.pi) := by
        apply le_mul_of_one_le_left (by positivity)
        exact (one_le_div (by positivity)).mpr (by nlinarith)
      _ = _ := by ring

private theorem cauchy_term_summable (S : Spectrum) (hN : CountAsymptotic S)
    (a : S.index → ℂ) (hcap : ∀ j, ‖a j‖ ≤ (S.mult j : ℝ))
    {σ : ℝ} (hσ : ‖σ‖ = 1) (t : ℝ) :
    Summable (fun j => ‖cauchyTerm S a σ j t‖) :=
  ((inverse_square_summable S hN).mul_left (4 * (1 + ‖t‖ ^ 2) / Real.pi)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun j => term_norm_le hσ hcap j t le_rfl)

private theorem cauchy_signed_uniform (S : Spectrum) (hN : CountAsymptotic S)
    (a b : S.index → ℂ) (ha : ∀ j, ‖a j‖ ≤ (S.mult j : ℝ))
    (hb : ∀ j, ‖b j‖ ≤ (S.mult j : ℝ)) (U : ℝ) :
    TendstoUniformlyOn
      (fun s : Finset S.index => fun t => ∑ j ∈ s, (cauchyTerm S a 1 j t + cauchyTerm S b (-1) j t))
      (fun t => ∑' j, (cauchyTerm S a 1 j t + cauchyTerm S b (-1) j t))
      atTop (Icc (-U) U) := by
  have hS := (inverse_square_summable S hN).mul_left (4 * (1 + U ^ 2) / Real.pi)
  refine tendstoUniformlyOn_tsum (hS.add hS) ?_
  intro j t ht
  have htU : ‖t‖ ≤ U := by
    rw [Real.norm_eq_abs, abs_le]
    exact ht
  exact (norm_add_le _ _).trans (add_le_add (term_norm_le (by norm_num) ha j t htU)
    (term_norm_le (by norm_num) hb j t htU))

private theorem cauchy_reflect (γ t : ℝ) :
    cauchyPDFReal (-γ) 1 t = cauchyPDFReal γ 1 (-t) := by
  simp only [cauchyPDFReal_def]
  rw [show (t - -γ) ^ 2 = (-t - γ) ^ 2 by ring]

private theorem cauchy_far_sum_norm_le (S : Spectrum) (hN : CountAsymptotic S)
    (a : S.index → ℂ) (ha : ∀ j, ‖a j‖ ≤ (S.mult j : ℝ))
    {σ T t : ℝ} (hσ : ‖σ‖ = 1) (ht : t ∈ Icc 0 T) :
    ‖∑' j : {j : S.index // 2 * T < S.gamma j}, cauchyTerm S a σ j.val t‖ ≤
      (4 / Real.pi) * ∑' j : {j : S.index // 2 * T < S.gamma j},
        (S.mult j.val : ℝ) / (S.gamma j.val) ^ 2 := by
  have hs := (cauchy_term_summable S hN a ha hσ t).subtype
    {j : S.index | 2 * T < S.gamma j}
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← tsum_mul_left]
  refine hs.tsum_le_tsum ?_ (((inverse_square_summable S hN).subtype _).mul_left _)
  intro j
  have hγ := S.gamma_pos j.val
  have hnorm : ‖σ * S.gamma j.val‖ = S.gamma j.val := by
    rw [norm_mul, hσ, one_mul, Real.norm_eq_abs, abs_of_pos hγ]
  have hdist : ‖t‖ ≤ ‖σ * S.gamma j.val‖ / 2 := by
    rw [hnorm, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hj : 2 * T < S.gamma j.val := j.property
    linarith [ht.2]
  have hsq : (σ * S.gamma j.val) ^ 2 = S.gamma j.val ^ 2 := by
    have := congrArg (fun x : ℝ => x ^ 2) hnorm
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have h := cauchy_far_term_norm_le (by rwa [hnorm]) hdist (ha j.val)
  rwa [hsq] at h

private theorem cauchy_split_far (S : Spectrum) (hN : CountAsymptotic S)
    (a : S.index → ℂ) (ha : ∀ j, ‖a j‖ ≤ (S.mult j : ℝ))
    {σ : ℝ} (hσ : ‖σ‖ = 1) (R t : ℝ) :
    (∑' j, cauchyTerm S a σ j t) =
      (∑ j ∈ S.cut R, cauchyTerm S a σ j t) +
      ∑' j : {j : S.index // R < S.gamma j}, cauchyTerm S a σ j.val t := by
  have hs := (cauchy_term_summable S hN a ha hσ t).of_norm
  rw [← hs.sum_add_tsum_subtype_compl (S.cut R)]
  congr 1
  let e := Equiv.subtypeEquivRight (p := fun j : S.index => j ∉ S.cut R)
    (q := fun j => R < S.gamma j) (fun j => by rw [mem_cut, not_le])
  exact e.tsum_eq (fun j => cauchyTerm S a σ j.val t)

private theorem signed_cauchy_remainder_bound (S : Spectrum) (hN : CountAsymptotic S)
    (hlocal : LocalCount S) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, ∀ a b : S.index → ℂ,
      (∀ j, ‖a j‖ ≤ (S.mult j : ℝ)) → (∀ j, ‖b j‖ ≤ (S.mult j : ℝ)) →
      ∀ t ∈ Icc 0 T,
        ‖(∑' j, (cauchyTerm S a 1 j t + cauchyTerm S b (-1) j t)) -
          ∑ j ∈ S.cut T, cauchyTerm S a 1 j t‖ ≤
          C * Real.log (T + 3) * ((1 + t)⁻¹ + (1 + (T - t))⁻¹) := by
  classical
  obtain ⟨A, hA, hcount⟩ := hlocal
  obtain ⟨D, hD, htail⟩ := inverse_square_tail S hN
  refine ⟨8 * A / Real.pi + 16 * D / Real.pi, by positivity, ?_⟩
  intro T hT a b ha hb t ht
  let L := Real.log (T + 3)
  let R := 2 * T
  let H := (1 + t)⁻¹ + (1 + (T - t))⁻¹
  have hT₀ : 0 < T := by linarith
  have hR : T ≤ R := by dsimp [R]; linarith
  have ht₀ := ht.1
  have htT := ht.2
  have hdiff : 0 ≤ T - t := sub_nonneg.mpr htT
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlogR : Real.log (R + 3) ≤ 2 * L := by
    calc
      _ ≤ Real.log ((T + 3)^2) := Real.log_le_log (by dsimp [R]; positivity)
        (by dsimp [R]; nlinarith [sq_nonneg T])
      _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hlogR' : Real.log R ≤ 2 * L :=
    (Real.log_le_log (by dsimp [R]; positivity) (by linarith)).trans hlogR
  have hInv : T⁻¹ ≤ 2 * H := by
    have h₁ : T⁻¹ ≤ 2 * (1 + t)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div]
      exact (div_le_div_iff₀ hT₀ (by positivity)).mpr (by linarith)
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))) (by norm_num))
  have hfar (c : S.index → ℂ) (hc : ∀ j, ‖c j‖ ≤ (S.mult j : ℝ))
      (σ : ℝ) (hσ : ‖σ‖ = 1) :
      ‖∑' j : {j : S.index // R < S.gamma j}, cauchyTerm S c σ j.val t‖ ≤
        (8 * D / Real.pi) * L * H := by
    calc
      _ ≤ (4 / Real.pi) * ∑' j : {j : S.index // R < S.gamma j},
          (S.mult j.val : ℝ) / (S.gamma j.val) ^ 2 :=
        cauchy_far_sum_norm_le S hN c hc hσ ht
      _ ≤ (4 / Real.pi) * (D * Real.log R / R) :=
        mul_le_mul_of_nonneg_left (htail R (by dsimp [R]; linarith)).2 (by positivity)
      _ ≤ (4 / Real.pi) * (D * (2 * L) / R) := by gcongr
      _ = (4 * D / Real.pi) * L * T⁻¹ := by dsimp [R]; field_simp
      _ ≤ (4 * D / Real.pi) * L * (2 * H) := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  have hnearPos :
      ‖∑ j ∈ S.cut R \ S.cut T, cauchyTerm S a 1 j t‖ ≤
        (8 * A / Real.pi) * L * (1 + (T - t))⁻¹ := by
    have h := cauchy_window_right_norm_le S hA hcount hT₀.le hR htT
      (S.cut R \ S.cut T) (fun j hj => by
        simpa only [Finset.mem_sdiff, mem_cut, not_le, and_comm] using hj)
      a (fun j _ => ha j)
    calc
      _ ≤ 4 * (A * Real.log (R + 3)) / Real.pi / (1 + (T - t)) := by
        simpa only [cauchyTerm, one_mul] using h
      _ ≤ 4 * (A * (2 * L)) / Real.pi / (1 + (T - t)) := by gcongr
      _ = _ := by ring
  have hnearNeg :
      ‖∑ j ∈ S.cut R, cauchyTerm S b (-1) j t‖ ≤ (8 * A / Real.pi) * L * (1 + t)⁻¹ := by
    have h := (spectrum_cauchy_exterior_norms S hA hcount R (hT₀.le.trans hR)
      b (fun j _ => hb j) t ht₀).1
    calc
      _ ≤ 4 * (A * Real.log (R + 3)) / Real.pi / (1 + t) := by
        simpa only [cauchyTerm, neg_one_mul, cauchy_reflect, mul_assoc] using h
      _ ≤ 4 * (A * (2 * L)) / Real.pi / (1 + t) := by gcongr
      _ = _ := by ring
  have hdecomp := Finset.sum_sdiff (f := fun j => cauchyTerm S a 1 j t)
    (show S.cut T ⊆ S.cut R from fun j hj =>
      (mem_cut S R j).mpr ((mem_cut S T j).mp hj |>.trans hR))
  have hl := (cauchy_term_summable S hN a ha (show ‖(1 : ℝ)‖ = 1 by norm_num) t).of_norm
  have hr := (cauchy_term_summable S hN b hb (show ‖(-1 : ℝ)‖ = 1 by norm_num) t).of_norm
  rw [hl.tsum_add hr, cauchy_split_far S hN a ha (by norm_num) R t,
    cauchy_split_far S hN b hb (by norm_num) R t, ← hdecomp]
  have hregroup :
      ((∑ j ∈ S.cut R \ S.cut T, cauchyTerm S a 1 j t) +
        (∑ j ∈ S.cut T, cauchyTerm S a 1 j t)) +
        (∑' j : {j : S.index // R < S.gamma j}, cauchyTerm S a 1 j.val t) +
        ((∑ j ∈ S.cut R, cauchyTerm S b (-1) j t) +
          (∑' j : {j : S.index // R < S.gamma j}, cauchyTerm S b (-1) j.val t)) -
        (∑ j ∈ S.cut T, cauchyTerm S a 1 j t) =
      ((∑ j ∈ S.cut R \ S.cut T, cauchyTerm S a 1 j t) +
        (∑' j : {j : S.index // R < S.gamma j}, cauchyTerm S a 1 j.val t)) +
      ((∑ j ∈ S.cut R, cauchyTerm S b (-1) j t) +
        (∑' j : {j : S.index // R < S.gamma j}, cauchyTerm S b (-1) j.val t)) := by abel
  rw [hregroup]
  apply (norm_add_le _ _).trans
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hnearPos (hfar a ha 1 (by norm_num))))
    ((norm_add_le _ _).trans (add_le_add hnearNeg (hfar b hb (-1) (by norm_num))))).trans_eq ?_
  dsimp only [H, L]
  ring

private theorem cauchy_cut_norm_le (S : Spectrum) {A : ℝ} (hA : 1 ≤ A)
    (hcount : ∀ u ≥ 0, (S.N (u + 1) : ℝ) - (S.N u : ℝ) ≤ A * Real.log (u + 3))
    (a : S.index → ℂ) (ha : ∀ j, ‖a j‖ ≤ (S.mult j : ℝ))
    {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖∑ j ∈ S.cut T, cauchyTerm S a 1 j t‖ ≤ (8 * A / Real.pi) * Real.log (T + 3) := by
  classical
  have ht₀ := ht.1
  have htT := ht.2
  have hlog := Real.log_le_log (show 0 < t + 3 by positivity) (show t + 3 ≤ T + 3 by linarith)
  have hcut := Finset.sum_sdiff (f := fun j => cauchyTerm S a 1 j t)
    (show S.cut t ⊆ S.cut T from fun j hj =>
      (mem_cut S T j).mpr ((mem_cut S t j).mp hj |>.trans htT))
  have hleft :
      ‖∑ j ∈ S.cut t, cauchyTerm S a 1 j t‖ ≤ 4 * A * Real.log (T + 3) / Real.pi := by
    have h := (spectrum_cauchy_exterior_norms S hA hcount t ht₀ a
      (fun j _ => ha j) 0 le_rfl).2
    calc
      _ ≤ 4 * A * Real.log (t + 3) / Real.pi := by
        simpa only [cauchyTerm, one_mul, add_zero, div_one] using h
      _ ≤ _ := by gcongr
  have hright :
      ‖∑ j ∈ S.cut T \ S.cut t, cauchyTerm S a 1 j t‖ ≤ 4 * A * Real.log (T + 3) / Real.pi := by
    have h := cauchy_window_right_norm_le S hA hcount ht₀ htT le_rfl (S.cut T \ S.cut t)
      (fun j hj => by simpa only [Finset.mem_sdiff, mem_cut, not_le, and_comm] using hj)
      a (fun j _ => ha j)
    simpa only [cauchyTerm, one_mul, sub_self, add_zero, div_one, mul_assoc] using h
  rw [← hcut]
  exact ((norm_add_le _ _).trans (add_le_add hright hleft)).trans_eq (by ring)

private theorem signed_cauchy_energy_bound (S : Spectrum) (hN : CountAsymptotic S)
    (hlocal : LocalCount S) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, ∀ a b : S.index → ℂ,
      (∀ j, ‖a j‖ ≤ (S.mult j : ℝ)) → (∀ j, ‖b j‖ ≤ (S.mult j : ℝ)) →
      let P (t : ℝ) := ∑ j ∈ S.cut T, cauchyTerm S a 1 j t
      let Q (t : ℝ) := ∑' j, (cauchyTerm S a 1 j t + cauchyTerm S b (-1) j t)
      |(∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2)| ≤
        C * Real.log (T + 3) ^ 3 := by
  obtain ⟨C, hC, hnoise⟩ := signed_cauchy_remainder_bound S hN hlocal
  obtain ⟨A, hA, hcount⟩ := hlocal
  have hA0 : 0 < A := by linarith
  refine ⟨4 * C * (8 * A / Real.pi + C), by positivity, ?_⟩
  intro T hT a b ha hb
  dsimp only
  apply interior_energy_compare hT (by positivity) hC.le
  · apply (Continuous.continuousOn _)
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (Complex.continuous_ofReal.comp (cauchy_one_continuous _))
  · refine ((cauchy_signed_uniform S hN a b ha hb T).continuousOn
        (Frequently.of_forall fun s => ?_)).mono (Icc_subset_Icc_left (by linarith))
    apply continuousOn_finsetSum
    intro j _
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp (cauchy_one_continuous _))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (cauchy_one_continuous _)))).continuousOn
  · exact fun t ht => cauchy_cut_norm_le S hA hcount a ha ht
  · exact hnoise T hT a b ha hb

/-- The signed energy with a positive cutoff, retaining its absolute and locally uniform series. -/
theorem signed_cauchy_cutoff_energy (S : Spectrum) (hN : CountAsymptotic S)
    (hlocal : LocalCount S) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, ∀ a b : S.index → ℂ,
      (∀ j, ‖a j‖ ≤ (S.mult j : ℝ)) → (∀ j, ‖b j‖ ≤ (S.mult j : ℝ)) →
      let f (j : S.index) (t : ℝ) :=
        a j * (cauchyPDFReal (S.gamma j) 1 t : ℂ) +
        b j * (cauchyPDFReal (-S.gamma j) 1 t : ℂ)
      let P (t : ℝ) := ∑ j ∈ S.cut T, a j * (cauchyPDFReal (S.gamma j) 1 t : ℂ)
      let Q (t : ℝ) := ∑' j, f j t
      (∀ t, Summable (fun j => ‖f j t‖)) ∧
      (∀ U : ℝ, TendstoUniformlyOn
        (fun s : Finset S.index => fun t => ∑ j ∈ s, f j t) Q atTop (Icc (-U) U)) ∧
      |(∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2)| ≤
        C * Real.log (T + 3) ^ 3 := by
  obtain ⟨C, hC, henergy⟩ := signed_cauchy_energy_bound S hN hlocal
  refine ⟨C, hC, ?_⟩
  intro T hT a b ha hb
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hp := cauchy_term_summable S hN a ha (σ := 1) (by norm_num) t
    have hn := cauchy_term_summable S hN b hb (σ := -1) (by norm_num) t
    apply (hp.add hn).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    simpa only [cauchyTerm, one_mul, neg_one_mul, Pi.add_apply] using
      norm_add_le (cauchyTerm S a 1 j t) (cauchyTerm S b (-1) j t)
  · intro U
    simpa only [cauchyTerm, one_mul, neg_one_mul] using cauchy_signed_uniform S hN a b ha hb U
  · simpa only [cauchyTerm, one_mul, neg_one_mul] using henergy T hT a b ha hb

open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open D5.S3.Weil.ZeroData.CenteredLi (positiveZeroEquiv)
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula (multiplicity_eq_zeroMult)
open D5.S3.Weil.DirichletPolynomialMeanSquare (phase norm_phase)

private noncomputable def zetaCoeff (rh : RiemannHypothesis) (y σ : ℝ)
    (j : (zetaSpectrum rh).index) : ℂ :=
  ((zetaSpectrum rh).mult j : ℂ) * phase (σ * (zetaSpectrum rh).gamma j) y

private theorem zetaCoeff_cap (rh : RiemannHypothesis) (y σ : ℝ)
    (j : (zetaSpectrum rh).index) :
    ‖zetaCoeff rh y σ j‖ ≤ ((zetaSpectrum rh).mult j : ℝ) := by
  simp [zetaCoeff, norm_phase]

set_option maxHeartbeats 800000 in
private theorem actual_signed_sum_eq (rh : RiemannHypothesis) (y t : ℝ) :
    (∑' n : ℕ,
      (zetaZeroData.multiplicity n : ℂ) * phase (zetaZeroData.zero n).im y *
        (cauchyPDFReal (zetaZeroData.zero n).im 1 t : ℂ)) =
      ∑' j, (cauchyTerm (zetaSpectrum rh) (zetaCoeff rh y 1) 1 j t +
        cauchyTerm (zetaSpectrum rh) (zetaCoeff rh y (-1)) (-1) j t) := by
  classical
  let S := zetaSpectrum rh
  let Z := zetaZeroData
  let P := {n : ℕ | 0 < (Z.zero n).im}
  let f (n : ℕ) : ℂ :=
    (Z.multiplicity n : ℂ) * phase (Z.zero n).im y *
      (cauchyPDFReal (Z.zero n).im 1 t : ℂ)
  let ePos : S.index ≃ P := (positiveZeroEquiv Z).symm
  let eNeg : P ≃ (Pᶜ : Set ℕ) := Equiv.subtypeEquiv Z.conjugation (by
    intro n
    have him : (Z.zero n).im ≠ 0 :=
      D5.S3.Weil.ZetaBridge.AlternatingZetaContinuation.ZeroData.im_ne_zero Z n (Z.zero_isNontrivial n)
    change 0 < (Z.zero n).im ↔ ¬ 0 < (Z.zero (Z.conjugation n)).im
    rw [Z.zero_conjugation, Complex.conj_im]
    constructor <;> intro h
    · linarith
    · exact lt_of_le_of_ne (by linarith) (Ne.symm him))
  let e : (S.index ⊕ S.index) ≃ ℕ :=
    (Equiv.sumCongr ePos (ePos.trans eNeg)).trans (Equiv.Set.sumCompl P)
  have hpos (i : P) :
      cauchyTerm S (zetaCoeff rh y 1) 1 ((positiveZeroEquiv Z) i) t = f i.val := by
    change (Zeta23.zeroMult (Z.zero i.val) : ℂ) * phase (1 * (Z.zero i.val).im) y *
        (cauchyPDFReal (1 * (Z.zero i.val).im) 1 t : ℂ) = _
    rw [← multiplicity_eq_zeroMult]
    simp [f]
  have hneg (i : P) :
      cauchyTerm S (zetaCoeff rh y (-1)) (-1) ((positiveZeroEquiv Z) i) t =
        f (Z.conjugation i.val) := by
    change (Zeta23.zeroMult (Z.zero i.val) : ℂ) * phase (-1 * (Z.zero i.val).im) y *
        (cauchyPDFReal (-1 * (Z.zero i.val).im) 1 t : ℂ) = _
    rw [← multiplicity_eq_zeroMult]
    simp [f, Z.multiplicity_conjugation, Z.zero_conjugation, Complex.conj_im]
  have hp (j : S.index) : f (e (.inl j)) = cauchyTerm S (zetaCoeff rh y 1) 1 j t := by
    have h := (hpos (ePos j)).symm
    change f (ePos j).val = _
    rwa [show positiveZeroEquiv Z (ePos j) = j from (positiveZeroEquiv Z).apply_symm_apply j] at h
  have hn (j : S.index) : f (e (.inr j)) = cauchyTerm S (zetaCoeff rh y (-1)) (-1) j t := by
    have h := (hneg (ePos j)).symm
    change f (Z.conjugation (ePos j).val) = _
    rwa [show positiveZeroEquiv Z (ePos j) = j from (positiveZeroEquiv Z).apply_symm_apply j] at h
  have hsPos := (cauchy_term_summable S (zetaSpectrum_countAsymptotic rh)
    (zetaCoeff rh y 1) (zetaCoeff_cap rh y 1) (σ := 1) (by norm_num) t).of_norm
  have hsNeg := (cauchy_term_summable S (zetaSpectrum_countAsymptotic rh)
    (zetaCoeff rh y (-1)) (zetaCoeff_cap rh y (-1)) (σ := -1) (by norm_num) t).of_norm
  change (∑' n, f n) = _
  rw [← e.tsum_eq f, hsPos.tsum_add hsNeg]
  have hEq : f ∘ e =
      Sum.elim (fun j => cauchyTerm S (zetaCoeff rh y 1) 1 j t)
        (fun j => cauchyTerm S (zetaCoeff rh y (-1)) (-1) j t) := by
    funext j
    cases j with
    | inl j => exact hp j
    | inr j => exact hn j
  change (∑' k, (f ∘ e) k) = _
  rw [hEq, hsPos.tsum_sum hsNeg]
  rfl

open D5.S3.Weil.ZeroData.ZetaSpectrumLocalCount (zetaSpectrum_localCount)

/-- The finite positive zeta cutoff and the actual signed zeta sum on the critical line. -/
private theorem actual_signed_cauchy_cutoff_energy :
    let S := zetaSpectrum riemannHypothesis
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, ∀ y : ℝ,
      let P (t : ℝ) := ∑ j ∈ S.cut T,
        (S.mult j : ℂ) * phase (S.gamma j) y * (cauchyPDFReal (S.gamma j) 1 t : ℂ)
      let Q (t : ℝ) := ∑' n : ℕ,
        (zetaZeroData.multiplicity n : ℂ) * phase (zetaZeroData.zero n).im y *
          (cauchyPDFReal (zetaZeroData.zero n).im 1 t : ℂ)
      |(∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2)| ≤
        C * Real.log (T + 3) ^ 3 := by
  let rh := riemannHypothesis
  obtain ⟨C, hC, henergy⟩ := signed_cauchy_cutoff_energy (zetaSpectrum rh)
    (zetaSpectrum_countAsymptotic rh) (zetaSpectrum_localCount rh)
  refine ⟨C, hC, ?_⟩
  intro T hT y
  dsimp only
  simp_rw [actual_signed_sum_eq rh y]
  simpa only [zetaCoeff, cauchyTerm, one_mul, neg_one_mul] using
    (henergy T hT (zetaCoeff rh y 1) (zetaCoeff rh y (-1))
      (zetaCoeff_cap rh y 1) (zetaCoeff_cap rh y (-1))).2.2

private theorem montgomery_zero_term_eq_cauchy (x t : ℝ) (hx : 0 < x) (n : ℕ) :
    let ρ := zetaZeroData.zero n
    let δ := ρ.re - 1 / 2
    (zetaZeroData.multiplicity n : ℂ) *
        (2 * (x : ℂ) ^ ((δ : ℂ) + ρ.im * Complex.I) /
          (1 + ((t - ρ.im : ℝ) + (δ : ℂ) * Complex.I) ^ 2)) =
      (2 * (Real.pi : ℂ)) *
        ((zetaZeroData.multiplicity n : ℂ) * phase ρ.im (Real.log x) *
          (cauchyPDFReal ρ.im 1 t : ℂ)) := by
  dsimp only
  let ρ := zetaZeroData.zero n
  have hline : ρ.re = 1 / 2 :=
    Zeta23.RH_implies_on_line riemannHypothesis
      ((D5.S3.Weil.ZetaBridge.ClassicExplicitFormula.zeroEquiv zetaZeroData n).property)
  change _ * (2 * (x : ℂ) ^ (((ρ.re - 1 / 2 : ℝ) : ℂ) + ρ.im * Complex.I) /
    (1 + ((t - ρ.im : ℝ) + ((ρ.re - 1 / 2 : ℝ) : ℂ) * Complex.I) ^ 2)) = _
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [hline, sub_self, Complex.ofReal_zero, zero_add, zero_mul, add_zero,
    Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le,
    phase, cauchyPDFReal_def]
  simp only [NNReal.coe_one, one_pow, mul_one]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (Real.log x : ℂ) * (ρ.im * Complex.I) = ρ.im * Complex.I * Real.log x by ring]
  field_simp [hπ]
  dsimp only [ρ]
  ring_nf

/-- The critical-line form of Montgomery localization with the full zero sum of Lemma 4. -/
theorem actual_montgomery_full_zero_energy :
    let S := zetaSpectrum riemannHypothesis
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, ∀ x ≥ (1 : ℝ),
      let Q (t : ℝ) := ∑' n : ℕ,
        let ρ := zetaZeroData.zero n
        let δ := ρ.re - 1 / 2
        (zetaZeroData.multiplicity n : ℂ) *
          (2 * (x : ℂ) ^ ((δ : ℂ) + ρ.im * Complex.I) /
            (1 + ((t - ρ.im : ℝ) + (δ : ℂ) * Complex.I) ^ 2))
      |T * Real.log T / (2 * Real.pi) *
          montgomery S (Real.log x / Real.log T) T -
        (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2)| ≤
          C * Real.log (T + 3) ^ 3 := by
  let S := zetaSpectrum riemannHypothesis
  obtain ⟨C, hC, hfull⟩ := actual_signed_cauchy_cutoff_energy
  obtain ⟨A, hA, hcount⟩ := zetaSpectrum_localCount riemannHypothesis
  have hA₀ : 0 < A := by linarith
  let B := (2 * Real.pi) * (2 * (4 * A / Real.pi) ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let L₀ := Real.log 5
  have hL₀ : 0 < L₀ := Real.log_pos (by norm_num)
  refine ⟨B / L₀ + 2 * Real.pi * C, by positivity, ?_⟩
  intro T hT x hx
  dsimp only
  let y := Real.log x
  let P (t : ℝ) := ‖∑ j ∈ S.cut T,
    (S.mult j : ℂ) * phase (S.gamma j) y * (cauchyPDFReal (S.gamma j) 1 t : ℂ)‖ ^ 2
  let g (n : ℕ) (t : ℝ) :=
    (zetaZeroData.multiplicity n : ℂ) * phase (zetaZeroData.zero n).im y *
      (cauchyPDFReal (zetaZeroData.zero n).im 1 t : ℂ)
  let Q (t : ℝ) := ‖∑' n, g n t‖ ^ 2
  let D := T * Real.log T / (2 * Real.pi) * montgomery S (y / Real.log T) T
  let L := Real.log (T + 3)
  have hT₀ : 0 ≤ T := by linarith
  have hL : L₀ ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hpQ :
      |(∫ t in (0 : ℝ)..T, Q t) - (∫ t in (0 : ℝ)..T, P t)| ≤ C * L ^ 3 :=
    hfull T hT y
  have hend : (∫ t in Icc 0 T, P t) = ∫ t in (0 : ℝ)..T, P t := by
    rw [intervalIntegral.integral_of_le hT₀, integral_Icc_eq_integral_Ioc]
  have hext := montgomery_sub_cauchy_cutoff_energy S hA hcount T (by linarith) y
  change D - (2 * Real.pi) * (∫ t in Icc 0 T, P t) = _ ∧
    0 ≤ D - (2 * Real.pi) * (∫ t in Icc 0 T, P t) ∧
      D - (2 * Real.pi) * (∫ t in Icc 0 T, P t) ≤ _ at hext
  rw [hend] at hext
  have hnorm (t : ℝ) : ‖(2 * (Real.pi : ℂ)) * (∑' n, g n t)‖ ^ 2 =
      (2 * Real.pi) ^ 2 * Q t := by
    rw [norm_mul, mul_pow]
    norm_num [Q, norm_mul, Real.norm_of_nonneg Real.pi_pos.le]
  simp_rw [montgomery_zero_term_eq_cauchy x _ (by linarith : 0 < x),
    tsum_mul_left, ← show y = Real.log x by rfl]
  change |D - (2 * Real.pi)⁻¹ *
      (∫ t in (0 : ℝ)..T, ‖(2 * (Real.pi : ℂ)) * (∑' n, g n t)‖ ^ 2)| ≤ _
  simp_rw [hnorm]
  rw [intervalIntegral.integral_const_mul]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [← mul_assoc, show (2 * Real.pi)⁻¹ * (2 * Real.pi)^2 = 2 * Real.pi by field_simp]
  have habs : |D - (2 * Real.pi) * (∫ t in (0 : ℝ)..T, P t)| ≤ B * L^2 := by
    rw [abs_of_nonneg hext.2.1]
    simpa only [B, L, mul_assoc] using hext.2.2
  have hlogpower : B * L ^ 2 ≤ (B / L₀) * L ^ 3 := by
    calc
      B * L ^ 2 = (B / L₀) * L₀ * L ^ 2 := by field_simp [hL₀.ne']
      _ ≤ (B / L₀) * L * L ^ 2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ |D - (2 * Real.pi) * (∫ t in (0 : ℝ)..T, P t)| +
        (2 * Real.pi) * |(∫ t in (0 : ℝ)..T, Q t) - (∫ t in (0 : ℝ)..T, P t)| := by
      rw [show D - (2 * Real.pi) * (∫ t in (0 : ℝ)..T, Q t) =
        (D - (2 * Real.pi) * (∫ t in (0 : ℝ)..T, P t)) -
        (2 * Real.pi) * ((∫ t in (0 : ℝ)..T, Q t) - (∫ t in (0 : ℝ)..T, P t)) by ring]
      simpa only [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)] using
        abs_sub (D - (2 * Real.pi) * (∫ t in (0 : ℝ)..T, P t))
          ((2 * Real.pi) * ((∫ t in (0 : ℝ)..T, Q t) - (∫ t in (0 : ℝ)..T, P t)))
    _ ≤ (B / L₀) * L ^ 3 + (2 * Real.pi) * (C * L ^ 3) :=
      add_le_add (habs.trans hlogpower) (mul_le_mul_of_nonneg_left hpQ (by positivity))
    _ = _ := by dsimp only [L]; ring

end D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior
