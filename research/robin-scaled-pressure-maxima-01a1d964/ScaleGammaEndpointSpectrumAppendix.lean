namespace ScaleGammaSpectralDraft

open D5.S3.Weil.Mertens.IntegratedExplicit (actualCoeff actualCoeff_hasSum)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
  (actualData actualZero actualOccurrenceEquiv actual_height_gt_fourteen)
open ConjectureMachines.Semantics.Riemann.VonMangoldtCount
  (IsNontrivialZetaZero mem_criticalStrip_of_isNontrivialZetaZero)
open Zeta23 (IsNontrivialZero)
open scoped ComplexConjugate Topology

/-- Critical-line scale for the Gamma observable. -/
def criticalExponent (a : ℝ) : ℝ := 1 / 2 - a * Real.log (3 / 2)

private theorem criticalExponent_pos {a : ℝ} (ha : 0 < a) (haMax : a ≤ 1 / 8) :
    0 < criticalExponent a := by
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have hm := mul_le_mul_of_nonneg_left hlog ha.le
  unfold criticalExponent
  linarith only [hm, haMax]

/-- Under RH the actual Gamma ramp has one bound for the whole parameter interval. -/
theorem uniform_actual_gamma_ramp_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a t : ℝ}, 0 < a → a ≤ 1 / 8 → 0 < t →
      |(gammaRampAverage a t).re| ≤ C * Real.exp (criticalExponent a * t) := by
  obtain ⟨B, hB⟩ := gamma_ramp_actual_expansion
  let mass : ℝ := ∑' k : ℕ, ‖actualCoeff k‖
  have hmass : 0 ≤ mass := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨max B 0 + mass, add_nonneg (le_max_right _ _) hmass, ?_⟩
  intro a t ha haMax ht
  let z (k : ℕ) := effectiveExponent a (actualZero k)
  let S := ∑' k : ℕ, actualCoeff k * Complex.exp (z k * (t : ℂ))
  have hle (k : ℕ) : (z k).re ≤ criticalExponent a := by
    let w := actualZero k
    have hw : IsNontrivialZero w := actualData.zero_isNontrivial (actualOccurrenceEquiv k).1
    have hre := hRH w hw.1 (Zeta23.IsNontrivialZero.not_trivial hw).1
      (Zeta23.IsNontrivialZero.not_trivial hw).2
    have hn : (3 / 2 : ℝ) ≤ ‖1 + w‖ := by
      have hn := Complex.re_le_norm (1 + w)
      simp only [Complex.add_re, Complex.one_re, hre] at hn
      linarith
    dsimp only [z]
    rw [effectiveExponent_re, show (actualZero k).re = (1 / 2 : ℝ) from hre]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) hn) ha.le) _
  have hS : ‖S‖ ≤ mass * Real.exp (criticalExponent a * t) := by
    apply tsum_of_norm_bounded
      (actualCoeff_hasSum.summable.norm.hasSum.mul_right (Real.exp (criticalExponent a * t)))
    intro k
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hle k) ht.le)) (norm_nonneg _)
  have hErr : ‖gammaRampAverage a t - S‖ ≤ B := hB ha ht
  have hexp : 1 ≤ Real.exp (criticalExponent a * t) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (criticalExponent_pos ha haMax).le ht.le)
  calc
    _ ≤ ‖gammaRampAverage a t‖ := Complex.abs_re_le_norm _
    _ ≤ ‖gammaRampAverage a t - S‖ + ‖S‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (gammaRampAverage a t - S) S)
    _ ≤ max B 0 * Real.exp (criticalExponent a * t) +
        mass * Real.exp (criticalExponent a * t) := by
      apply add_le_add _ hS
      exact hErr.trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right (le_max_right _ _) hexp))
    _ = _ := by ring

private theorem exists_positive_ordinate_right_of_half (hNot : ¬ RiemannHypothesis) :
    ∃ z, IsNontrivialZero z ∧ 0 < z.im ∧ 1 / 2 < z.re := by
  have hright : ∃ w, IsNontrivialZero w ∧ 1 / 2 < w.re := by
    by_contra! h
    apply hNot
    intro w hw htr hw1
    have hstrip := mem_criticalStrip_of_isNontrivialZetaZero
      (show IsNontrivialZetaZero w from ⟨hw, htr, hw1⟩)
    have hz : IsNontrivialZero w := ⟨hw, hstrip⟩
    have hu := h w hz
    have hlow := h (Zeta23.reflect w) (Zeta23.zeta_reflect_zero w hz)
    simp only [Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re] at hlow
    linarith
  obtain ⟨w, hw, hwRe⟩ := hright
  have hheight := actual_height_gt_fourteen w
    (show D5.S3.Weil.ZeroSum.IsNontrivialZero w from hw)
  have him : w.im ≠ 0 := by
    intro he
    norm_num [he] at hheight
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact ⟨conj w, nontrivialZero_conj hw, by simpa using neg_pos.mpr hneg,
      by simpa using hwRe⟩
  · exact ⟨w, hw, hpos, hwRe⟩

/-- A zero to the right of the critical line gives a rational nonresonant
leader whose effective growth exponent strictly exceeds the critical bound. -/
theorem exists_fast_dyadic_leader_of_not_rh (hNot : ¬ RiemannHypothesis) :
    ∃ (q : ℚ) (z : ℂ), 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 8 ∧
      IsNontrivialZero z ∧ 0 < z.im ∧
      criticalExponent (q : ℝ) < (effectiveExponent (q : ℝ) z).re ∧
      (∀ w, IsNontrivialZero w → 0 < w.im → w ≠ z →
        (effectiveExponent (q : ℝ) w).re < (effectiveExponent (q : ℝ) z).re) ∧
      (∀ m : ℤ, (effectiveExponent (q : ℝ) z).im * Real.log 2 ≠ (m : ℝ) * Real.pi) := by
  obtain ⟨w, hw, hwIm, hwRe⟩ := exists_positive_ordinate_right_of_half hNot
  let D := Real.log ‖1 + w‖ - Real.log (3 / 2)
  let b := min (1 / 8 : ℝ) ((w.re - 1 / 2) / (2 * (|D| + 1)))
  have hb : 0 < b := lt_min (by norm_num) (div_pos (sub_pos.mpr hwRe) (by positivity))
  obtain ⟨q, z, hq₁, hq₂, hz, hzIm, hmax, hnonres⟩ :=
    exists_rational_unique_dyadic_leader (half_pos hb) (half_lt_self hb)
  have hqpos : 0 < (q : ℝ) := (half_pos hb).trans hq₁
  have hqmax : (q : ℝ) ≤ 1 / 8 := hq₂.le.trans (min_le_left _ _)
  have hqD : (q : ℝ) * D ≤ (w.re - 1 / 2) / 2 := by
    calc
      _ ≤ (q : ℝ) * (|D| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self D]) hqpos.le
      _ ≤ ((w.re - 1 / 2) / (2 * (|D| + 1))) * (|D| + 1) :=
        mul_le_mul_of_nonneg_right (hq₂.le.trans (min_le_right _ _)) (by positivity)
      _ = _ := by field_simp
  have hwin : criticalExponent (q : ℝ) < (effectiveExponent (q : ℝ) w).re := by
    rw [criticalExponent, effectiveExponent_re]
    dsimp only [D] at hqD
    linarith only [hwRe, hqD]
  have hfinal : criticalExponent (q : ℝ) < (effectiveExponent (q : ℝ) z).re := by
    rcases eq_or_ne w z with rfl | hne
    · exact hwin
    · exact hwin.trans (hmax w hw hwIm hne)
  exact ⟨q, z, hqpos, hqmax, hz, hzIm, hfinal, hmax, hnonres⟩

end ScaleGammaSpectralDraft
