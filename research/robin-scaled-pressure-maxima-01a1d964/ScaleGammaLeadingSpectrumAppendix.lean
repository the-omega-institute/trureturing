namespace ScaleGammaSpectralDraft

open Zeta23 (IsNontrivialZero zetaZeroConfig)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualData actual_height_gt_fourteen)
open scoped ComplexConjugate

/-- Effective exponent after the scale-dependent Gamma transfer. -/
def effectiveExponent (a : ℝ) (z : ℂ) : ℂ :=
  z - (a : ℂ) * Complex.log (1 + z)

theorem effectiveExponent_re (a : ℝ) (z : ℂ) :
    (effectiveExponent a z).re = z.re - a * Real.log ‖1 + z‖ := by
  simp only [effectiveExponent, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]

theorem effectiveExponent_im (a : ℝ) (z : ℂ) :
    (effectiveExponent a z).im = z.im - a * Complex.arg (1 + z) := by
  simp only [effectiveExponent, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]

private theorem norm_one_add_gt_one {z : ℂ} (hz : 0 < z.re) :
    1 < ‖1 + z‖ := by
  have h := Complex.re_le_norm (1 + z)
  simp only [Complex.add_re, Complex.one_re] at h
  linarith

private theorem nontrivialZero_conj {z : ℂ} (hz : IsNontrivialZero z) :
    IsNontrivialZero (conj z) := by
  have hz1 : z ≠ 1 := by
    intro eq
    have hlt := hz.2.2
    rw [eq, Complex.one_re] at hlt
    exact (lt_irrefl _) hlt
  refine ⟨?_, by simpa using hz.2.1, by simpa using hz.2.2⟩
  rw [Zeta23.riemannZeta_conj hz1, hz.1, map_zero]

private theorem exists_positive_ordinate : ∃ z, IsNontrivialZero z ∧ 0 < z.im := by
  let z := actualData.zero 0
  have hz : D5.S3.Weil.ZeroSum.IsNontrivialZero z := actualData.zero_isNontrivial 0
  have hheight := actual_height_gt_fourteen z hz
  have hne : z.im ≠ 0 := by
    intro he
    norm_num [he] at hheight
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact ⟨conj z, nontrivialZero_conj hz, by simpa using neg_pos.mpr hneg⟩
  · exact ⟨z, hz, hpos⟩

/-- One finite set contains every positive-ordinate maximizer for every
parameter in a fixed compact interval away from zero. -/
theorem finite_positive_ordinate_candidates {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) :
    ∃ s : Finset ℂ, s.Nonempty ∧
      (∀ z ∈ s, IsNontrivialZero z ∧ 0 < z.im) ∧
      (∀ {a : ℝ}, l ≤ a → a ≤ h → ∃ z₀ ∈ s,
        ∀ z, IsNontrivialZero z → 0 < z.im →
          (effectiveExponent a z₀).re ≤ (effectiveExponent a z).re → z ∈ s) := by
  classical
  obtain ⟨z₀, hz₀, hpos₀⟩ := exists_positive_ordinate
  let B := z₀.re - h * Real.log ‖1 + z₀‖
  let T := Real.exp ((1 - B) / l)
  have hbase {a : ℝ} (hah : a ≤ h) : B ≤ (effectiveExponent a z₀).re := by
    rw [effectiveExponent_re]
    dsimp only [B]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hah
      (Real.log_nonneg (norm_one_add_gt_one hz₀.2.1).le)) _
  have hcut {a : ℝ} (ha : l ≤ a) {z : ℂ} (hz : IsNontrivialZero z)
      (hB : B ≤ (effectiveExponent a z).re) : z.im ≤ T := by
    have hn := norm_one_add_gt_one hz.2.1
    have hlog : 0 ≤ Real.log ‖1 + z‖ := Real.log_nonneg hn.le
    rw [effectiveExponent_re] at hB
    have hle : Real.log ‖1 + z‖ ≤ (1 - B) / l := by
      apply (le_div_iff₀' hl).mpr
      linarith [mul_le_mul_of_nonneg_right ha hlog, hz.2.2]
    have hnorm := (Real.log_le_iff_le_exp (zero_lt_one.trans hn)).mp hle
    have him : z.im ≤ ‖1 + z‖ := by
      simpa only [Complex.add_im, Complex.one_im, zero_add] using Complex.im_le_norm (1 + z)
    exact him.trans hnorm
  let S := zetaZeroConfig.carrier ∩ {z : ℂ | 0 < z.im ∧ z.im ≤ T}
  have hS : S.Finite := zetaZeroConfig.finite_window 0 T
  let s := hS.toFinset
  have hmem (z : ℂ) :
      z ∈ s ↔ IsNontrivialZero z ∧ 0 < z.im ∧ z.im ≤ T := by
    rw [Set.Finite.mem_toFinset]
    change (z ∈ zetaZeroConfig.carrier ∧ 0 < z.im ∧ z.im ≤ T) ↔ _
    rw [Zeta23.zetaZeroConfig_carrier]
    rfl
  have hm₀ : z₀ ∈ s := (hmem z₀).mpr ⟨hz₀, hpos₀, hcut le_rfl hz₀ (hbase hlh)⟩
  refine ⟨s, ⟨z₀, hm₀⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨((hmem z).mp hz).1, ((hmem z).mp hz).2.1⟩
  · intro a ha hah
    exact ⟨z₀, hm₀, fun z hz hp hb => (hmem z).mpr ⟨hz, hp, hcut ha hz ((hbase hah).trans hb)⟩⟩

end ScaleGammaSpectralDraft
