namespace ScaleGammaSpectralDraft

open D5.S3.Weil.Mertens.IntegratedExplicit (actualCoeff actualCoeff_hasSum)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
  (actualData actualZero actualOccurrenceEquiv ActualZeroOccurrence actual_height_gt_fourteen)
open MaximalRealPartProjection (maximalSeries tendsto_exp_mul_tsum_sub_maximalSeries)
open Zeta23 (IsNontrivialZero)
open scoped BigOperators ComplexConjugate Topology

private theorem effectiveExponent_conj (a : ℝ) {z : ℂ} (hz : 0 < z.re) :
    effectiveExponent a (conj z) = conj (effectiveExponent a z) := by
  have hpos : 0 ≤ (1 + z).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have harg : (1 + z).arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr (Or.inl hpos)).ne
  simp only [effectiveExponent, map_sub, map_mul, map_one, Complex.conj_ofReal,
    ← Complex.log_conj _ harg, map_add]

private theorem gamma_occurrence_pair_hasSum {n j : ℕ} (hnj : n ≠ j) (f : ℂ → ℂ) :
    HasSum (fun k : ℕ =>
      if actualZero k = actualData.zero n ∨ actualZero k = actualData.zero j then
        f (actualZero k) else 0)
      ((actualData.multiplicity n : ℂ) * f (actualData.zero n) +
        (actualData.multiplicity j : ℂ) * f (actualData.zero j)) := by
  classical
  let s : Finset ActualZeroOccurrence :=
    ({n, j} : Finset ℕ).sigma (fun i => (Finset.univ : Finset (Fin (actualData.multiplicity i))))
  let g : ActualZeroOccurrence → ℂ := fun p =>
    if actualData.zero p.1 = actualData.zero n ∨ actualData.zero p.1 = actualData.zero j then
      f (actualData.zero p.1) else 0
  have hg : HasSum g (∑ p ∈ s, g p) := by
    apply hasSum_sum_of_ne_finset_zero
    intro p hp
    simp only [s, Finset.mem_sigma, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true, not_or] at hp
    refine if_neg ?_
    rintro (hn | hj)
    · exact hp.1 (actualData.zero_injective hn)
    · exact hp.2 (actualData.zero_injective hj)
  have hsum : (∑ p ∈ s, g p) =
      (actualData.multiplicity n : ℂ) * f (actualData.zero n) +
        (actualData.multiplicity j : ℂ) * f (actualData.zero j) := by
    dsimp only [s]
    rw [Finset.sum_sigma, Finset.sum_pair hnj]
    simp only [g, eq_self, true_or, or_true, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hg
  apply ((actualOccurrenceEquiv.hasSum_iff).2 hg).congr_fun
  intro k
  simp only [Function.comp_apply, g, actualZero]
  exact congrArg
    (fun d : Decidable (actualZero k = actualData.zero n ∨ actualZero k = actualData.zero j) =>
      @ite ℂ _ d (f (actualZero k)) 0)
    (Subsingleton.elim _ _)

/-- A unique positive-ordinate Gamma leader gives a single nonzero conjugate
pair in the normalized actual Robin ramp, with a remainder tending to zero. -/
theorem gamma_ramp_tendsto_leading_pair {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : IsNontrivialZero z) (hzpos : 0 < z.im)
    (hmax : ∀ w, IsNontrivialZero w → 0 < w.im → w ≠ z →
      (effectiveExponent a w).re < (effectiveExponent a z).re)
    (hA : 0 < (effectiveExponent a z).re) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun t : ℝ =>
        Real.exp (- (effectiveExponent a z).re * t) * (gammaRampAverage a t).re -
          2 * (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re)
        atTop (𝓝 0) := by
  classical
  let A := (effectiveExponent a z).re
  let w (k : ℕ) := effectiveExponent a (actualZero k)
  have hpair (u : ℂ) (hu : IsNontrivialZero u) :
      (effectiveExponent a u).re ≤ A ∧
        ((effectiveExponent a u).re = A ↔ u = z ∨ u = conj z) := by
    have hconj : (effectiveExponent a (conj z)).re = A := by
      rw [effectiveExponent_conj a hz.2.1, Complex.conj_re]
    by_cases hp : u = z ∨ u = conj z
    · have he : (effectiveExponent a u).re = A := hp.elim
        (fun he => by rw [he]) (fun he => he ▸ hconj)
      exact ⟨he.le, ⟨fun _ => hp, fun _ => he⟩⟩
    · have hheight := actual_height_gt_fourteen u
        (show D5.S3.Weil.ZeroSum.IsNontrivialZero u from hu)
      have him : u.im ≠ 0 := by
        intro he
        norm_num [he] at hheight
      have hlt : (effectiveExponent a u).re < A := by
        rcases lt_or_gt_of_ne him with hneg | hpos
        · have hn : conj u ≠ z := by
            intro he
            apply hp
            exact Or.inr (by simpa only [Complex.conj_conj] using congrArg conj he)
          have hl := hmax (conj u) (nontrivialZero_conj hu) (by
            simpa only [Complex.conj_im] using neg_pos.mpr hneg) hn
          simpa only [effectiveExponent_conj a hu.2.1, Complex.conj_re] using hl
        · exact hmax u hu hpos (fun he => hp (Or.inl he))
      exact ⟨hlt.le, ⟨fun he => (hlt.ne he).elim, fun he => (hp he).elim⟩⟩
  have hzero (k : ℕ) : IsNontrivialZero (actualZero k) :=
    actualData.zero_isNontrivial (actualOccurrenceEquiv k).1
  have hwmax (k : ℕ) : (w k).re ≤ A := (hpair _ (hzero k)).1
  obtain ⟨n, hn⟩ := actualData.zero_exhaustive
    (show D5.S3.Weil.ZeroSum.IsNontrivialZero z from hz)
  let m := actualData.multiplicity n
  have hj : actualData.zero (actualData.conjugation n) = conj z := by
    rw [actualData.zero_conjugation, hn]
  have hnj : n ≠ actualData.conjugation n := by
    intro he
    rw [← he, hn] at hj
    have him := congrArg Complex.im hj
    simp only [Complex.conj_im] at him
    linarith only [him, hzpos]
  let c : ℂ := (m : ℂ) * (1 / (z * (1 - z)))
  have hzne : z ≠ 0 := fun he => hzpos.ne' (by simpa only [he, Complex.zero_im])
  have hzone : z ≠ 1 := fun he => hzpos.ne' (by simpa only [he, Complex.one_im])
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast (actualData.multiplicity_pos n).ne')
    (one_div_ne_zero (mul_ne_zero hzne (sub_ne_zero.mpr hzone.symm)))
  have hleading (t : ℝ) : maximalSeries actualCoeff w A t =
      ((2 * (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
    let f (u : ℂ) := (1 / (u * (1 - u))) *
      Complex.exp ((t : ℂ) * (effectiveExponent a u - (A : ℂ)))
    have hf : f (conj z) = conj (f z) := by
      simp only [f, effectiveExponent_conj a hz.2.1, map_div₀, map_one, map_mul, map_sub,
        Complex.conj_ofReal, ← Complex.exp_conj]
    have hs := gamma_occurrence_pair_hasSum hnj f
    rw [hn, hj, actualData.multiplicity_conjugation, hf, ← mul_add] at hs
    calc
      _ = (m : ℂ) * (f z + conj (f z)) := by
        rw [← hs.tsum_eq]
        unfold maximalSeries
        apply tsum_congr
        intro k
        change (if (w k).re = A then actualCoeff k *
          Complex.exp ((t : ℂ) * (w k - (A : ℂ))) else 0) = _
        have hiff : (w k).re = A ↔ actualZero k = z ∨ actualZero k = conj z :=
          (hpair _ (hzero k)).2
        by_cases hp : actualZero k = z ∨ actualZero k = conj z
        · simp only [if_pos (hiff.mpr hp), if_pos hp] <;> rfl
        · simp only [if_neg (fun he => hp (hiff.mp he)), if_neg hp]
      _ = _ := by
        rw [Complex.add_conj]
        have he : effectiveExponent a z - (A : ℂ) = ((effectiveExponent a z).im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [A]
        have hcRe : (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re =
            (m : ℝ) * (f z).re := by
          rw [show (t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I =
            (t : ℂ) * (effectiveExponent a z - (A : ℂ)) by rw [he]; ring]
          simp only [c, f, mul_assoc, Complex.mul_re, Complex.natCast_re,
            Complex.natCast_im, zero_mul, sub_zero]
        rw [hcRe]
        push_cast
        ring
  have hlim := (Complex.continuous_re.tendsto (0 : ℂ)).comp
    (tendsto_exp_mul_tsum_sub_maximalSeries actualCoeff_hasSum.summable.norm hwmax)
  have hproj : Tendsto (fun t : ℝ =>
      Real.exp (-A * t) * (∑' k, actualCoeff k * Complex.exp (w k * (t : ℂ))).re -
        2 * (c * Complex.exp ((t : ℂ) * ((effectiveExponent a z).im : ℂ) * Complex.I)).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, hleading, Complex.zero_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm _ (w _)] using hlim
  obtain ⟨C, hC⟩ := gamma_ramp_actual_expansion
  have hp : Tendsto (fun t : ℝ => Real.exp (-A * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hA))
  have herr : Tendsto (fun t : ℝ =>
      Real.exp (-A * t) *
        ((gammaRampAverage a t).re -
          (∑' k, actualCoeff k * Complex.exp (w k * (t : ℂ))).re)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [zero_mul] using hp.mul_const C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Complex.sub_re]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (hC ha ht)) (Real.exp_nonneg _)
  refine ⟨c, hc, ?_⟩
  have hadd := herr.add hproj
  simp only [add_zero] at hadd
  convert hadd using 1
  funext t
  ring

end ScaleGammaSpectralDraft
