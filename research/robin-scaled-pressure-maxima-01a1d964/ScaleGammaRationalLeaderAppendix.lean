namespace ScaleGammaSpectralDraft

open Zeta23 (IsNontrivialZero)
open scoped BigOperators

private theorem exists_rational_avoiding (s : Finset ℝ) {l h : ℝ} (hlh : l < h) :
    ∃ q : ℚ, l < (q : ℝ) ∧ (q : ℝ) < h ∧ (q : ℝ) ∉ s := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty =>
    obtain ⟨q, hql, hqh⟩ := exists_rat_btwn hlh
    exact ⟨q, hql, hqh, by simp⟩
  | @insert b s hb ih =>
    by_cases hbl : l < b
    · obtain ⟨q, hql, hqh, hqs⟩ := ih (lt_min hlh hbl)
      have hqb : (q : ℝ) < b := hqh.trans_le (min_le_right _ _)
      exact ⟨q, hql, hqh.trans_le (min_le_left _ _),
        fun hm => (Finset.mem_insert.mp hm).elim hqb.ne hqs⟩
    · obtain ⟨q, hql, hqh, hqs⟩ := ih hlh
      have hbq : b < (q : ℝ) := (le_of_not_gt hbl).trans_lt hql
      exact ⟨q, hql, hqh, fun hm => (Finset.mem_insert.mp hm).elim hbq.ne' hqs⟩

private theorem same_log_and_re_of_positive_ordinate {z w : ℂ}
    (hz : IsNontrivialZero z ∧ 0 < z.im) (hw : IsNontrivialZero w ∧ 0 < w.im)
    (hre : z.re = w.re) (hlog : Real.log ‖1 + z‖ = Real.log ‖1 + w‖) : z = w := by
  have hnorm : ‖1 + z‖ = ‖1 + w‖ := by
    apply Real.log_injOn_pos (zero_lt_one.trans (norm_one_add_gt_one hz.1.2.1))
      (zero_lt_one.trans (norm_one_add_gt_one hw.1.2.1))
    exact hlog
  have hsq := congrArg (fun t : ℝ => t ^ 2) hnorm
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im, zero_add, hre] at hsq
  apply Complex.ext hre
  apply (sq_eq_sq₀ hz.2.le hw.2.le).1
  nlinarith only [hsq]

/-- Each compact interval of positive parameters contains a rational admitting
a unique leading positive-ordinate zero and no alias at that frequency on
the exact dyadic lattice. -/
theorem exists_rational_unique_dyadic_leader {l h : ℝ} (hl : 0 < l) (hlh : l < h) :
    ∃ (q : ℚ) (z : ℂ), l < (q : ℝ) ∧ (q : ℝ) < h ∧
      IsNontrivialZero z ∧ 0 < z.im ∧
      (∀ w, IsNontrivialZero w → 0 < w.im → w ≠ z →
        (effectiveExponent (q : ℝ) w).re < (effectiveExponent (q : ℝ) z).re) ∧
      (∀ m : ℤ, (effectiveExponent (q : ℝ) z).im * Real.log 2 ≠ (m : ℝ) * Real.pi) := by
  classical
  obtain ⟨s, hs, hzS, hwindow⟩ := finite_positive_ordinate_candidates hl hlh.le
  let logN (z : ℂ) := Real.log ‖1 + z‖
  let ties := (s ×ˢ s).image (fun p : ℂ × ℂ => (p.1.re - p.2.re) / (logN p.1 - logN p.2))
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let T := ∑ z ∈ s, |z.im|
  let M : ℤ := ⌈(T + h * Real.pi) * L / Real.pi⌉
  let aliases := (s ×ˢ Finset.Icc (-M) M).image
    (fun p : ℂ × ℤ => (p.1.im * L - (p.2 : ℝ) * Real.pi) / (Complex.arg (1 + p.1) * L))
  obtain ⟨q, hql, hqh, hqa⟩ := exists_rational_avoiding (ties ∪ aliases) hlh
  have htie : (q : ℝ) ∉ ties := fun hq => hqa (Finset.mem_union.mpr (Or.inl hq))
  have halias : (q : ℝ) ∉ aliases := fun hq => hqa (Finset.mem_union.mpr (Or.inr hq))
  have hqpos : 0 < (q : ℝ) := hl.trans hql
  have hhpos : 0 < h := hqpos.trans hqh
  have hinj (z₁ : ℂ) (hz₁ : z₁ ∈ s) (z₂ : ℂ) (hz₂ : z₂ ∈ s)
      (he : (effectiveExponent (q : ℝ) z₁).re = (effectiveExponent (q : ℝ) z₂).re) : z₁ = z₂ := by
    simp only [effectiveExponent_re] at he
    by_cases heq : logN z₁ = logN z₂
    · apply same_log_and_re_of_positive_ordinate (hzS z₁ hz₁) (hzS z₂ hz₂) _ heq
      change Real.log ‖1 + z₁‖ = Real.log ‖1 + z₂‖ at heq
      rw [heq] at he
      linarith only [he]
    · exfalso
      apply htie
      apply Finset.mem_image.mpr
      refine ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr heq)).2
      dsimp only [logN] at he ⊢
      linarith only [he]
  have hnonres (z : ℂ) (hz : z ∈ s) (m : ℤ) :
      (effectiveExponent (q : ℝ) z).im * L ≠ (m : ℝ) * Real.pi := by
    intro he
    rw [effectiveExponent_im] at he
    have hargPos : 0 < Complex.arg (1 + z) := by
      have hnot : Complex.arg (1 + z) ≠ 0 := by
        intro eq
        have him := (Complex.arg_eq_zero_iff.mp eq).2
        simp only [Complex.add_im, Complex.one_im, zero_add] at him
        exact (hzS z hz).2.ne' him
      have hnonneg : 0 ≤ Complex.arg (1 + z) := Complex.arg_nonneg_iff.mpr (by
        simpa only [Complex.add_im, Complex.one_im, zero_add] using (hzS z hz).2.le)
      exact lt_of_le_of_ne hnonneg (Ne.symm hnot)
    have hzT : |z.im| ≤ T :=
      Finset.single_le_sum (f := fun w : ℂ => |w.im|) (fun w _ => abs_nonneg w.im) hz
    have hmb : |(m : ℝ)| ≤ (T + h * Real.pi) * L / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      calc
        |(m : ℝ)| * Real.pi = |(m : ℝ) * Real.pi| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
        _ = |(z.im - (q : ℝ) * Complex.arg (1 + z)) * L| := congrArg abs he.symm
        _ ≤ (T + h * Real.pi) * L := ?_
      rw [abs_mul, abs_of_pos hL]
      apply mul_le_mul_of_nonneg_right _ hL.le
      calc
        _ ≤ |z.im| + |(q : ℝ) * Complex.arg (1 + z)| := abs_sub _ _
        _ ≤ T + h * Real.pi := by
          rw [abs_of_pos (mul_pos hqpos hargPos)]
          exact add_le_add hzT (mul_le_mul hqh.le (Complex.arg_le_pi _) hargPos.le hhpos.le)
    have hmM : |(m : ℝ)| ≤ (M : ℝ) := hmb.trans (Int.le_ceil _)
    have hm : m ∈ Finset.Icc (-M) M := by
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hmM
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
    apply halias
    apply Finset.mem_image.mpr
    refine ⟨(z, m), Finset.mem_product.mpr ⟨hz, hm⟩, ?_⟩
    apply (div_eq_iff (mul_pos hargPos hL).ne').mpr
    change z.im * L - (m : ℝ) * Real.pi = (q : ℝ) * (Complex.arg (1 + z) * L)
    linarith only [he]
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image (fun z => (effectiveExponent (q : ℝ) z).re) hs
  obtain ⟨hzζ, hzpos⟩ := hzS z hz
  refine ⟨q, z, hql, hqh, hzζ, hzpos, ?_, hnonres z hz⟩
  intro w hw hwpos hwz
  by_cases hws : w ∈ s
  · exact lt_of_le_of_ne (hmax w hws) (fun he => hwz (hinj w hws z hz he))
  · obtain ⟨z₀, hz₀, hcut⟩ := hwindow hql.le hqh.le
    have hlow : (effectiveExponent (q : ℝ) w).re < (effectiveExponent (q : ℝ) z₀).re :=
      lt_of_not_ge (fun he => hws (hcut w hw hwpos he))
    exact hlow.trans_le (hmax z₀ hz₀)

end ScaleGammaSpectralDraft
