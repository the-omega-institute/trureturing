/- GID: D5/S3/HilbertOperators/HilbertBasisRayleighGap
   generality: G
   mirror-B: Blueprint/D5/S3/HilbertOperators/HilbertBasisRayleighGap.scribe.cs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A countable Hilbert-basis moment controls the squared distance to a selected mode. -/

import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Omega original.
A weighted Parseval estimate on the orthogonal complement of the earlier basis modes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal InnerProductSpace NNReal

namespace D5.S3.HilbertOperators.HilbertBasisRayleighGap

variable {𝕜 H : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The extended nonnegative weighted moment of squared Hilbert-basis coordinates. -/
noncomputable def weightedMoment (e : HilbertBasis ℕ 𝕜 H) (w : ℕ → ℝ≥0∞) (f : H) : ℝ≥0∞ :=
  ∑' i, w i * ‖⟪e i, f⟫_𝕜‖ₑ ^ 2

private theorem parseval (e : HilbertBasis ℕ 𝕜 H) (f : H) :
    (∑' i, ‖⟪e i, f⟫_𝕜‖ₑ ^ 2) = ‖f‖ₑ ^ 2 := by
  have hs : HasSum (fun i => ‖⟪e i, f⟫_𝕜‖ ^ 2) (‖f‖ ^ 2) := by
    simpa [HilbertBasis.repr_apply_apply, Real.rpow_natCast] using
      lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (e.repr f)
  rw [← ofReal_norm f, ← ENNReal.ofReal_pow (norm_nonneg f), ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs.summable]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- A gap to the later weights bounds the residual after subtracting the selected mode.
At a strictly positive gap, the base energy is attained exactly on that mode. -/
theorem rayleigh_gap
    (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) (w : ℕ → ℝ≥0∞) (a b : ℝ≥0)
    (hab : a ≤ b) (hk : w k = (a : ℝ≥0∞))
    (htail : ∀ i, k < i → (b : ℝ≥0∞) ≤ w i)
    (f : H) (horth : ∀ i, i < k → ⟪e i, f⟫_𝕜 = 0) :
    (a : ℝ≥0∞) * ‖f‖ₑ ^ 2 +
      ((b - a : ℝ≥0) : ℝ≥0∞) * ‖f - ⟪e k, f⟫_𝕜 • e k‖ₑ ^ 2 ≤ weightedMoment e w f ∧
    (a < b → (weightedMoment e w f ≤ (a : ℝ≥0∞) * ‖f‖ₑ ^ 2 ↔
      f = ⟪e k, f⟫_𝕜 • e k)) := by
  let r := f - ⟪e k, f⟫_𝕜 • e k
  have hrk : ⟪e k, r⟫_𝕜 = 0 := by
    simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one k]
  have hri (i : ℕ) (hi : i ≠ k) : ⟪e i, r⟫_𝕜 = ⟪e i, f⟫_𝕜 := by
    simp [r, inner_sub_right, inner_smul_right, e.orthonormal.inner_eq_zero hi]
  have hsplit : (a : ℝ≥0∞) + ((b - a : ℝ≥0) : ℝ≥0∞) = b := by
    rw [← ENNReal.coe_add, add_comm a, tsub_add_cancel_of_le hab]
  have hbound : (a : ℝ≥0∞) * ‖f‖ₑ ^ 2 + ((b - a : ℝ≥0) : ℝ≥0∞) * ‖r‖ₑ ^ 2 ≤
      weightedMoment e w f := by
    rw [← parseval e f, ← parseval e r, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro i
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [hri i hi.ne, horth i hi]
      simp
    · rw [hrk, hk]
      simp
    · rw [hri i hi.ne', ← add_mul, hsplit]
      exact mul_le_mul_of_nonneg_right (htail i hi) bot_le
  refine ⟨hbound, fun hgap => ⟨?_, ?_⟩⟩
  · intro h
    have hfinite : (a : ℝ≥0∞) * ‖f‖ₑ ^ 2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top enorm_ne_top)
    have hz : ((b - a : ℝ≥0) : ℝ≥0∞) * ‖r‖ₑ ^ 2 = 0 := by
      apply le_antisymm _ bot_le
      apply (ENNReal.add_le_add_iff_left hfinite).mp
      simpa only [bot_eq_zero, add_zero] using hbound.trans h
    have hpos : (0 : ℝ≥0∞) < ((b - a : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (tsub_pos_of_lt hgap)
    have hzero : r = 0 := by
      have hsquare := (mul_eq_zero.mp hz).resolve_left hpos.ne'
      simpa only [pow_two, mul_eq_zero, or_self, enorm_eq_zero] using hsquare
    exact sub_eq_zero.mp hzero
  · intro hf
    have hr : r = 0 := sub_eq_zero.mpr hf
    have hz (i : ℕ) (hi : i ≠ k) : ⟪e i, f⟫_𝕜 = 0 := by
      rw [← hri i hi, hr, inner_zero_right]
    have hsq : ‖f‖ₑ ^ 2 = ‖⟪e k, f⟫_𝕜‖ₑ ^ 2 := by
      rw [← parseval e f]
      exact tsum_eq_single k (fun i hi => by simp [hz i hi])
    unfold weightedMoment
    rw [tsum_eq_single k (fun i hi => by simp [hz i hi]), hk, hsq]

end D5.S3.HilbertOperators.HilbertBasisRayleighGap
