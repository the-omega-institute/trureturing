/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceVariance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceVariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inverse-order variance bounds for normalized graph matrix traces. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.WordBounds

/-! Inverse-order variance bounds for normalized graph matrix traces. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval ProbabilityTheory

set_option autoImplicit false

namespace Jadav42427
noncomputable section

def traceVarianceBound (p : I) (k : ℕ) : ℝ :=
  covarianceBound p k * ((k+1 : ℕ) ^ (4*k) : ℕ)

theorem abs_covariance_sum_le {n : ℕ} (hn : 0 < n) (p : I) {k : ℕ} (hk : 0 < k)
    (M : Edge (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hM : EdgeSupported M) (hB : ∀ e i j, |M e i j| ≤ 1) :
    |∑ w : Fin k → Edge (Fin n), ∑ z : Fin k → Edge (Fin n),
        (trace (wordMatrix M w) * trace (wordMatrix M z)) *
          pairWeight p (multiplicity w) (multiplicity z)| ≤
      traceVarianceBound p k * (n : ℝ)^(k+1) := by
  let f (wz : (Fin k → Edge (Fin n)) × (Fin k → Edge (Fin n))) :=
    (trace (wordMatrix M wz.1) * trace (wordMatrix M wz.2)) *
      pairWeight p (multiplicity wz.1) (multiplicity wz.2)
  let S := univ.filter fun wz ↦ f wz ≠ 0
  have hsum : (∑ wz ∈ S, f wz) = ∑ wz, f wz := by
    apply Finset.sum_subset (filter_subset _ _)
    intro wz _ hz
    by_contra hne
    exact hz (mem_filter.mpr ⟨mem_univ _, hne⟩)
  rw [← Fintype.sum_prod_type f, ← hsum]
  have hc : (S.card : ℝ) ≤ (((k+1)^(4*k)*n^(k+1) : ℕ) : ℝ) := by
    exact_mod_cast count_surviving_pairs hn p k M hM
  calc
    _ ≤ ∑ wz ∈ S, |f wz| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _wz ∈ S, covarianceBound p k :=
      Finset.sum_le_sum fun wz _ ↦ abs_pair_covariance_le p M hM hB hk wz.1 wz.2
    _ = (S.card : ℝ) * covarianceBound p k := by simp
    _ ≤ (((k+1)^(4*k)*n^(k+1) : ℕ) : ℝ) * covarianceBound p k :=
      mul_le_mul_of_nonneg_right hc (by
        have := zero_le_one.trans (one_le_bernBound p)
        unfold covarianceBound
        positivity)
    _ = _ := by push_cast; unfold traceVarianceBound; push_cast; ring

theorem trace_normalization_sq_mul {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (x⁻¹ * (Real.sqrt x)⁻¹ ^ k)^2 * x^(k+1) = x⁻¹ := by
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, inv_pow, inv_pow, Real.sq_sqrt hx.le, pow_succ]
  field_simp [hx.ne', pow_ne_zero k hx.ne']
  rw [one_div, inv_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hx.ne'), one_mul]

theorem variance_normTrace_le (p : I) {k : ℕ} (hk : 0 < k) (n : ℕ)
    (M : Edge (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hM : EdgeSupported M) (hB : ∀ e i j, |M e i j| ≤ 1) :
    Var[fun G ↦ normTrace k (∑ e, edgeVar p e G • M e); graphLaw (Fin n) p] ≤
      traceVarianceBound p k / (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    rw [variance_normTrace_word]
    simp
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hx : 0 < (n : ℝ) := by exact_mod_cast hn'
    rw [variance_normTrace_word]
    simp only [Fintype.card_fin]
    have h := abs_covariance_sum_le hn' p hk M hM hB
    calc
      _ ≤ ((n : ℝ)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ ^ k)^2 *
          (traceVarianceBound p k * (n : ℝ)^(k+1)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (sq_nonneg _)
      _ = traceVarianceBound p k *
          (((n : ℝ)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ ^ k)^2 * (n : ℝ)^(k+1)) := by ring
      _ = _ := by rw [trace_normalization_sq_mul hx, div_eq_mul_inv]

theorem variance_adj_le (p : I) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Var[fun G : SimpleGraph (Fin n) ↦ normTrace k (centerAdj p G); graphLaw (Fin n) p] ≤
      traceVarianceBound p k / (n : ℝ) := by
  simpa only [centerAdj_eq] using
    variance_normTrace_le p hk n adjEdge adjEdge_supported abs_adjEdge_apply_le_one

theorem variance_lap_le (p : I) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Var[fun G : SimpleGraph (Fin n) ↦ normTrace k (centerLap p G); graphLaw (Fin n) p] ≤
      traceVarianceBound p k / (n : ℝ) := by
  simpa only [centerLap_eq] using
    variance_normTrace_le p hk n lapEdge lapEdge_supported abs_lapEdge_apply_le_one

end
end Jadav42427
