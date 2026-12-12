/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceProbability
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceProbability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Basic]
   utility: none
   digest: Chebyshev transfers trace expectation limits to the spectral comparison. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.TraceVariance
import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.TraceNormalization
import Mathlib.Analysis.SpecificLimits.Basic

/-! Chebyshev transfers trace expectation limits to the spectral comparison. -/

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval ProbabilityTheory ENNReal Topology

set_option autoImplicit false

namespace Jadav42427
noncomputable section

theorem graph_trace_chebyshev (p : I) (X : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (C L : ℝ) (hVar : ∀ n, Var[X n; graphLaw (Fin n) p] ≤ C / (n : ℝ))
    (hMean : Tendsto (fun n ↦ ∫ G, X n G ∂graphLaw (Fin n) p) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ graphLaw (Fin n) p {G | ε ≤ |X n G - L|}) atTop (𝓝 0) := by
  have hhalf : 0 < ε / 2 := by positivity
  have hm : ∀ᶠ n in atTop, |(∫ G, X n G ∂graphLaw (Fin n) p) - L| < ε / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hMean) _ hhalf
  have hbound : ∀ᶠ n in atTop,
      graphLaw (Fin n) p {G | ε ≤ |X n G - L|} ≤
        ENNReal.ofReal ((C / (n : ℝ)) / (ε/2)^2) := by
    filter_upwards [hm] with n hn
    let m := ∫ G, X n G ∂graphLaw (Fin n) p
    have hsubset : {G | ε ≤ |X n G - L|} ⊆ {G | ε/2 ≤ |X n G - m|} := by
      intro G hG
      change ε ≤ |X n G - L| at hG
      change ε/2 ≤ |X n G - m|
      have ht := abs_add_le (X n G - m) (m - L)
      rw [show X n G - m + (m - L) = X n G - L by ring] at ht
      change |m - L| < ε/2 at hn
      linarith
    exact (measure_mono hsubset).trans <|
      (meas_ge_le_variance_div_sq (graph_memLp p (X n) 2) hhalf).trans <|
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hVar n) (sq_nonneg _))
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0))
  have hu : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((C / (n : ℝ)) / (ε/2)^2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((hinv.const_mul C).div_const ((ε/2)^2))
    simpa only [mul_zero, zero_mul, ENNReal.ofReal_zero, div_eq_mul_inv] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ ↦ zero_le) hbound

theorem adj_real_trace_tendsto_probability_of_mean (p : I) {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hMean : Tendsto
      (fun n ↦ ∫ G : SimpleGraph (Fin n), normTrace k (centerAdj p G) ∂graphLaw (Fin n) p)
      atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ SimpleGraph.binomialRandom (Fin n) p
      {G | ε ≤ |((normalizedAdjMatrix G (p : ℝ))^k).trace / n - L|}) atTop (𝓝 0) := by
  simpa only [normTrace_centerAdj_eq_real_trace] using
    graph_trace_chebyshev p (fun _ G ↦ normTrace k (centerAdj p G)) (traceVarianceBound p k)
      L (variance_adj_le p hk) hMean hε

theorem lap_real_trace_tendsto_probability_of_mean (p : I) {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hMean : Tendsto
      (fun n ↦ ∫ G : SimpleGraph (Fin n), normTrace k (centerLap p G) ∂graphLaw (Fin n) p)
      atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ SimpleGraph.binomialRandom (Fin n) p
      {G | ε ≤ |((normalizedLapMatrix G (p : ℝ))^k).trace / n - L|}) atTop (𝓝 0) := by
  simpa only [normTrace_centerLap_eq_real_trace] using
    graph_trace_chebyshev p (fun _ G ↦ normTrace k (centerLap p G)) (traceVarianceBound p k)
      L (variance_lap_le p hk) hMean hε

theorem cliquebound_probability_tendsto_one_of_trace_means
    (p : I) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hT : ∀ k ∈ ({1,2,3,4} : Finset ℕ), Tendsto
      (fun n ↦ ∫ G : SimpleGraph (Fin n), normTrace k (centerAdj p G) ∂graphLaw (Fin n) p)
      atTop (𝓝 (adjLimit k)))
    (hU : ∀ k ∈ ({1,2,3,4} : Finset ℕ), Tendsto
      (fun n ↦ ∫ G : SimpleGraph (Fin n), normTrace k (centerLap p G) ∂graphLaw (Fin n) p)
      atTop (𝓝 (lapLimit k))) :
    Tendsto (fun n ↦ SimpleGraph.binomialRandom (Fin n) p (comparisonEvent n)) atTop (𝓝 1) := by
  apply cliquebound_probability_tendsto_one_of_real_trace_moments p hp hp'
  · intro k hk ε hε
    exact adj_real_trace_tendsto_probability_of_mean p (by simp at hk; omega) (hT k hk) hε
  · intro k hk ε hε
    exact lap_real_trace_tendsto_probability_of_mean p (by simp at hk; omega) (hU k hk) hε

end
end Jadav42427
