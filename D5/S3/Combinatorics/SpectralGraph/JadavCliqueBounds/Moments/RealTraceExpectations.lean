/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/RealTraceExpectations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/RealTraceExpectations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Limits of real adjacency and Laplacian trace expectations in orders one through four. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.ExpectationLimits
import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.TraceNormalization

/-! Limits of real adjacency and Laplacian trace expectations in orders one through four. -/

open Matrix Filter MeasureTheory
open scoped unitInterval Topology
set_option autoImplicit false

namespace Jadav42427
noncomputable section

theorem real_trace_adj_expectation_limit (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (k : ℕ) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      ((normalizedAdjMatrix G (p : ℝ))^k).trace / n ∂SimpleGraph.binomialRandom (Fin n) p)
      atTop (𝓝 (adjLimit k)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  simp_rw [← normTrace_centerAdj_eq_real_trace]
  rcases hk with rfl | rfl | rfl | rfl
  · simp [adjLimit, integral_centerAdj_one]
  · simpa [adjLimit] using centerAdj_sq_expectation_limit p hp hq
  · simpa [adjLimit] using centerAdj_cube_expectation_limit p
  · simpa [adjLimit] using centerAdj_four_expectation_limit p hp hq

theorem real_trace_lap_expectation_limit (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (k : ℕ) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n),
      ((normalizedLapMatrix G (p : ℝ))^k).trace / n ∂SimpleGraph.binomialRandom (Fin n) p)
      atTop (𝓝 (lapLimit k)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  simp_rw [← normTrace_centerLap_eq_real_trace]
  rcases hk with rfl | rfl | rfl | rfl
  · simp [lapLimit, integral_centerLap_one]
  · simpa [lapLimit] using centerLap_sq_expectation_limit p hp hq
  · simpa [lapLimit] using centerLap_cube_expectation_limit p
  · simpa [lapLimit] using centerLap_four_expectation_limit p hp hq

end
end Jadav42427
