/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/TraceNormalization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/TraceNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality of the edge-sum and spectral trace normalizations. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.CenteredMatrices
import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.RealTraceMoments

/-! Equality of the edge-sum and spectral trace normalizations. -/

open Matrix Filter MeasureTheory
open scoped unitInterval Topology
set_option autoImplicit false

namespace Jadav42427
noncomputable section

variable {n : ℕ}

theorem normTrace_centerAdj_eq_real_trace (G : SimpleGraph (Fin n)) (p : I) (k : ℕ) :
    normTrace k (centerAdj p G) = ((normalizedAdjMatrix G (p : ℝ)) ^ k).trace / n := by
  have ht : (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ = allOnesReal - 1 := by
    ext i j
    by_cases h : i = j <;> simp [allOnesReal, h]
  rw [normTrace, centerAdj, normalizedAdjMatrix, ht, Fintype.card_fin, smul_smul, scale, ← sigma,
    mul_inv, div_eq_mul_inv, mul_comm ((n : ℝ)⁻¹)]
  rw [mul_comm (Real.sqrt (n : ℝ))⁻¹]

theorem normTrace_centerLap_eq_real_trace (G : SimpleGraph (Fin n)) (p : I) (k : ℕ) :
    normTrace k (centerLap p G) = ((normalizedLapMatrix G (p : ℝ)) ^ k).trace / n := by
  have ht : (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ = (n : ℝ) • 1 - allOnesReal := by
    rw [SimpleGraph.lapMatrix_top, Fintype.card_fin]
    simp [allOnesReal, Algebra.smul_def]
    rfl
  rw [normTrace, centerLap, normalizedLapMatrix, ht, Fintype.card_fin, smul_smul, scale, ← sigma,
    mul_inv, div_eq_mul_inv, mul_comm ((n : ℝ)⁻¹)]
  rw [mul_comm (Real.sqrt (n : ℝ))⁻¹]

end
end Jadav42427
