/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RealTraceMoments
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RealTraceMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real matrix trace moments give the spectral input of the comparison event. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.ComparisonEvent

/-! Real matrix trace moments give the spectral input of the comparison event. -/

open Matrix Filter unitInterval
open scoped Classical ENNReal Topology
namespace Jadav42427
noncomputable section

variable {n : ℕ}

def allOnesReal : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

def normalizedAdjMatrix (G : SimpleGraph (Fin n)) (p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (scale p n)⁻¹ • (G.adjMatrix ℝ - p • (allOnesReal - 1))

def normalizedLapMatrix (G : SimpleGraph (Fin n)) (p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (scale p n)⁻¹ • (G.lapMatrix ℝ - p • ((n : ℝ) • 1 - allOnesReal))

theorem tAdj_eq_real_trace (G : SimpleGraph (Fin n)) (p : ℝ) (k : ℕ) :
    tAdj G p k = ((normalizedAdjMatrix G p)^k).trace / n := by
  have h : ((((scale p n)⁻¹ : ℝ) : ℂ) • centeredAdj G p) =
      (normalizedAdjMatrix G p).map Complex.ofReal := by
    ext i j
    simp only [centeredAdj, normalizedAdjMatrix, adjMatrix_complex, Matrix.map_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, allOnes, allOnesReal]
  unfold tAdj scaledMoment
  rw [h, trace_pow_ofReal]

theorem tLap_eq_real_trace (G : SimpleGraph (Fin n)) (p : ℝ) (k : ℕ) :
    tLap G p k = ((normalizedLapMatrix G p)^k).trace / n := by
  have h : ((((scale p n)⁻¹ : ℝ) : ℂ) • centeredLap G p) =
      (normalizedLapMatrix G p).map Complex.ofReal := by
    ext i j
    simp only [centeredLap, normalizedLapMatrix, lapMatrix_complex, Matrix.map_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, allOnes, allOnesReal]
  unfold tLap scaledMoment
  rw [h, trace_pow_ofReal]

theorem cliquebound_probability_tendsto_one_of_real_trace_moments (p : I) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1)
    (hT : ∀ k ∈ ({1,2,3,4} : Finset ℕ), ∀ ε > 0,
      Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p
        {G | ε ≤ |((normalizedAdjMatrix G (p : ℝ))^k).trace / n - adjLimit k|}) atTop (𝓝 0))
    (hU : ∀ k ∈ ({1,2,3,4} : Finset ℕ), ∀ ε > 0,
      Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p
        {G | ε ≤ |((normalizedLapMatrix G (p : ℝ))^k).trace / n - lapLimit k|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p (comparisonEvent n)) atTop (𝓝 1) :=
  cliquebound_probability_tendsto_one_of_moments p hp hp'
    (by simpa only [tAdj_eq_real_trace])
    (by simpa only [tLap_eq_real_trace])

end
end Jadav42427
