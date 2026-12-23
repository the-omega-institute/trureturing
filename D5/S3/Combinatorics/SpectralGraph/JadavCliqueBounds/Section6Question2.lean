/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Section6Question2
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The strict clique-bound chain holds with high probability for each fixed interior p. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.RealTraceExpectations
import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance.TraceProbability

/-! The strict clique-bound chain holds with high probability for each fixed interior p. -/

open Filter MeasureTheory
open scoped BigOperators Classical ENNReal Topology unitInterval

set_option autoImplicit false

namespace Jadav42427

theorem cliquebound_probability_tendsto_one (p : I) (hp : 0 < (p : ℝ))
    (hq : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) p (comparisonEvent n))
      atTop (𝓝 1) := by
  apply cliquebound_probability_tendsto_one_of_trace_means p hp hq
  · intro k hk
    simpa only [graphLaw, normTrace_centerAdj_eq_real_trace] using
      real_trace_adj_expectation_limit p hp hq k hk
  · intro k hk
    simpa only [graphLaw, normTrace_centerLap_eq_real_trace] using
      real_trace_lap_expectation_limit p hp hq k hk

/-- The three bounds of §1, equations (1)–(3), with the strict comparisons of #42427. -/
noncomputable def section6Question2Event : (n : ℕ) → Set (SimpleGraph (Fin n))
  | 0 => ∅
  | m + 1 => {G |
      let N : ℝ := (m + 1 : ℕ)
      let d : ℝ := 2 * (G.edgeFinset.card : ℝ) / N
      let sA : ℝ := ∑ i ∈ Finset.univ.filter (fun i => 0 < adjEigs G i), (adjEigs G i)^2
      let sL : ℝ := ∑ i ∈ Finset.univ.filter (fun i => lapEigs G i < d), (d - lapEigs G i)^2
      let dW := N - adjEigs G 0
      let dA := N - Real.sqrt sA
      let dL := N - Real.sqrt sL
      0 < dW ∧ 0 < dA ∧ 0 < dL ∧
        N / dW < N / dA ∧ N / dA < N / dL ∧ N / dL < (G.cliqueNum : ℝ)}

private theorem energy_eq_sum_positive {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    energy x = ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), (x i)^2 := by
  rw [energy, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < x i
  · simp [posSq, hi, max_eq_left (le_of_lt hi)]
  · simp [posSq, hi, max_eq_right (le_of_not_gt hi)]

theorem section6Question2Event_eq (n : ℕ) :
    section6Question2Event n = comparisonEvent n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [section6Question2Event, comparisonEvent, cliqueboundComparison, adjacencyEnergy,
      laplacianEnergy, avgDegree, energy_eq_sum_positive, sub_pos]

/-- Jadav–Mallik–Pant–Singh, §6 Question 2, for every fixed interior probability. -/
theorem section6_question2 (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    Tendsto (fun n : ℕ =>
      SimpleGraph.binomialRandom (Fin n) (⟨p, ⟨hp.le, hq.le⟩⟩ : I) (section6Question2Event n))
      atTop (𝓝 1) := by
  simpa only [section6Question2Event_eq] using
    cliquebound_probability_tendsto_one (⟨p, ⟨hp.le, hq.le⟩⟩ : I) hp hq

end Jadav42427
