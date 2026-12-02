/- GID: D5/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/MultiEntropy/TripartiteReplicaStabilityRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vanishing tripartite replica gap leaves order-one marginal correlation. -/

import D5.S3.Quantum.Information.MultiEntropy.WeightedGHZReplica
import D5.S3.Quantum.Information.MultiEntropy.MatchedLabelCorrelation
import D5.S3.Quantum.Information.MultiEntropy.ReplicaSpikeLaw
import D5.S3.Quantum.Information.MultiEntropy.TripartiteReplicaCoarseGraining

/-! Weighted GHZ states obstruct dimension-independent stability of replica coarse graining. -/

open Filter
open scoped BigOperators Kronecker Topology

namespace D5.S3.Quantum.Information.MultiEntropy.TripartiteReplicaStabilityRefutation

open MultiEntropyPositivityRefutation (E IsUnitState)
open MultiEntropyPositivityRefutation.CQReplica (densityAB mergeAB)
open MultiEntropyPositivityRefutation.WeightedGHZReplica
open ReplicaSpikeLaw MatchedLabelCorrelation
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
  (partialTraceLeft partialTraceRight quantumMutualInformation)

/-- The normalized GHZ family with one fixed mass and a growing flat tail. -/
noncomputable def state (a : ℝ) (d : ℕ) := weightedGHZ (mass a d)

/-- The entropy difference for merging the first two parties, on the positive-moment domain. -/
noncomputable def gap (n : ℕ) [NeZero n] (a : ℝ) (d : ℕ) : ℝ :=
  (Real.log ((E n 2 (mergeAB (state a d))).re) * n -
    Real.log ((E n 3 (state a d)).re)) / ((n : ℝ) * ((n : ℝ) - 1))

/-- Trace norm from the actual two-party marginal to the product of its two marginals. -/
noncomputable def correlation (a : ℝ) (d : ℕ) : ℝ :=
  let ρ := densityAB (state a d)
  traceNorm (ρ - partialTraceRight ρ ⊗ₖ partialTraceLeft ρ)

/-- The merged marginal regarded as a normalized density state. -/
noncomputable def marginal {a : ℝ} (ha : 0 < a) (ha' : a < 1) (d : ℕ) :=
  matchedState (mass a d) (mass_nonneg ha.le ha'.le d) (sum_mass a d)

private theorem marginal_matrix {a : ℝ} (ha : 0 < a) (ha' : a < 1) (d : ℕ) :
    (marginal ha ha' d).1 = CStarMatrix.ofMatrix (densityAB (state a d)) := by
  rw [state, densityAB_weightedGHZ _ (mass_nonneg ha.le ha'.le d)]
  rfl

private theorem moments (n : ℕ) [NeZero n] {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (d : ℕ) :
    (E n 3 (state a d)).re = ∑ i, mass a d i ^ (n*n) ∧
    (E n 2 (mergeAB (state a d))).re = ∑ i, mass a d i ^ n := by
  have hp := mass_nonneg ha ha' d
  constructor
  · rw [state, E_three_weightedGHZ n _ hp]
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [state, (E_two_all_mergers_weightedGHZ n _ hp).1]
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- At any fixed order and fixed spike mass, both replica moments stay uniformly positive.
The entropy difference tends to zero while the trace norm tends to a positive number. -/
theorem stable_moments_and_vanishing_gap (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∀ d, IsUnitState (state a d) ∧
      (marginal ha ha' d).1 = CStarMatrix.ofMatrix (densityAB (state a d)) ∧
      a ^ (n*n) ≤ (E n 3 (state a d)).re ∧
      a ^ n ≤ (E n 2 (mergeAB (state a d))).re ∧ 0 ≤ gap n a d) ∧
    Tendsto (gap n a) atTop (𝓝 0) ∧
    Tendsto (correlation a) atTop (𝓝 (2 * (1 - a ^ 2))) ∧
    Tendsto (fun d => quantumMutualInformation (marginal ha ha' d)) atTop atTop := by
  have hn' : 0 < n := by omega
  have hn_sq : 2 ≤ n*n := by nlinarith only [hn, Nat.mul_le_mul hn hn]
  have hb : ∀ d, (E n 3 (state a d)).re = ∑ i, mass a d i ^ (n*n) :=
    fun d => (moments n ha.le ha'.le d).1
  have hc : ∀ d, (E n 2 (mergeAB (state a d))).re = ∑ i, mass a d i ^ n :=
    fun d => (moments n ha.le ha'.le d).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    have hb₀ : a ^ (n*n) ≤ (E n 3 (state a d)).re := by
      rw [hb d]
      exact power_sum_lower_bound ha'.le (Nat.mul_pos hn' hn') d
    have hc₀ : a ^ n ≤ (E n 2 (mergeAB (state a d))).re := by
      rw [hc d]
      exact power_sum_lower_bound ha'.le hn' d
    refine ⟨isUnitState_weightedGHZ (mass a d) (mass_nonneg ha.le ha'.le d) (sum_mass a d),
      marginal_matrix ha ha' d, hb₀, hc₀, ?_⟩
    have hcmp := (Complex.re_le_norm _).trans
      (TripartiteReplicaCoarseGraining.E_abs_coarseGraining_all_mergers n hn (state a d)).1
    have hlog := Real.log_le_log ((pow_pos ha _).trans_le hb₀) hcmp
    rw [Real.log_pow] at hlog
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_nonneg (sub_nonneg.mpr (by simpa only [mul_comm] using hlog))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hn₁))
  · unfold gap
    simp_rw [hb, hc]
    have hx := (Real.continuousAt_log (pow_ne_zero (n*n) ha.ne')).tendsto.comp
      (tendsto_power_sum a hn_sq)
    have hy := (Real.continuousAt_log (pow_ne_zero n ha.ne')).tendsto.comp
      (tendsto_power_sum a hn)
    have hl : Real.log (a ^ n) * (n : ℝ) - Real.log (a ^ (n*n)) = 0 := by
      rw [Real.log_pow, Real.log_pow, Nat.cast_mul]
      ring
    simpa only [Function.comp_apply, hl, zero_div] using
      ((hy.mul_const (n : ℝ)).sub hx).div_const ((n : ℝ) * ((n : ℝ) - 1))
  · have hdist (d : ℕ) : correlation a d = 2 * (1 - ∑ i, mass a d i ^ 2) := by
      simp only [correlation, state]
      rw [densityAB_weightedGHZ _ (mass_nonneg ha.le ha'.le d), partialTraceLeft_matched,
        partialTraceRight_matched, Matrix.diagonal_kronecker_diagonal]
      simpa only [Complex.ofReal_mul] using
        traceNorm_sub_product _ (mass_nonneg ha.le ha'.le d) (sum_mass a d)
    have heq : correlation a = fun d => 2 * (1 - ∑ i, mass a d i ^ 2) := funext hdist
    rw [heq]
    exact (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_power_sum a (by decide : 2 ≤ 2)))
  · simp only [marginal, quantumMutualInformation_matchedState]
    exact tendsto_shannon_mass ha ha'

/-- Even with both moments bounded away from zero, a modulus vanishing at zero cannot
bound marginal correlation uniformly in the local dimension. -/
theorem no_dimension_independent_modulus (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝 0) (𝓝 0)) :
    ¬ ∀ d, correlation a d ≤ f (gap n a d) := by
  intro h
  obtain ⟨_, hgap, hcorr, _⟩ := stable_moments_and_vanishing_gap n hn ha ha'
  have hzero := le_of_tendsto_of_tendsto' hcorr (hf.comp hgap) h
  have hpos : 0 < 2 * (1 - a ^ 2) := by nlinarith [mul_pos ha (sub_pos.mpr ha')]
  exact (not_le_of_gt hpos) hzero

#print axioms stable_moments_and_vanishing_gap
#print axioms no_dimension_independent_modulus

end D5.S3.Quantum.Information.MultiEntropy.TripartiteReplicaStabilityRefutation
