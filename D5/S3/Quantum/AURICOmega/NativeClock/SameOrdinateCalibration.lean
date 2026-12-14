/- GID: D5/S3/Quantum/AURICOmega/NativeClock/SameOrdinateCalibration
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Calibration of prime-pair gate labels read on the same occurrence. -/

import D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence
import D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
import D5.S3.Constants.Irrationality.LogPrimeRatioIrrationality

/-!
Omega original.

The multiplicity count normalizes the fixed-base scores to zero at every
nonconstant mode. The half-open phase labels give the product and diagonal
limiting laws. Independent draws between stages give the endpoint optima.
-/

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate NNReal ENNReal Quaternion
open D5.S3.Fourier.Asymptotics.Torus.FrequencyConvergence
open D5.S3.Constants.Irrationality.LogPrimeRatioIrrationality
open D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation (realEndpoint)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (axisI)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NativeClock.SameOrdinateCalibration

open Real

section Frequencies

/-- The two phase readings of the same real ordinate at primes 2 and 3. -/
def primePairPhase (t : ℝ) : UnitAddTorus (Fin 2) :=
  ![↑(t * log 2 / (2 * π)), ↑(t * log 3 / (2 * π))]

/-- The positive real base representing this Fourier mode in the fixed-base phase sum. -/
def primePairMode (k : Fin 2 → ℤ) : ℝ := (2 : ℝ) ^ k 0 * (3 : ℝ) ^ k 1

theorem primePairMode_pos (k : Fin 2 → ℤ) : 0 < primePairMode k := by
  unfold primePairMode
  positivity

theorem log_primePairMode (k : Fin 2 → ℤ) :
    log (primePairMode k) = (k 0 : ℝ) * log 2 + (k 1 : ℝ) * log 3 := by
  simp only [primePairMode, log_mul (by positivity : ((2 : ℝ) ^ k 0) ≠ 0)
    (by positivity : ((3 : ℝ) ^ k 1) ≠ 0), log_zpow]

theorem primePairMode_ne_one {k : Fin 2 → ℤ} (hk : k ≠ 0) : primePairMode k ≠ 1 := by
  intro hbase
  have hmode := log_primePairMode k
  rw [hbase, log_one] at hmode
  have hlog2 : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  by_cases hn : k 1 = 0
  · have hm : k 0 = 0 := by
      have hprod : (k 0 : ℝ) * log 2 = 0 := by simpa [hn] using hmode.symm
      exact_mod_cast (mul_eq_zero.mp hprod).resolve_right hlog2
    exact hk (by ext i; fin_cases i <;> assumption)
  · have hn' : (k 1 : ℝ) ≠ 0 := by exact_mod_cast hn
    have he : log 3 / log 2 = -(k 0 : ℝ) / (k 1 : ℝ) := by
      field_simp [hlog2,hn']
      linarith only [hmode]
    apply irrational_log_three_div_log_two
    refine ⟨-(k 0 : ℚ) / (k 1 : ℚ), ?_⟩
    push_cast
    exact he.symm

theorem mFourier_primePairPhase (k : Fin 2 → ℤ) (t : ℝ) :
    UnitAddTorus.mFourier k (primePairPhase t) =
      Complex.exp ((t : ℂ) * Complex.I * (log (primePairMode k) : ℂ)) := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
  simp only [primePairPhase, Matrix.cons_val_zero, Matrix.cons_val_one,
    fourier_coe_apply, ← Complex.exp_add, log_primePairMode]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp [hp]

end Frequencies

section Normalization

private theorem height_over_count_tendsto_zero {count : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto (fun t : ℝ => count t / (t * log t)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => t / count t) atTop (𝓝 0) := by
  have hInv := hN.inv₀ hc.ne'
  have hLog := tendsto_inv_atTop_zero.comp tendsto_log_atTop
  have hprod := hInv.mul hLog
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hl := (log_pos ht).ne'
  dsimp only [Function.comp_apply]
  by_cases hcount : count t = 0
  · simp [hcount]
  · field_simp [hcount,hl]

/-- Replacing the height denominator by the multiplicity count kills every bounded-height mode. -/
theorem tendsto_frequency_div_count {score : ℝ → ℂ} {count : ℝ → ℝ} {c : ℝ} {A : ℂ}
    (hc : 0 < c) (hN : Tendsto (fun t : ℝ => count t / (t * log t)) atTop (𝓝 c))
    (hF : Tendsto (fun t => score t / (t : ℂ)) atTop (𝓝 A)) :
    Tendsto (fun t => score t / (count t : ℂ)) atTop (𝓝 0) := by
  have hB := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (height_over_count_tendsto_zero hc hN)
  have hzero : (A * (↑(0 : ℝ) : ℂ)) = 0 := by simp
  rw [← hzero]
  refine (hF.mul hB).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change score t / (t : ℂ) * ((t / count t : ℝ) : ℂ) = _
  rw [Complex.ofReal_div]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  by_cases hcount : (count t : ℂ) = 0
  · simp [hcount]
  · field_simp [hcount,ht']

end Normalization

section Multiplicity

variable {ι X : Type*} [MeasurableSpace X]

/-- Count sampled points with their multiplicities, including coincidences under observation. -/
def countingMeasure (s : Finset ι) (weight : ι → ℕ) (point : ι → X) : FiniteMeasure X := by
  refine ⟨∑ i ∈ s, (weight i : ℝ≥0∞) • Measure.dirac (point i), ⟨?_⟩⟩
  rw [Measure.finsetSum_apply]
  simp

private theorem countingMeasure_mass (s : Finset ι) (weight : ι → ℕ) (point : ι → X) :
    (countingMeasure s weight point).mass = (∑ i ∈ s, weight i : ℕ) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  change (∑ i ∈ s, (weight i : ℝ≥0∞) • Measure.dirac (point i)) univ = _
  rw [Measure.finsetSum_apply]
  simp

/-- Expectation for uniform sampling from the finite multiset of occurrences. -/
theorem integral_countingMeasure_normalize [Nonempty X] [MeasurableSingletonClass X]
    (s : Finset ι) (weight : ι → ℕ) (point : ι → X) (g : X → ℂ)
    (h : (∑ i ∈ s, weight i) ≠ 0) :
    (∫ z, g z ∂((countingMeasure s weight point).normalize : Measure X)) =
      (∑ i ∈ s, (weight i : ℂ) * g (point i)) / ((∑ i ∈ s, weight i : ℕ) : ℂ) := by
  let μ := countingMeasure s weight point
  have hn : μ ≠ 0 := by
    rw [← FiniteMeasure.mass_nonzero_iff, countingMeasure_mass]
    exact_mod_cast h
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero μ hn, integral_smul_nnreal_measure,
    countingMeasure_mass]
  change ((↑((∑ i ∈ s, weight i : ℕ) : ℝ≥0)⁻¹ : ℝ) •
    ∫ z, g z ∂(∑ i ∈ s, (weight i : ℝ≥0∞) • Measure.dirac (point i))) = _
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (a := point i) (f := g) (by finiteness)).smul_measure (by simp))]
  simp only [integral_smul_measure, ENNReal.toReal_natCast, integral_dirac, Complex.real_smul,
    NNReal.coe_inv, NNReal.coe_natCast, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm]

/-- A label probability is its total multiplicity divided by the full sample size. -/
theorem countingMeasure_normalize_apply [Nonempty X] [MeasurableSingletonClass X]
    (s : Finset ι) (weight : ι → ℕ) (point : ι → X) (event : Set X)
    (h : (∑ i ∈ s, weight i) ≠ 0) [DecidablePred (· ∈ event)] :
    ((countingMeasure s weight point).normalize : Measure X) event =
      (∑ i ∈ s, if point i ∈ event then (weight i : ℝ≥0∞) else 0) /
        ((∑ i ∈ s, weight i : ℕ) : ℝ≥0∞) := by
  let μ := countingMeasure s weight point
  have hn : μ ≠ 0 := by
    rw [← FiniteMeasure.mass_nonzero_iff, countingMeasure_mass]
    exact_mod_cast h
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero μ hn, countingMeasure_mass]
  change (↑((∑ i ∈ s, weight i : ℕ) : ℝ≥0)⁻¹ : ℝ≥0∞) *
    (∑ i ∈ s, (weight i : ℝ≥0∞) • Measure.dirac (point i)) event = _
  rw [Measure.finsetSum_apply]
  have hn' : ((∑ i ∈ s, weight i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast h
  rw [ENNReal.coe_inv hn', ENNReal.coe_natCast, div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : point i ∈ event <;> simp [Measure.dirac_apply, hi]

end Multiplicity

section PairedSample

open Complex

variable {α : Type*}

def cutoffPhaseSum (cut : ℝ → Finset α) (w : α → ℕ) (ordinate : α → ℝ)
    (x H : ℝ) : ℂ :=
  ∑ j ∈ cut H, (w j : ℂ) * exp ((ordinate j : ℂ) * I * (Real.log x : ℂ))

private theorem cutoffPhaseSum_inv (cut : ℝ → Finset α) (w : α → ℕ) (ordinate : α → ℝ)
    (x H : ℝ) : cutoffPhaseSum cut w ordinate x H = conj (cutoffPhaseSum cut w ordinate x⁻¹ H) := by
  simp only [cutoffPhaseSum, map_sum, map_mul, map_natCast, ← exp_conj, conj_ofReal, conj_I,
    Real.log_inv, ofReal_neg, map_neg]
  congr 1 with j
  congr 2
  ring

/-- A fixed-base phase limit and a multiplicity counting asymptotic give the limiting
paired label law for the two clocks read on the same occurrence. -/
theorem sampleMeasure_tendsto {cut : ℝ → Finset α} {w : α → ℕ} {ordinate : α → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hcount : Tendsto (fun H : ℝ => ((∑ j ∈ cut H, w j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 C))
    (hfixed : ∀ x : ℝ, 1 < x → ∃ A : ℂ,
      Tendsto (fun H : ℝ => cutoffPhaseSum cut w ordinate x H / (H : ℂ)) atTop (𝓝 A)) :
    Tendsto (fun H => (countingMeasure (cut H) w (primePairPhase ∘ ordinate)).normalize)
      atTop (𝓝 (uniformTorus (Fin 2))) := by
  have hpositive : ∀ᶠ H : ℝ in atTop, (∑ j ∈ cut H, w j) ≠ 0 := by
    filter_upwards [hcount.eventually (lt_mem_nhds hC)] with H hp
    intro hz
    simp [hz] at hp
  apply (tendsto_iff_fourier _).mpr
  intro k hk
  let x := primePairMode k
  have hx : 0 < x := primePairMode_pos k
  have hne : x ≠ 1 := primePairMode_ne_one hk
  have hphase : ∃ A : ℂ, Tendsto (fun H : ℝ => cutoffPhaseSum cut w ordinate x H / (H : ℂ)) atTop (𝓝 A) := by
    rcases lt_or_gt_of_ne hne with hsmall | hlarge
    · obtain ⟨A,hA⟩ := hfixed x⁻¹ ((one_lt_inv₀ hx).mpr hsmall)
      refine ⟨conj A, ((continuous_conj.tendsto A).comp hA).congr' ?_⟩
      refine Eventually.of_forall fun H => ?_
      change conj (cutoffPhaseSum cut w ordinate x⁻¹ H / (H : ℂ)) = _
      rw [map_div₀, conj_ofReal, ← cutoffPhaseSum_inv]
    · exact hfixed x hlarge
  obtain ⟨A,hA⟩ := hphase
  refine (tendsto_frequency_div_count hC hcount hA).congr' ?_
  filter_upwards [hpositive] with H hn
  rw [integral_countingMeasure_normalize (cut H) w (primePairPhase ∘ ordinate) _ hn]
  simp only [Function.comp_apply, cutoffPhaseSum, x, mFourier_primePairPhase, ofReal_natCast]

end PairedSample

section GateLabels

variable {α : Type*}

/-- Half-open bin index of a prime phase, in the manuscript's lexicographic label order. -/
def phaseLabel (r t : ℝ) : ℤ := ⌊8 * Int.fract (t * Real.log r / (2 * Real.pi))⌋

private theorem eventually_weighted_count_ne_zero {cut : ℝ → Finset α} {w : α → ℕ} {C : ℝ}
    (hC : 0 < C)
    (hcount : Tendsto (fun H : ℝ => ((∑ j ∈ cut H, w j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 C)) :
    ∀ᶠ H : ℝ in atTop, (∑ j ∈ cut H, w j) ≠ 0 := by
  filter_upwards [hcount.eventually (lt_mem_nhds hC)] with H hp
  intro hz
  simp [hz] at hp

/-- Two different clocks read on one occurrence become independent and uniform.
Reading the first clock twice gives a uniform diagonal law. -/
theorem sameOccurrence_label_limits {cut : ℝ → Finset α} {w : α → ℕ} {ordinate : α → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hcount : Tendsto (fun H : ℝ => ((∑ j ∈ cut H, w j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 C))
    (hfixed : ∀ x : ℝ, 1 < x → ∃ A : ℂ,
      Tendsto (fun H : ℝ => cutoffPhaseSum cut w ordinate x H / (H : ℂ)) atTop (𝓝 A))
    (b c : Fin 8) :
    Tendsto (fun H : ℝ =>
      (∑ j ∈ cut H, if phaseLabel 2 (ordinate j) = b.val ∧ phaseLabel 3 (ordinate j) = c.val
        then (w j : ℝ≥0∞) else 0) / ((∑ j ∈ cut H, w j : ℕ) : ℝ≥0∞)) atTop (𝓝 (1/64)) ∧
    Tendsto (fun H : ℝ =>
      (∑ j ∈ cut H, if phaseLabel 2 (ordinate j) = b.val ∧ phaseLabel 2 (ordinate j) = c.val
        then (w j : ℝ≥0∞) else 0) / ((∑ j ∈ cut H, w j : ℕ) : ℝ≥0∞)) atTop
      (𝓝 (if b = c then 1/8 else 0)) := by
  classical
  have hμ := sampleMeasure_tendsto hC hcount hfixed
  have hpositive := eventually_weighted_count_ne_zero hC hcount
  constructor
  · refine (tendsto_pairedArc hμ b c).congr' ?_
    filter_upwards [hpositive] with H hn
    rw [countingMeasure_normalize_apply (cut H) w (primePairPhase ∘ ordinate) (pairedArc b c) hn]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hmem : primePairPhase (ordinate j) ∈ pairedArc b c ↔
        phaseLabel 2 (ordinate j) = b.val ∧ phaseLabel 3 (ordinate j) = c.val := by
      simp only [pairedArc, mem_inter_iff, mem_preimage, primePairPhase, Matrix.cons_val_zero,
        Matrix.cons_val_one, eighthArc_iff_floor, phaseLabel]
    simp only [Function.comp_apply, hmem]
  · by_cases hbc : b = c
    · subst c
      simp only [and_self]
      have hmarg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        _ (uniformTorus (Fin 2)) hμ (continuous_apply (0 : Fin 2))
      have hHaar : (uniformTorus (Fin 2)).map (fun z => z (0 : Fin 2)) = uniformCircle := by
        apply Subtype.ext
        exact (measurePreserving_eval (fun _ : Fin 2 => (uniformCircle : Measure UnitAddCircle)) 0).map_eq
      rw [hHaar] at hmarg
      refine (tendsto_firstArc hmarg b).congr' ?_
      filter_upwards [hpositive] with H hn
      rw [countingMeasure_normalize_apply (cut H) w (primePairPhase ∘ ordinate) _ hn]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hmem : primePairPhase (ordinate j) ∈ (fun z => z 0) ⁻¹' eighthArc b ↔
          phaseLabel 2 (ordinate j) = b.val := by
        simp only [mem_preimage, primePairPhase, Matrix.cons_val_zero, eighthArc_iff_floor, phaseLabel]
      simp only [Function.comp_apply, hmem]
    · simp only [ite_eq_right hbc]
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' (Eventually.of_forall fun H => ?_)
      have hz (j : α) : ¬(phaseLabel 2 (ordinate j) = b.val ∧ phaseLabel 2 (ordinate j) = c.val) := by
        intro ⟨hb,hc⟩
        exact hbc (Fin.ext (by exact_mod_cast hb.symm.trans hc))
      simp [hz]

end GateLabels

section RouteLimits

variable {α : Type*}

/-- The empirical probability of a pair of labels read on one occurrence. -/
def empiricalPairLaw (cut : ℝ → Finset α) (w : α → ℕ) (ordinate : α → ℝ)
    (r : ℝ) (H : ℝ) (b : Fin 8 × Fin 8) : ℝ := by
  classical
  exact ((∑ j ∈ cut H, if phaseLabel 2 (ordinate j) = b.1.val ∧ phaseLabel r (ordinate j) = b.2.val
      then (w j : ℝ≥0∞) else 0) / ((∑ j ∈ cut H, w j : ℕ) : ℝ≥0∞)).toReal

private theorem empiricalPairLaw_distinct {cut : ℝ → Finset α} {w : α → ℕ} {ordinate : α → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hcount : Tendsto (fun H : ℝ => ((∑ j ∈ cut H, w j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 C))
    (hfixed : ∀ x : ℝ, 1 < x → ∃ A : ℂ,
      Tendsto (fun H : ℝ => cutoffPhaseSum cut w ordinate x H / (H : ℂ)) atTop (𝓝 A))
    (b : Fin 8 × Fin 8) : Tendsto (fun H => empiricalPairLaw cut w ordinate 3 H b) atTop (𝓝 (1/64)) := by
  have h := (sameOccurrence_label_limits hC hcount hfixed b.1 b.2).1
  have hc : (1/64 : ℝ≥0∞) ≠ ⊤ := by simp
  simpa [empiricalPairLaw, Function.comp_def, ENNReal.toReal_div] using (ENNReal.tendsto_toReal hc).comp h

private theorem empiricalPairLaw_repeated {cut : ℝ → Finset α} {w : α → ℕ} {ordinate : α → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hcount : Tendsto (fun H : ℝ => ((∑ j ∈ cut H, w j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 C))
    (hfixed : ∀ x : ℝ, 1 < x → ∃ A : ℂ,
      Tendsto (fun H : ℝ => cutoffPhaseSum cut w ordinate x H / (H : ℂ)) atTop (𝓝 A))
    (b : Fin 8) : Tendsto (fun H => empiricalPairLaw cut w ordinate 2 H (b,b)) atTop (𝓝 (1/8)) := by
  have h := (sameOccurrence_label_limits hC hcount hfixed b b).2
  simp only [ite_true] at h
  have hc : (1/8 : ℝ≥0∞) ≠ ⊤ := by simp
  simpa [empiricalPairLaw, Function.comp_def, ENNReal.toReal_div] using (ENNReal.tendsto_toReal hc).comp h

/-- Complete projective endpoint observations and two reset observations at 1 and I attain
both limiting success probabilities for the multiplicity-weighted experiment. -/
theorem sameOrdinate_endpoint_limits {cut : ℝ → Finset α} {w : α → ℕ} {ordinate : α → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hcount : Tendsto (fun H : ℝ => ((∑ j ∈ cut H, w j : ℕ) : ℝ) / (H * Real.log H))
      atTop (𝓝 C))
    (hfixed : ∀ x : ℝ, 1 < x → ∃ A : ℂ,
      Tendsto (fun H : ℝ => cutoffPhaseSum cut w ordinate x H / (H : ℂ)) atTop (𝓝 A)) :
    let w₂₃ := empiricalPairLaw cut w ordinate 3
    let w₂ (H : ℝ) (b : Fin 8) := empiricalPairLaw cut w ordinate 2 H (b,b)
    Tendsto (fun H => optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
      realEndpoint) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => optimalSuccess (pairOnce (w₂₃ H)) (pairTwice (w₂₃ H))
      (observeResetPair ∘ realEndpoint)) atTop (𝓝 (7/8)) ∧
    Tendsto (fun H => optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => realEndpoint (i,i))) atTop (𝓝 (3/4)) ∧
    Tendsto (fun H => optimalSuccess (sideOnce (w₂ H)) (sideTwice (w₂ H))
      (fun i => observeResetPair (realEndpoint (i,i)))) atTop (𝓝 (3/4)) := by
  refine ⟨distinctClock_endpoint_success (empiricalPairLaw_distinct hC hcount hfixed)
      realEndpoint decodeFullRealEndpoint (fun i => by simpa only [detectAxisSide_resetReadouts] using decodeFullRealEndpoint_eq i),
    distinctClock_endpoint_success (empiricalPairLaw_distinct hC hcount hfixed)
      (observeResetPair ∘ realEndpoint) decodeResetPair (fun i => by
        change decodeFullRealEndpoint (realEndpoint i) = _
        simpa only [detectAxisSide_resetReadouts] using decodeFullRealEndpoint_eq i),
    repeatedClock_endpoint_success (empiricalPairLaw_repeated hC hcount hfixed)
      (fun i => realEndpoint (i,i)) decodeFullRealEndpoint (fun i => by simpa only [detectAxisSide_resetReadouts] using decodeFullRealEndpoint_eq (i,i)),
    repeatedClock_endpoint_success (empiricalPairLaw_repeated hC hcount hfixed)
      (fun i => observeResetPair (realEndpoint (i,i))) decodeResetPair (fun i => by
        change decodeFullRealEndpoint (realEndpoint (i,i)) = _
        simpa only [detectAxisSide_resetReadouts] using decodeFullRealEndpoint_eq (i,i))⟩

end RouteLimits

end D5.S3.Quantum.AURICOmega.NativeClock.SameOrdinateCalibration
