/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularForwardDiscrimination
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularForwardDiscrimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two actual clocked angular preparations have the sharp masked four-call discrimination probability. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthMoment
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ForwardQueries
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseQuery

set_option autoImplicit false

open Complex MeasureTheory Polynomial
open scoped InnerProductSpace BigOperators ComplexConjugate
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration (clockVisibility)

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularForwardDiscrimination

open Observability AngularFourthTable AngularFourthMoment QuarticPhaseMask QuarticPhaseQuery

section CircuitExpansion

variable {ι : Type*} [Fintype ι] {q : ℕ}

noncomputable def coefficients (c : ForwardCircuit ι q) (a : Fin 5) (i : ι) : ℂ :=
  (c.amplitudePolynomial i).coeff a.val

theorem expand (c : ForwardCircuit ι q) (queries : q ≤ 4) (z : ℂ) (i : ι) :
    c.amplitudes z i = ∑ a : Fin 5, z^a.val * coefficients c a i := by
  rw [← c.amplitude_eval, Polynomial.eval_eq_sum_range' ((c.amplitude_degree i).trans_lt
    (show q < 5 by omega))]
  change (∑ a ∈ Finset.range 5, (c.amplitudePolynomial i).coeff a * z^a) =
    ∑ a : Fin 5, z^a.val * (c.amplitudePolynomial i).coeff a.val
  rw [Finset.sum_range]
  simp only [mul_comm]

theorem coefficient_zero (c : ForwardCircuit ι q) (a : Fin 5) (i : ι) (h : q < a.val) :
    coefficients c a i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((c.amplitude_degree i).trans_lt h)

theorem normalized_coefficients (c : ForwardCircuit ι q) (queries : q ≤ 4)
    (unit : ∀ z : ℂ, ‖z‖ = 1 → ∑ i, normSq (c.amplitudes z i) = 1) :
    ∑ a : Fin 5, ∑ i, normSq (coefficients c a i) = 1 := by
  apply QuarticPhaseMask.coefficient_energy
  intro z hz
  simpa only [← expand c queries] using unit z hz

end CircuitExpansion

section CircuitMeasurement

variable {ι : Type*} [Fintype ι] {q : ℕ}

noncomputable def coeff (c : ForwardCircuit ι q) (a : Fin 5) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (coefficients c a)

private theorem coeff_four_zero (c : ForwardCircuit ι q) (queries : q < 4) : coeff c 4 = 0 := by
  ext i
  exact coefficient_zero c 4 i queries

private theorem coeff_energy (c : ForwardCircuit ι q) (queries : q ≤ 4)
    (unit : ∀ z : ℂ, ‖z‖=1 → ∑ i, normSq (c.amplitudes z i) = 1) :
    ∑ a : Fin 5, ‖coeff c a‖^2 = 1 := by
  simpa only [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, coeff] using
    normalized_coefficients c queries unit

/-- A phase-independent binary readout has no signal from at most three forward queries. -/
theorem normalized_short_circuit (c : ForwardCircuit ι q) (queries : q < 4)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1)
    (obs : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    probability μ ν (coeff c) obs = 1/2 :=
  three_queries μ ν uμ uν (coeff c) obs (coeff_four_zero c queries)

/-- The sharp fourth-moment upper bound applies to the actual forward circuit. -/
theorem normalized_four_circuit (c : ForwardCircuit ι q) (queries : q ≤ 4)
    (unit : ∀ z : ℂ, ‖z‖=1 → ∑ i, normSq (c.amplitudes z i) = 1)
    (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1)
    (obs : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (selfAdjoint : ∀ x y, ⟪x, obs y⟫_ℂ = ⟪obs x,y⟫_ℂ) (contraction : ‖obs‖ ≤ 1) :
    probability μ ν (coeff c) obs ≤ 1/2 + ‖fourthMoment ν-fourthMoment μ‖/4 :=
  four_query_upper μ ν uμ uν (coeff c) obs selfAdjoint contraction (coeff_energy c queries unit)

end CircuitMeasurement

abbrev Arms := QuarticPhaseQuery.Arms

/-- An admissible circuit has a normalized preparation and a norm-preserving
control after every oracle call. -/
def physical {ι : Type*} [Fintype ι] : {q : ℕ} → ForwardCircuit ι q → Prop
  | _, .prepare initial => (∑ i, normSq (initial i)) = 1
  | _, .step prev _ control =>
    physical prev ∧ ∀ v : ι → ℂ,
      (∑ i, normSq (control.mulVec v i)) = ∑ i, normSq (v i)

private noncomputable def equalArm : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private noncomputable def identityProbe (initial : Fin 2 → ℂ) (sensitive : Fin 2 → Bool) :
    (q : ℕ) → ForwardCircuit (Fin 2) q
  | 0 => .prepare initial
  | q + 1 => .step (identityProbe initial sensitive q) sensitive 1

private theorem identityProbe_amplitudes (initial : Fin 2 → ℂ) (sensitive : Fin 2 → Bool)
    (q : ℕ) (i : Fin 2) (z : ℂ) :
    (identityProbe initial sensitive q).amplitudes z i =
      (if sensitive i then z ^ q else 1) * initial i := by
  induction q with
  | zero => simp [identityProbe, ForwardCircuit.amplitudes]
  | succ q previous =>
    simp only [identityProbe, ForwardCircuit.amplitudes, Matrix.one_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, previous]
      cases sensitive i <;> simp [pow_succ, mul_comm, mul_left_comm]
    · intro j _ h
      simp [Ne.symm h]
    · intro absent
      exact (absent (Finset.mem_univ i)).elim

private noncomputable def ramseyCircuit : ForwardCircuit (Fin 2) 4 :=
  identityProbe (fun _ => equalArm) (fun i => decide (i = 1)) 4

private theorem ramsey_amplitudes (z : ℂ) (i : Fin 2) :
    ramseyCircuit.amplitudes z i = (if i = 1 then z ^ 4 else 1) * equalArm := by
  simp only [ramseyCircuit, identityProbe_amplitudes, decide_eq_true_eq]

private theorem endpoint_poly (i : Fin 2) :
    ramseyCircuit.amplitudePolynomial i = if i=1 then C equalArm * X^4 else C equalArm := by
  apply Polynomial.funext
  intro z
  rw [ForwardCircuit.amplitude_eval, ramsey_amplitudes]
  by_cases h : i = 1
  · rw [ite_eq_left h, ite_eq_left h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_comm]
  · rw [ite_eq_right h, ite_eq_right h, Polynomial.eval_C, one_mul]

private theorem exact_coeffs :
    coeff ramseyCircuit = QuarticPhaseQuery.ramseyCoefficients := by
  funext a
  ext i
  have val_zero : a.val = 0 ↔ a = 0 := ⟨fun h => Fin.ext h, fun h => by subst a; rfl⟩
  have val_four : a.val = 4 ↔ a = 4 := ⟨fun h => Fin.ext h, fun h => by subst a; rfl⟩
  change (ramseyCircuit.amplitudePolynomial i).coeff a.val = _
  rw [endpoint_poly]
  fin_cases i
  · change (if (0 : Fin 2) = 1 then C equalArm * X^4 else C equalArm).coeff a.val =
      (QuarticPhaseQuery.ramseyCoefficients a) 0
    rw [ite_eq_right (Fin.zero_ne_one : (0 : Fin 2) ≠ 1), Polynomial.coeff_C, ramsey_coeff_zero]
    by_cases h : a = 0
    · rw [ite_eq_left (val_zero.mpr h), ite_eq_left h]
      rfl
    · rw [ite_eq_right (fun eq => h (val_zero.mp eq)), ite_eq_right h]
  · change (if (1 : Fin 2) = 1 then C equalArm * X^4 else C equalArm).coeff a.val =
      (QuarticPhaseQuery.ramseyCoefficients a) 1
    rw [ite_eq_left (rfl : (1 : Fin 2) = 1), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ramsey_coeff_one]
    by_cases h : a = 4
    · have eq := val_four.mpr h
      rw [ite_eq_left eq]
      rw [ite_eq_left h, mul_one]
      all_goals rfl
    · have ne : a.val ≠ 4 := fun equality => h (val_four.mp equality)
      rw [ite_eq_right ne]
      rw [ite_eq_right h, mul_zero]

private theorem normSq_equalArm : normSq equalArm = 1/2 := by
  rw [normSq_eq_norm_sq, equalArm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num), one_div]

private theorem identityProbe_physical (initial : Fin 2 → ℂ) (sensitive : Fin 2 → Bool)
    (initial_unit : (∑ i, normSq (initial i)) = 1) (q : ℕ) :
    physical (identityProbe initial sensitive q) := by
  induction q with
  | zero => exact initial_unit
  | succ q ih =>
    refine ⟨ih, fun v => ?_⟩
    rw [Matrix.one_mulVec]

private theorem ramsey_physical : physical ramseyCircuit :=
  identityProbe_physical _ _ (by rw [Fin.sum_univ_two]; norm_num [normSq_equalArm]) 4

private theorem unit (z : ℂ) (hz : ‖z‖=1) :
    (∑ i : Fin 2, normSq (ramseyCircuit.amplitudes z i)) = 1 := by
  rw [Fin.sum_univ_two, ramsey_amplitudes, ramsey_amplitudes]
  simp [normSq_mul, normSq_eq_norm_sq z, hz, normSq_equalArm, map_pow]
  norm_num

/-- The canonical equal-arm forward circuit attains the optimal value at four queries. -/
theorem physical_attainment (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1) :
    ∃ c : ForwardCircuit (Fin 2) 4, physical c ∧
      (∀ z : ℂ, ‖z‖=1 → (∑ i, normSq (c.amplitudes z i)) = 1) ∧
      probability μ ν (coeff c)
        (QuarticPhaseQuery.readout (QuarticPhaseQuery.phaseFor (fourthMoment ν-fourthMoment μ))) =
      1/2 + ‖fourthMoment ν-fourthMoment μ‖/4 := by
  refine ⟨ramseyCircuit, ramsey_physical, unit, ?_⟩
  rw [exact_coeffs]
  exact QuarticPhaseQuery.attains μ ν uμ uν

private theorem actual_difference (t : ℝ) :
    fourthMoment (law shuffled t) - fourthMoment (law held t) = contrast * ↑(clockVisibility (4*t)) := by
  rw [fourth_moment_law shuffled t shuffled_nonnegative, fourth_moment_law held t held_nonnegative,
    (actual_fourth_moments t).1, (actual_fourth_moments t).2, sub_zero]

/-- Under a common quarter-turn mask, the two actual angular preparations have
no forward-query discrimination advantage below four queries, and the calibrated
four-pass circuit attains the displayed sharp value. -/
theorem actual_optimal_forward_discrimination (t : ℝ) :
    let μ := law held t
    let ν := law shuffled t
    let best := 1/2 + ‖contrast * ↑(clockVisibility (4*t))‖/4
    (∀ {ι : Type} [Fintype ι] {q : ℕ} (c : ForwardCircuit ι q), q < 4 →
      ∀ A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
        probability μ ν (coeff c) A = 1/2) ∧
    (∀ {ι : Type} [Fintype ι] {q : ℕ} (c : ForwardCircuit ι q), q ≤ 4 →
      (∀ z : ℂ, ‖z‖=1 → ∑ i, normSq (c.amplitudes z i) = 1) →
      ∀ A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
        (∀ x y, ⟪x, A y⟫_ℂ = ⟪A x,y⟫_ℂ) → ‖A‖ ≤ 1 →
        probability μ ν (coeff c) A ≤ best) ∧
    (∃ (c : ForwardCircuit (Fin 2) 4) (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      physical c ∧
      (∀ z : ℂ, ‖z‖=1 → ∑ i, normSq (c.amplitudes z i) = 1) ∧
      (∀ x y, ⟪x, A y⟫_ℂ = ⟪A x,y⟫_ℂ) ∧ ‖A‖ ≤ 1 ∧
      probability μ ν (coeff c) A = best) := by
  have mp : IsProbabilityMeasure (law held t) := probability_law held t held_nonnegative held_total
  have np : IsProbabilityMeasure (law shuffled t) := probability_law shuffled t shuffled_nonnegative shuffled_total
  have m := unit_law held t
  have n := unit_law shuffled t
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro ι inst q circuit small A
    exact normalized_short_circuit circuit small _ _ m n A
  · intro ι inst q circuit size normalize A symmetry norm
    rw [← actual_difference t]
    exact normalized_four_circuit circuit size normalize _ _ m n A symmetry norm
  · obtain ⟨c,admissible,normC,value⟩ := physical_attainment _ _ m n
    let p := QuarticPhaseQuery.phaseFor (fourthMoment (law shuffled t)-fourthMoment (law held t))
    refine ⟨c,QuarticPhaseQuery.readout p,admissible,normC,QuarticPhaseQuery.readout_symmetric p,?_,?_⟩
    · exact QuarticPhaseQuery.readout_contraction p (QuarticPhaseQuery.phaseFor_norm _)
    · rw [← actual_difference t]
      exact value

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularForwardDiscrimination
