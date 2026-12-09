/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarticPhaseQuery
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarticPhaseQuery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fourth moment gives a sharp operator bound and a calibrated equal-arm realization. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

open Complex MeasureTheory
open scoped ComplexConjugate InnerProductSpace BigOperators Matrix

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseQuery

open QuarticPhaseMask

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- With a shared quarter-turn mask, the only surviving off-diagonal term
through four steps pairs the extreme degree coefficients. A physical
binary observable is represented by a Hermitian contraction. -/
theorem fourth_response_upper (a b : E) (readout : E →L[ℂ] E) (Δ : ℂ)
    (contraction : ‖readout‖ ≤ 1) (energy : ‖a‖^2 + ‖b‖^2 ≤ 1) :
    |2 * (Δ * ⟪a, readout b⟫_ℂ).re| ≤ ‖Δ‖ := by
  have hb : ‖readout b‖ ≤ ‖b‖ :=
    (readout.le_opNorm b).trans (by simpa using mul_le_mul_of_nonneg_right contraction (norm_nonneg b))
  have hinner : ‖⟪a, readout b⟫_ℂ‖ ≤ ‖a‖ * ‖b‖ :=
    (norm_inner_le_norm a (readout b)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg a))
  have pair_bound : 2 * (‖a‖ * ‖b‖) ≤ 1 := by
    nlinarith only [sq_nonneg (‖a‖ - ‖b‖), energy]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * ‖Δ * ⟪a, readout b⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (‖Δ‖ * (‖a‖ * ‖b‖)) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (norm_nonneg Δ)) (by norm_num)
    _ = ‖Δ‖ * (2 * (‖a‖ * ‖b‖)) := by ring
    _ ≤ ‖Δ‖ := mul_le_of_le_one_right (norm_nonneg Δ) pair_bound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def probability (μ ν : Measure ℂ) (coeff : Fin 5 → E)
    (obs : E →L[ℂ] E) : ℝ :=
  1/2 + (averageContrast μ ν (fun a b => ⟪coeff b, obs (coeff a)⟫_ℂ)).re / 4

/-- The common quarter-turn mask makes every normalized three-query strategy uninformative. -/
theorem three_queries (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1) (coeff : Fin 5 → E)
    (obs : E →L[ℂ] E) (degree : coeff 4 = 0) : probability μ ν coeff obs = 1/2 := by
  unfold probability
  rw [averageContrast_eq μ ν uμ uν]
  simp [degree]

/-- The fourth moment difference controls every normalized forward strategy with four queries. -/
theorem four_query_upper (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1) (coeff : Fin 5 → E)
    (obs : E →L[ℂ] E) (selfAdjoint : ∀ x y, ⟪x, obs y⟫_ℂ = ⟪obs x, y⟫_ℂ)
    (contraction : ‖obs‖ ≤ 1) (energy : ∑ a : Fin 5, ‖coeff a‖^2 = 1) :
    probability μ ν coeff obs ≤ 1/2 + ‖fourthMoment ν - fourthMoment μ‖ / 4 := by
  unfold probability
  rw [averageContrast_eq μ ν uμ uν]
  let Δ := fourthMoment ν - fourthMoment μ
  have hsym : ⟪coeff 4, obs (coeff 0)⟫_ℂ = conj ⟪coeff 0, obs (coeff 4)⟫_ℂ := by
    rw [selfAdjoint (coeff 4) (coeff 0)]
    exact (inner_conj_symm (𝕜 := ℂ) (obs (coeff 4)) (coeff 0)).symm
  rw [hsym, ← map_mul (starRingEnd ℂ) Δ ⟪coeff 0, obs (coeff 4)⟫_ℂ]
  have pair : ‖coeff 0‖^2 + ‖coeff 4‖^2 ≤ 1 := by
    have h : (∑ a ∈ ({0,4} : Finset (Fin 5)), ‖coeff a‖^2) ≤ ∑ a : Fin 5, ‖coeff a‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => sq_nonneg _)
    rw [energy, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 4)] at h
    exact h
  have h := fourth_response_upper (coeff 0) (coeff 4) obs Δ contraction pair
  simp only [add_re, conj_re]
  have := le_of_abs_le h
  change 2 * (Δ * ⟪coeff 0, obs (coeff 4)⟫_ℂ).re ≤ ‖Δ‖ at this
  change 1/2 + ((Δ * ⟪coeff 0, obs (coeff 4)⟫_ℂ).re + (Δ * ⟪coeff 0, obs (coeff 4)⟫_ℂ).re) / 4 ≤
    1/2 + ‖Δ‖/4
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def amplitude (coeff : Fin 5 → E) (z : ℂ) : E :=
  ∑ a : Fin 5, z^a.val • coeff a

private noncomputable def maskedReadout (coeff : Fin 5 → E) (A : E →L[ℂ] E) (z : ℂ) : ℂ :=
  (∑ k : Fin 4, ⟪amplitude coeff (I^k.val*z), A (amplitude coeff (I^k.val*z))⟫_ℂ) / 4

private theorem readout_expansion (coeff : Fin 5 → E) (A : E →L[ℂ] E) (z : ℂ) :
    ⟪amplitude coeff z, A (amplitude coeff z)⟫_ℂ =
      ∑ a : Fin 5, ∑ b : Fin 5, (z^a.val * conj (z^b.val)) * ⟪coeff b, A (coeff a)⟫_ℂ := by
  unfold amplitude
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem masked_expansion (coeff : Fin 5 → E) (A : E →L[ℂ] E) (z : ℂ) :
    maskedReadout coeff A z =
      ∑ a : Fin 5, ∑ b : Fin 5, pairedMoment a b z * ⟪coeff b, A (coeff a)⟫_ℂ := by
  unfold maskedReadout pairedMoment
  simp_rw [readout_expansion, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  let moment := (I^k.val*z)^a.val * conj ((I^k.val*z)^b.val)
  change (moment * ⟪coeff b, A (coeff a)⟫_ℂ) / 4 =
    (moment / 4) * ⟪coeff b, A (coeff a)⟫_ℂ
  ring

private theorem paired_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (unit : ∀ᵐ z ∂μ, ‖z‖ = 1) (a b : Fin 5) :
    Integrable (pairedMoment a b) μ := by
  apply Integrable.of_bound (C := 1)
  · unfold pairedMoment
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [unit] with z hz
    rw [pairedMoment_eq a b z hz]
    split_ifs <;> simp [norm_pow, hz]

private theorem average_readout (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (unit : ∀ᵐ z ∂μ, ‖z‖=1) (coeff : Fin 5 → E) (A : E →L[ℂ] E) :
    (∫ z, maskedReadout coeff A z ∂μ) =
      ∑ a : Fin 5, ∑ b : Fin 5, maskedMoment μ a b * ⟪coeff b, A (coeff a)⟫_ℂ := by
  simp_rw [masked_expansion]
  have h (a b : Fin 5) : Integrable
      (fun z => pairedMoment a b z * ⟪coeff b, A (coeff a)⟫_ℂ) μ :=
    (paired_integrable μ unit a b).mul_const _
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => h a b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => h a b)]
  apply Finset.sum_congr rfl
  intro b _
  exact integral_mul_const _ _

/-- The operator moment expression equals the equal-prior probability obtained
by averaging the two physical Born readouts with the common quarter-turn mask. -/
theorem probability_eq (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1)
    (coeff : Fin 5 → E) (A : E →L[ℂ] E) :
    probability μ ν coeff A = 1/2 +
      ((∫ z, maskedReadout coeff A z ∂ν) - (∫ z, maskedReadout coeff A z ∂μ)).re / 4 := by
  unfold probability averageContrast
  rw [average_readout ν uν, average_readout μ uμ]
  simp only [sub_mul, Finset.sum_sub_distrib]

abbrev Arms := EuclideanSpace ℂ (Fin 2)

private noncomputable def scale : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

private noncomputable def e₀ : Arms := WithLp.toLp 2 ![scale,0]
private noncomputable def e₄ : Arms := WithLp.toLp 2 ![0,scale]

noncomputable def ramseyCoefficients (a : Fin 5) : Arms :=
  if a = 0 then e₀ else if a = 4 then e₄ else 0

/-- The first Ramsey arm is the constant coefficient. -/
theorem ramsey_coeff_zero (a : Fin 5) : (ramseyCoefficients a) 0 =
    if a = 0 then ((↑(Real.sqrt 2) : ℂ)⁻¹) else 0 := by
  unfold ramseyCoefficients
  split_ifs <;> rfl

/-- The second Ramsey arm carries exactly the fourth coefficient. -/
theorem ramsey_coeff_one (a : Fin 5) : (ramseyCoefficients a) 1 =
    if a = 4 then ((↑(Real.sqrt 2) : ℂ)⁻¹) else 0 := by
  have separated : (0 : Fin 5) ≠ 4 := by
    intro h
    have impossible : (0 : ℕ) = 4 := congrArg Fin.val h
    omega
  unfold ramseyCoefficients
  split_ifs with h₀ h₄
  · exact (separated (h₀.symm.trans h₄)).elim
  all_goals rfl

noncomputable def phaseFor (z : ℂ) : ℂ := if z = 0 then 1 else conj z / (‖z‖ : ℂ)

theorem phaseFor_norm (z : ℂ) : ‖phaseFor z‖ = 1 := by
  unfold phaseFor
  by_cases zero : z=0
  · simp [zero]
  · simp [zero, div_self]

private theorem phaseFor_product (z : ℂ) : z * phaseFor z = (‖z‖ : ℂ) := by
  unfold phaseFor
  by_cases zero : z=0
  · simp [zero]
  · rw [ite_eq_right zero, ← mul_div_assoc, mul_conj, ← Complex.sq_norm, ofReal_pow]
    have h : (↑‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr zero)
    field_simp [h]

private noncomputable def readoutLinear (p : ℂ) : Arms →ₗ[ℂ] Arms where
  toFun x := WithLp.toLp 2 ![p*x 1,conj p*x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

noncomputable def readout (p : ℂ) : Arms →L[ℂ] Arms := (readoutLinear p).toContinuousLinearMap

private theorem readout_apply₀ (p : ℂ) (x : Arms) : readout p x 0 = p * x 1 := rfl
private theorem readout_apply₁ (p : ℂ) (x : Arms) : readout p x 1 = conj p * x 0 := rfl

private theorem equal_norm (p : ℂ) (unit : ‖p‖=1) (x : Arms) : ‖readout p x‖ = ‖x‖ := by
  have h : ‖readout p x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      readout_apply₀, readout_apply₁, norm_mul, norm_mul, norm_conj, unit, one_mul, one_mul, add_comm]
  nlinarith only [h, norm_nonneg (readout p x), norm_nonneg x]

theorem readout_contraction (p : ℂ) (unit : ‖p‖=1) : ‖readout p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [equal_norm p unit, one_mul]

theorem readout_symmetric (p : ℂ) (x y : Arms) : ⟪x, readout p y⟫_ℂ = ⟪readout p x,y⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, readout_apply₀, readout_apply₁]
  change (p * y 1) * conj (x 0) + (conj p * y 0) * conj (x 1) =
    y 0 * conj (p * x 1) + y 1 * conj (conj p * x 0)
  simp only [map_mul, starRingEnd_self_apply]
  ring

private theorem scale_sq : scale^2=2⁻¹ := by
  unfold scale
  rw [inv_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]

private theorem conj_scale : conj scale = scale := by simp [scale]

private theorem upper_inner (p : ℂ) : ⟪ramseyCoefficients 0, readout p (ramseyCoefficients 4)⟫_ℂ = p/2 := by
  have c0 : ramseyCoefficients 0 = e₀ := by simp [ramseyCoefficients]
  have c4 : ramseyCoefficients 4 = e₄ := by norm_num [ramseyCoefficients]
  rw [c0, c4]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    readout_apply₀, readout_apply₁, e₀, e₄]
  change (p*scale) * conj scale + (conj p*0) * conj 0 = p/2
  rw [conj_scale, mul_zero, zero_mul, add_zero]
  calc
    _ = p * scale^2 := by ring
    _ = _ := by rw [scale_sq, div_eq_mul_inv]

private theorem lower_inner (p : ℂ) : ⟪ramseyCoefficients 4, readout p (ramseyCoefficients 0)⟫_ℂ = conj (p/2) := by
  rw [readout_symmetric, ← inner_conj_symm (𝕜 := ℂ), upper_inner]

/-- The equal-arm four-pass Ramsey strategy attains the bound with a phase-aligned binary readout. -/
theorem attains (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (uμ : ∀ᵐ z ∂μ, ‖z‖=1) (uν : ∀ᵐ z ∂ν, ‖z‖=1) :
    let delta := fourthMoment ν - fourthMoment μ
    probability μ ν ramseyCoefficients (readout (phaseFor delta)) = 1/2 + ‖delta‖/4 := by
  intro delta
  unfold probability
  rw [averageContrast_eq μ ν uμ uν, upper_inner, lower_inner]
  change 1/2 + (delta*(phaseFor delta/2) + conj delta * conj (phaseFor delta/2)).re/4 = _
  rw [← map_mul]
  have aux : delta * (phaseFor delta/2) = (↑(‖delta‖/2 : ℝ) : ℂ) := by
    rw [← mul_div_assoc, phaseFor_product, ofReal_div, ofReal_ofNat]
  rw [aux]
  simp only [conj_ofReal, add_re, ofReal_re]
  ring

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseQuery
