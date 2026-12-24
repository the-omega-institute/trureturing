/- GID: D5/S3/Quantum/AURICOmega/Products/HausdorffMomentInterval
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/HausdorffMomentInterval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Hausdorff moment theorem on [-1,1], existence and uniqueness. -/

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The Hausdorff moment theorem on the interval `[-1, 1]`.

For a real sequence `m` the weights
`momentWeight m N s = ∑ i ≤ N - s, ∑ j ≤ s, C(N - s, i) C(s, j) (-1) ^ j m (i + j)` are the values
at `(1 + X) ^ (N - s) (1 - X) ^ s` of the linear functional on polynomials that sends `X ^ k` to
`m k`. The sequence `m` is the moment sequence of a finite measure carried by `[-1, 1]` exactly
when all weights with `s ≤ N` are nonnegative, and this measure is unique. It is a probability
measure exactly when `m 0 = 1`.

The measure is a weak limit point of the discrete measures `approximant m N` with the masses
`C(N, s) momentWeight m N s / 2 ^ N` at the points `1 - 2 s / N`. Their moments converge to `m`
because the polynomials `∑ s, C(N, s) (1 - 2 s / N) ^ k (1 + X) ^ (N - s) (1 - X) ^ s / 2 ^ N`
satisfy a recursion in `k` through multiplication by `X` and the operator `N⁻¹ (1 - X ^ 2) d/dX`. -/

open MeasureTheory Filter Polynomial
open scoped Topology

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.HausdorffMomentInterval

variable {m : ℕ → ℝ} {μ ν : Measure ℝ}

/-- The weight `∑ i ≤ N - s, ∑ j ≤ s, C(N - s, i) C(s, j) (-1) ^ j m (i + j)` of a sequence `m`.
For the moments of a measure it is the integral of `(1 + q) ^ (N - s) (1 - q) ^ s`. -/
def momentWeight (m : ℕ → ℝ) (N s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N - s + 1), ∑ j ∈ Finset.range (s + 1),
    ((N - s).choose i : ℝ) * (s.choose j : ℝ) * (-1) ^ j * m (i + j)

/-- The discrete measure with mass `C(N, s) momentWeight m N s / 2 ^ N` at `1 - 2 s / N` for
`s ≤ N`. Negative masses are replaced by zero. -/
def approximant (m : ℕ → ℝ) (N : ℕ) : Measure ℝ :=
  ∑ s ∈ Finset.range (N + 1),
    ENNReal.ofReal ((N.choose s : ℝ) * momentWeight m N s / 2 ^ N) •
      Measure.dirac (1 - 2 * (s : ℝ) / N)

/-- The linear functional on polynomials that sends `X ^ k` to `m k`. -/
def momentFunctional (m : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun k => m k • LinearMap.id

/-- The moment functional on a monomial with a coefficient. -/
theorem momentFunctional_C_mul_X_pow (m : ℕ → ℝ) (a : ℝ) (k : ℕ) :
    momentFunctional m (C a * X ^ k) = a * m k := by
  rw [momentFunctional, lsum_apply, C_mul_X_pow_eq_monomial, sum_monomial_index _ _ (by simp)]
  simp [mul_comm]

/-- The moment functional sends `X ^ k` to `m k`. -/
theorem momentFunctional_X_pow (m : ℕ → ℝ) (k : ℕ) : momentFunctional m (X ^ k) = m k := by
  simpa using momentFunctional_C_mul_X_pow m 1 k

/-- The weight is the value of the moment functional at `(1 + X) ^ (N - s) (1 - X) ^ s`. -/
theorem momentWeight_eq_momentFunctional (m : ℕ → ℝ) (N s : ℕ) :
    momentWeight m N s = momentFunctional m ((1 + X) ^ (N - s) * (1 - X) ^ s) := by
  rw [add_comm (1 : ℝ[X]), add_pow, sub_eq_neg_add, add_pow, Finset.sum_mul_sum, map_sum,
    momentWeight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← momentFunctional_C_mul_X_pow]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, one_pow, neg_pow (X : ℝ[X]) j]
  ring

/-- The weights with `N = s = 0` give the value `m 0`. -/
theorem momentWeight_zero_zero (m : ℕ → ℝ) : momentWeight m 0 0 = m 0 := by
  simp [momentWeight]

/-- The weights are homogeneous in the sequence. -/
theorem momentWeight_const_mul (m : ℕ → ℝ) (c : ℝ) (N s : ℕ) :
    momentWeight (fun k => c * m k) N s = c * momentWeight m N s := by
  simp only [momentWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The weights of level `N` are averages of weights of level `N + 1`. -/
theorem momentWeight_eq_half_add (m : ℕ → ℝ) {N s : ℕ} (hs : s ≤ N) :
    momentWeight m N s = (momentWeight m (N + 1) s + momentWeight m (N + 1) (s + 1)) / 2 := by
  simp only [momentWeight_eq_momentFunctional]
  rw [← map_add, show N + 1 - s = N - s + 1 by lia, show N + 1 - (s + 1) = N - s by lia,
    show (1 + X : ℝ[X]) ^ (N - s + 1) * (1 - X) ^ s + (1 + X) ^ (N - s) * (1 - X) ^ (s + 1) =
      (2 : ℝ) • ((1 + X) ^ (N - s) * (1 - X) ^ s) by rw [smul_eq_C_mul, C_ofNat]; ring, map_smul,
    smul_eq_mul]
  ring

/-- The polynomial whose value under the moment functional is the `k`-th moment of the
`N`-th approximant. -/
private def bernsteinPower (N k : ℕ) : ℝ[X] :=
  ∑ s ∈ Finset.range (N + 1), ((N.choose s : ℝ) / 2 ^ N * (1 - 2 * (s : ℝ) / N) ^ k) •
    ((1 + X) ^ (N - s) * (1 - X) ^ s)

private theorem bernsteinPower_zero (N : ℕ) : bernsteinPower N 0 = 1 := by
  have h : ((1 - X) + (1 + X) : ℝ[X]) ^ N = C (2 ^ N) := by
    rw [show ((1 - X) + (1 + X) : ℝ[X]) = C 2 by rw [C_ofNat]; ring, C_pow]
  rw [add_pow] at h
  have h2 : (1 : ℝ[X]) = C (1 / 2 ^ N) * C (2 ^ N) := by
    rw [← C_mul, one_div_mul_cancel (by positivity), C_1]
  rw [h2, ← h, Finset.mul_sum, bernsteinPower]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pow_zero, mul_one, smul_eq_C_mul, div_eq_mul_one_div, C_mul, C_eq_natCast]
  ring

/-- Logarithmic differentiation of `(1 + X) ^ a (1 - X) ^ b`. -/
private theorem mul_derivative_basis (a b : ℕ) :
    (1 - X ^ 2) * derivative ((1 + X : ℝ[X]) ^ a * (1 - X) ^ b) =
      ((a : ℝ[X]) - (b : ℝ[X]) - ((a : ℝ[X]) + (b : ℝ[X])) * X) * ((1 + X) ^ a * (1 - X) ^ b) := by
  have ha : (1 + X : ℝ[X]) * derivative ((1 + X : ℝ[X]) ^ a) =
      (a : ℝ[X]) * (1 + X) ^ a := by
    rcases a with _ | a
    · simp
    · rw [derivative_pow_succ]
      simp
      ring
  have hb : (1 - X : ℝ[X]) * derivative ((1 - X : ℝ[X]) ^ b) =
      -((b : ℝ[X]) * (1 - X) ^ b) := by
    rcases b with _ | b
    · simp
    · rw [derivative_pow_succ]
      simp
      ring
  rw [derivative_mul]
  linear_combination (1 - X) * (1 - X) ^ b * ha + (1 + X) * (1 + X) ^ a * hb

private theorem bernsteinPower_succ {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    bernsteinPower N (k + 1) = X * bernsteinPower N k +
      (N : ℝ)⁻¹ • ((1 - X ^ 2) * derivative (bernsteinPower N k)) := by
  simp only [bernsteinPower, derivative_sum, derivative_smul, Finset.mul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ N := by simpa [Nat.lt_succ_iff] using hs
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hC : (C (N : ℝ)⁻¹ : ℝ[X]) * (N : ℝ[X]) = 1 := by
    rw [← C_eq_natCast, ← C_mul, inv_mul_cancel₀ hN', C_1]
  have key : (N : ℝ)⁻¹ • ((1 - X ^ 2) * derivative ((1 + X : ℝ[X]) ^ (N - s) * (1 - X) ^ s)) =
      (C (1 - 2 * (s : ℝ) / N) - X) * ((1 + X) ^ (N - s) * (1 - X) ^ s) := by
    rw [mul_derivative_basis, Nat.cast_sub hs', smul_eq_C_mul, div_eq_mul_inv, C_sub, C_mul, C_mul,
      C_1, C_ofNat, C_eq_natCast]
    linear_combination (1 - X) * ((1 + X) ^ (N - s) * (1 - X) ^ s) * hC
  rw [mul_smul_comm, mul_smul_comm, smul_comm, key, ← smul_add, pow_succ, ← mul_assoc, mul_smul,
    smul_eq_C_mul (1 - 2 * (s : ℝ) / N)]
  congr 1
  ring

/-- Under every linear functional the polynomials converge to `X ^ k`. -/
private theorem tendsto_bernsteinPower (k : ℕ) : ∀ L : ℝ[X] →ₗ[ℝ] ℝ,
    Tendsto (fun N => L (bernsteinPower N k)) atTop (𝓝 (L (X ^ k))) := by
  induction k with
  | zero => intro L; simp [bernsteinPower_zero]
  | succ k ih =>
    intro L
    have h1 := ih (L ∘ₗ LinearMap.mulLeft ℝ X)
    have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
      (ih (L ∘ₗ LinearMap.mulLeft ℝ (1 - X ^ 2) ∘ₗ derivative))
    have h3 := h1.add h2
    rw [zero_mul, add_zero] at h3
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h3
    rw [pow_succ']
    refine h3.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [bernsteinPower_succ hN, map_add, map_smul, smul_eq_mul]

private theorem momentFunctional_bernsteinPower (m : ℕ → ℝ) (N k : ℕ) :
    momentFunctional m (bernsteinPower N k) = ∑ s ∈ Finset.range (N + 1),
      (N.choose s : ℝ) * momentWeight m N s / 2 ^ N * (1 - 2 * (s : ℝ) / N) ^ k := by
  rw [bernsteinPower, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, ← momentWeight_eq_momentFunctional, smul_eq_mul]
  ring

/-- The total mass identity for the weights. -/
theorem sum_choose_mul_momentWeight (m : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ Finset.range (N + 1), (N.choose s : ℝ) * momentWeight m N s = 2 ^ N * m 0 := by
  have h := momentFunctional_bernsteinPower m N 0
  rw [bernsteinPower_zero, ← pow_zero X, momentFunctional_X_pow] at h
  simp only [pow_zero, mul_one, ← Finset.sum_div] at h
  rw [h, mul_div_cancel₀ _ (by positivity)]

/-- The approximants are finite measures. -/
instance isFiniteMeasure_approximant (m : ℕ → ℝ) (N : ℕ) : IsFiniteMeasure (approximant m N) := by
  refine ⟨?_⟩
  simp [approximant, Measure.finsetSum_apply, ENNReal.sum_lt_top]

/-- The approximants are carried by `[-1, 1]`. -/
theorem ae_mem_Icc_approximant (m : ℕ → ℝ) (N : ℕ) :
    ∀ᵐ q ∂approximant m N, q ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [approximant, ae_iff, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' : (s : ℝ) ≤ N := by
    exact_mod_cast (by simpa [Nat.lt_succ_iff] using hs : s ≤ N)
  have h0 : (s : ℝ) / N ≤ 1 := div_le_one_of_le₀ hs' (by positivity)
  have h1 : 0 ≤ (s : ℝ) / N := by positivity
  have h2 : 1 - 2 * (s : ℝ) / N ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [mul_div_assoc]
    constructor <;> linarith
  have h3 : Measure.dirac (1 - 2 * (s : ℝ) / N) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [h2]
  rw [Measure.smul_apply, show {q : ℝ | ¬q ∈ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ from rfl,
    h3, smul_zero]

/-- The moments of the approximants, when the weights are nonnegative. -/
theorem integral_pow_approximant (hw : ∀ N s, s ≤ N → 0 ≤ momentWeight m N s) (N k : ℕ) :
    ∫ q, q ^ k ∂approximant m N = ∑ s ∈ Finset.range (N + 1),
      (N.choose s : ℝ) * momentWeight m N s / 2 ^ N * (1 - 2 * (s : ℝ) / N) ^ k := by
  rw [approximant, integral_finsetSum_measure fun s _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h := hw N s (by simpa [Nat.lt_succ_iff] using hs)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- The moments of the approximants converge to the given sequence. -/
theorem tendsto_integral_pow_approximant (hw : ∀ N s, s ≤ N → 0 ≤ momentWeight m N s) (k : ℕ) :
    Tendsto (fun N => ∫ q, q ^ k ∂approximant m N) atTop (𝓝 (m k)) := by
  simpa only [integral_pow_approximant hw, momentFunctional_bernsteinPower,
    momentFunctional_X_pow] using tendsto_bernsteinPower k (momentFunctional m)

/-- When the weights are nonnegative, every approximant has total mass `m 0`. -/
theorem approximant_real_univ (hw : ∀ N s, s ≤ N → 0 ≤ momentWeight m N s) (N : ℕ) :
    (approximant m N).real Set.univ = m 0 := by
  have h := integral_pow_approximant hw N 0
  simp only [pow_zero, mul_one, ← Finset.sum_div, sum_choose_mul_momentWeight] at h
  rw [integral_const, smul_eq_mul, mul_one, mul_div_cancel_left₀ _ (by positivity)] at h
  exact h

/-- A continuous function is integrable against a finite measure carried by `[-1, 1]`. -/
private theorem integrable_of_continuous [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable B (hμ.mono fun q hq => hB q hq)

/-- For the moments of a finite measure carried by `[-1, 1]` the moment functional is integration
against the measure. -/
theorem momentFunctional_eq_integral [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∀ k, ∫ q, q ^ k ∂μ = m k) (p : ℝ[X]) :
    momentFunctional m p = ∫ q, p.eval q ∂μ := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, eval_add, hp, hr]
    exact (integral_add (integrable_of_continuous hμ p.continuous)
      (integrable_of_continuous hμ r.continuous)).symm
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, momentFunctional_C_mul_X_pow, ← hm]
    simp [integral_const_mul]

/-- For the moments of a finite measure carried by `[-1, 1]` the weights are the integrals of
`(1 + q) ^ (N - s) (1 - q) ^ s`. -/
theorem momentWeight_eq_integral [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∀ k, ∫ q, q ^ k ∂μ = m k) (N s : ℕ) :
    momentWeight m N s = ∫ q, (1 + q) ^ (N - s) * (1 - q) ^ s ∂μ := by
  simp [momentWeight_eq_momentFunctional, momentFunctional_eq_integral hμ hm]

/-- The weights of the moments of a finite measure carried by `[-1, 1]` are nonnegative. -/
theorem momentWeight_nonneg [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∀ k, ∫ q, q ^ k ∂μ = m k) (N s : ℕ) :
    0 ≤ momentWeight m N s := by
  rw [momentWeight_eq_integral hμ hm]
  refine integral_nonneg_of_ae (hμ.mono fun q hq => ?_)
  exact mul_nonneg (pow_nonneg (by linarith [hq.1]) _) (pow_nonneg (by linarith [hq.2]) _)

/-- Two finite measures carried by `[-1, 1]` with the same moments are equal. -/
theorem measure_eq_of_moments_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hν : ∀ᵐ q ∂ν, q ∈ Set.Icc (-1 : ℝ) 1)
    (h : ∀ k : ℕ, ∫ q, q ^ k ∂μ = ∫ q, q ^ k ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hp (p : ℝ[X]) : ∫ q, p.eval q ∂μ = ∫ q, p.eval q ∂ν := by
    rw [← momentFunctional_eq_integral hμ h, ← momentFunctional_eq_integral hν fun _ => rfl]
  have bound {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ᵐ q ∂ρ, q ∈ Set.Icc (-1 : ℝ) 1)
      {p : ℝ[X]} {ε : ℝ} (hpε : ∀ q ∈ Set.Icc (-1 : ℝ) 1, |p.eval q - f q| < ε) :
      |∫ q, p.eval q ∂ρ - ∫ q, f q ∂ρ| ≤ ε * ρ.real Set.univ := by
    rw [← integral_sub (integrable_of_continuous hρ p.continuous)
      (integrable_of_continuous hρ f.continuous), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (hρ.mono fun q hq => by
      simpa only [Real.norm_eq_abs] using (hpε q hq).le)
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  have hK : 0 < μ.real Set.univ + ν.real Set.univ + 1 := by positivity
  obtain ⟨p, hpε⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn
    (ε / (μ.real Set.univ + ν.real Set.univ + 1)) (by positivity)
  have h1 := bound hμ hpε
  have h2 := bound hν hpε
  rw [hp] at h1
  have h3 : ε / (μ.real Set.univ + ν.real Set.univ + 1) *
      (μ.real Set.univ + ν.real Set.univ + 1) = ε := div_mul_cancel₀ _ hK.ne'
  have h4 : 0 < ε / (μ.real Set.univ + ν.real Set.univ + 1) := by positivity
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Existence for normalized sequences, by weak compactness of the approximants. -/
private theorem exists_probabilityMeasure (h0 : m 0 = 1)
    (hw : ∀ N s, s ≤ N → 0 ≤ momentWeight m N s) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k := by
  have hint (N : ℕ) (f : ℝ → ℝ) :
      ∫ x : Set.Icc (-1 : ℝ) 1, f x ∂(approximant m N).comap Subtype.val =
        ∫ q, f q ∂approximant m N := by
    rw [integral_subtype_comap measurableSet_Icc,
      Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_approximant m N)]
  have hprob (N : ℕ) : IsProbabilityMeasure
      ((approximant m N).comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ)) := by
    have hfin : IsFiniteMeasure
        ((approximant m N).comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ)) := inferInstance
    have h := hint N fun _ => 1
    rw [integral_const, integral_const, approximant_real_univ hw, h0, smul_eq_mul, mul_one] at h
    refine ⟨?_⟩
    rw [← ENNReal.toReal_eq_one_iff]
    simpa [Measure.real] using h
  let P (N : ℕ) : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1) :=
    ⟨(approximant m N).comap Subtype.val, hprob N⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Tendsto P (hyperfilter ℕ) (𝓝 Q) :=
    ⟨_, (Ultrafilter.map P (hyperfilter ℕ)).le_nhds_lim⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hQ
  refine ⟨(Q : Measure (Set.Icc (-1 : ℝ) 1)).map Subtype.val,
    inferInstance, ?_, fun k => ?_⟩
  · refine (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).2 ?_
    exact ae_of_all _ fun x => x.2
  · have hk := hQ (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Set.Icc (-1 : ℝ) 1 => (x : ℝ) ^ k, by fun_prop⟩)
    rw [integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
    refine tendsto_nhds_unique hk ?_
    refine ((tendsto_integral_pow_approximant hw k).mono_left
      Nat.hyperfilter_le_atTop).congr fun N => ?_
    exact (hint N fun q => q ^ k).symm

/-- Existence: a sequence with nonnegative weights is the moment sequence of a finite measure
carried by `[-1, 1]`. -/
theorem exists_measure_of_momentWeight_nonneg (hw : ∀ N s, s ≤ N → 0 ≤ momentWeight m N s) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k := by
  have h0 : 0 ≤ m 0 := by simpa [momentWeight_zero_zero] using hw 0 0 le_rfl
  rcases h0.eq_or_lt with h0 | h0
  · refine ⟨0, inferInstance, by simp, fun k => ?_⟩
    have hz (N : ℕ) : approximant m N = 0 := by
      have h := approximant_real_univ hw N
      rw [← h0, measureReal_eq_zero_iff] at h
      exact Measure.measure_univ_eq_zero.1 h
    have h := tendsto_integral_pow_approximant hw k
    simp only [hz, integral_zero_measure] at h ⊢
    exact tendsto_nhds_unique tendsto_const_nhds h
  · obtain ⟨μ, hprob, hμ, hm⟩ := exists_probabilityMeasure (m := fun k => (m 0)⁻¹ * m k)
      (inv_mul_cancel₀ h0.ne') fun N s hs => by
        rw [momentWeight_const_mul]
        exact mul_nonneg (inv_nonneg.2 h0.le) (hw N s hs)
    refine ⟨ENNReal.ofReal (m 0) • μ, Measure.smul_finite μ ENNReal.ofReal_ne_top,
      Measure.ae_smul_measure hμ _, fun k => ?_⟩
    rw [integral_smul_measure, hm, ENNReal.toReal_ofReal h0.le, smul_eq_mul,
      mul_inv_cancel_left₀ h0.ne']

/-- The Hausdorff moment theorem on `[-1, 1]`: a real sequence is the moment sequence of a finite
measure carried by `[-1, 1]` exactly when all its weights are nonnegative. -/
theorem exists_measure_iff_momentWeight_nonneg (m : ℕ → ℝ) :
    (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) ↔ ∀ N s, s ≤ N → 0 ≤ momentWeight m N s :=
  ⟨fun ⟨_, _, hμ, hm⟩ N s _ => momentWeight_nonneg hμ hm N s,
    exists_measure_of_momentWeight_nonneg⟩

/-- The Hausdorff moment theorem on `[-1, 1]` with uniqueness of the measure. -/
theorem existsUnique_measure_iff_momentWeight_nonneg (m : ℕ → ℝ) :
    (∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) ↔ ∀ N s, s ≤ N → 0 ≤ momentWeight m N s := by
  refine ⟨fun h => (exists_measure_iff_momentWeight_nonneg m).1 h.exists, fun hw => ?_⟩
  obtain ⟨μ, hfin, hμ, hm⟩ := exists_measure_of_momentWeight_nonneg hw
  refine ⟨μ, ⟨hfin, hμ, hm⟩, fun ν ⟨_, hν, hn⟩ => ?_⟩
  exact measure_eq_of_moments_eq hν hμ fun k => (hn k).trans (hm k).symm

/-- A measure with moments `m` is a probability measure exactly when `m 0 = 1`. -/
theorem isProbabilityMeasure_iff_moment_zero (hm : ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) :
    IsProbabilityMeasure μ ↔ m 0 = 1 := by
  have h : μ.real Set.univ = m 0 := by simpa using hm 0
  rw [← h, isProbabilityMeasure_iff_real]

/-- The Hausdorff moment theorem on `[-1, 1]` for probability measures, with uniqueness. -/
theorem existsUnique_probabilityMeasure_iff (m : ℕ → ℝ) :
    (∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) ↔
      m 0 = 1 ∧ ∀ N s, s ≤ N → 0 ≤ momentWeight m N s := by
  constructor
  · rintro ⟨μ, ⟨hprob, hμ, hm⟩, -⟩
    exact ⟨(isProbabilityMeasure_iff_moment_zero hm).1 hprob,
      fun N s _ => momentWeight_nonneg hμ hm N s⟩
  · rintro ⟨h0, hw⟩
    obtain ⟨μ, hprob, hμ, hm⟩ := exists_probabilityMeasure h0 hw
    refine ⟨μ, ⟨hprob, hμ, hm⟩, fun ν ⟨_, hν, hn⟩ => ?_⟩
    exact measure_eq_of_moments_eq hν hμ fun k => (hn k).trans (hm k).symm

end D5.S3.Quantum.AURICOmega.Products.HausdorffMomentInterval
