/- GID: D5/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/ExchangeableReadingMembers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Feature rank, product, tensor and two-point members of the independent-cell mixtures. -/

import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
import D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
import D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Named members of the mixtures of independent-cell readings.

The reading `exchangeableReading μ N` averages over a measure `μ` on the parameter `q` the
independent-cell readings `∏ a, (kₐ + q (1 - kₐ))`. For a probability measure with mean zero
carried by `[-1, 1]` and `N ≥ 1`: if `μ` gives positive mass to `(-1, 1)` every weight of the
mixture expansion is positive and the least feature dimension is `5 ^ N`; otherwise the reading
is the tensor reading and the least feature dimension is `1 + 4 ^ N`. The reading is the tensor
reading exactly when `N ≤ 1` or `μ` gives no mass to `(-1, 1)`, and it is the product reading
exactly when `N ≤ 1` or `μ` is carried by `0`. For `ε ≥ 0` the two-cell rule with parameter `ε`,
iterated over `N` cells, is the reading of the probability measure with mass `ε / (1 + ε)` at
`1` and mass `1 / (1 + ε)` at `-ε`, which is carried by `[-1, 1]` exactly when `ε ≤ 1`. -/

open scoped InnerProductSpace Quaternion NNReal
open MeasureTheory

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
  (tensorReading tensorReading_least_feature_rank)
open D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
  (iteratedReading iteratedReading_eq_div)

variable {N : ℕ} {μ : Measure ℝ}

/-- The two-point law with mass `ε / (1 + ε)` at `1` and mass `1 / (1 + ε)` at `-ε`. -/
def twoPointLaw (ε : ℝ≥0) : Measure ℝ :=
  (ε / (1 + ε)) • Measure.dirac 1 + (1 / (1 + ε)) • Measure.dirac (-(ε : ℝ))

/-- The point mass at `0` gives the product reading. -/
private theorem exchangeableReading_dirac_zero :
    exchangeableReading (Measure.dirac 0) N = productReading N := by
  funext x y
  simp [exchangeableReading, integral_dirac, independentReading, productReading]

/-- For a probability measure with mean zero carried by `[-1, 1]` and at most one cell the reading
is the product reading. -/
private theorem exchangeableReading_of_le_one [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) (hN : N ≤ 1) :
    exchangeableReading μ N = productReading N := by
  rw [← exchangeableReading_dirac_zero, exchangeableReading_eq_iff hμ
    ((ae_dirac_iff measurableSet_Icc).2 (by norm_num))]
  intro m hm'
  have h1 : m ≤ 1 := hm'.trans hN
  interval_cases m <;> simp [integral_dirac, hm]

/-- A probability measure with mean zero carried by `{-1, 1}` integrates every function to the
average of its values at `-1` and `1`. -/
private theorem integral_eq_of_carried [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) (h0 : μ (Set.Ioo (-1) 1) = 0)
    (g : ℝ → ℝ) : ∫ q, g q ∂μ = (g (-1) + g 1) / 2 := by
  have hs : ∀ᵐ q ∂μ, q ∈ (({-1, 1} : Finset ℝ) : Set ℝ) := by
    filter_upwards [hμ, measure_eq_zero_iff_ae_notMem.mp h0] with q hq hq'
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hq'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases hq' with h | h
    · exact Or.inl (le_antisymm h hq.1)
    · exact Or.inr (le_antisymm hq.2 h)
  have hsum : ∀ f : ℝ → ℝ, ∫ q, f q ∂μ = μ.real {-1} * f (-1) + μ.real {1} * f 1 := by
    intro f
    have hf : IntegrableOn f (({-1, 1} : Finset ℝ) : Set ℝ) μ := by
      rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_eq]
      exact IntegrableOn.union integrableOn_singleton integrableOn_singleton
    have h := setIntegral_finset ({-1, 1} : Finset ℝ) hf
    rw [Measure.restrict_eq_self_of_ae_mem hs, Finset.sum_pair (by norm_num)] at h
    simpa only [smul_eq_mul] using h
  have h1 := hsum fun _ => 1
  have h2 := hsum fun q => q
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  rw [hm] at h2
  rw [hsum g]
  have ha : μ.real {-1} = 1 / 2 := by linarith
  have hb : μ.real {1} = 1 / 2 := by linarith
  rw [ha, hb]
  ring

/-- A probability measure with mean zero carried by `{-1, 1}` gives the tensor reading. -/
private theorem exchangeableReading_eq_tensorReading_of_carried [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) (h0 : μ (Set.Ioo (-1) 1) = 0) :
    exchangeableReading μ N = tensorReading N := by
  funext x y
  rw [exchangeableReading, integral_eq_of_carried hμ hm h0 fun q => independentReading q x y,
    tensorReading]
  have hp : independentReading 1 x y = 1 := Finset.prod_eq_one fun a _ => by ring
  have hn : independentReading (-1) x y = ∏ a, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ :=
    Finset.prod_congr rfl fun a _ => by
      change (1 + ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) / 2 +
        -1 * (1 - (1 + ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ) / 2) = _
      ring
  rw [hp, hn]
  ring

/-- For a finite measure carried by `[-1, 1]` that gives positive mass to `(-1, 1)`, the integral of
`((1 + q) / 2) ^ a * ((1 - q) / 2) ^ b` is positive for all exponents. -/
theorem integral_weight_pos [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1)
    (h0 : 0 < μ (Set.Ioo (-1) 1)) (a b : ℕ) :
    0 < ∫ q, ((1 + q) / 2) ^ a * ((1 - q) / 2) ^ b ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun q => ((1 + q) / 2) ^ a * ((1 - q) / 2) ^ b :=
    hμ.mono fun q hq =>
      mul_nonneg (pow_nonneg (by linarith [hq.1]) _) (pow_nonneg (by linarith [hq.2]) _)
  have hi : Integrable (fun q => ((1 + q) / 2) ^ a * ((1 - q) / 2) ^ b) μ :=
    Integrable.of_mem_Icc 0 1 (by fun_prop) (hμ.mono fun q hq =>
      ⟨mul_nonneg (pow_nonneg (by linarith [hq.1]) _) (pow_nonneg (by linarith [hq.2]) _),
        (mul_le_mul (pow_le_one₀ (by linarith [hq.1]) (by linarith [hq.2]))
          (pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1]))
          (pow_nonneg (by linarith [hq.2]) _) zero_le_one).trans_eq (one_mul 1)⟩)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hi]
  refine lt_of_lt_of_le h0 (measure_mono fun q hq => ?_)
  exact Function.mem_support.mpr
    (mul_pos (pow_pos (by linarith [hq.1]) _) (pow_pos (by linarith [hq.2]) _)).ne'

/-- For a probability measure with mean zero carried by `[-1, 1]` and `N ≥ 1` cells, the least
dimension of a real Euclidean space carrying a feature map of the reading is `1 + 4 ^ N` if the
measure gives no mass to `(-1, 1)` and `5 ^ N` otherwise. -/
theorem exchangeableReading_least_feature_rank [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) (hN : 1 ≤ N) :
    IsLeast {r : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r),
      ∀ x y, exchangeableReading μ N x y = ⟪φ x, φ y⟫_ℝ}
      (if μ (Set.Ioo (-1) 1) = 0 then 1 + 4 ^ N else 5 ^ N) := by
  split_ifs with h0
  · rw [exchangeableReading_eq_tensorReading_of_carried hμ hm h0]
    exact tensorReading_least_feature_rank hN
  · have hpos : ∀ S : Finset (Fin N),
        0 < ∫ q, ((1 + q) / 2) ^ (N - S.card) * ((1 - q) / 2) ^ S.card ∂μ :=
      fun S => integral_weight_pos hμ (pos_iff_ne_zero.mpr h0) (N - S.card) S.card
    have h := MarginalReadingFeatureRank.least_feature_rank fun S => (hpos S).le
    rw [← exchangeableReading_eq_mixture hμ] at h
    convert h using 1
    rw [Finset.filter_true_of_mem fun S _ => hpos S]
    have h5 := Finset.sum_pow_mul_eq_add_pow (4 : ℕ) 1 (Finset.univ : Finset (Fin N))
    simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h5
    rw [h5]

/-- For a probability measure with mean zero carried by `[-1, 1]` the reading of `N` cells is the
tensor reading exactly when `N ≤ 1` or the measure gives no mass to `(-1, 1)`. -/
theorem exchangeableReading_eq_tensorReading_iff [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) :
    exchangeableReading μ N = tensorReading N ↔ N ≤ 1 ∨ μ (Set.Ioo (-1) 1) = 0 := by
  constructor
  · intro hT
    by_contra hc
    obtain ⟨hN, h0⟩ := not_or.mp hc
    have h := exchangeableReading_least_feature_rank hμ hm (by omega : 1 ≤ N)
    rw [ite_eq_right h0, hT] at h
    have he := h.unique (tensorReading_least_feature_rank (by omega))
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    have h45 : 4 ^ n ≤ 5 ^ n := Nat.pow_le_pow_left (by norm_num) n
    have h4 : 0 < 4 ^ n := by positivity
    rw [pow_add, pow_add] at he
    norm_num at he
    omega
  · rintro (hN | h0)
    · funext x y
      rw [exchangeableReading_of_le_one hμ hm hN]
      interval_cases N
      · simp [productReading, tensorReading]
      · simp only [productReading, tensorReading, Finset.univ_unique, Finset.prod_singleton]
        rfl
    · exact exchangeableReading_eq_tensorReading_of_carried hμ hm h0

/-- For a probability measure with mean zero carried by `[-1, 1]` the reading of `N` cells is the
product reading exactly when `N ≤ 1` or the measure is carried by `0`. -/
theorem exchangeableReading_eq_productReading_iff [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) :
    exchangeableReading μ N = productReading N ↔ N ≤ 1 ∨ ∀ᵐ q ∂μ, q = 0 := by
  constructor
  · intro hP
    rcases le_or_gt N 1 with hN | hN
    · exact Or.inl hN
    refine Or.inr ?_
    rw [← exchangeableReading_dirac_zero, exchangeableReading_eq_iff hμ
      ((ae_dirac_iff measurableSet_Icc).2 (by norm_num))] at hP
    have h := hP 2 hN
    simp only [integral_dirac, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    have hi : Integrable (fun q : ℝ => q ^ 2) μ := Integrable.of_mem_Icc 0 1 (by fun_prop)
      (hμ.mono fun q hq => ⟨sq_nonneg q, by nlinarith [hq.1, hq.2]⟩)
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun q => sq_nonneg q) hi).mp h
    exact hz.mono fun q hq => pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hq
  · rintro (hN | h0)
    · exact exchangeableReading_of_le_one hμ hm hN
    · funext x y
      have h : ∫ q, independentReading q x y ∂μ = ∫ _q, independentReading 0 x y ∂μ :=
        integral_congr_ae (h0.mono fun q hq => by simp only [hq])
      rw [exchangeableReading, h, integral_const, probReal_univ, one_smul]
      simp [independentReading, productReading]

/-- The two-point law is a probability measure. -/
instance isProbabilityMeasure_twoPointLaw (ε : ℝ≥0) : IsProbabilityMeasure (twoPointLaw ε) := by
  have h : ε / (1 + ε) + 1 / (1 + ε) = 1 := by
    rw [← add_div, add_comm, div_self (by positivity)]
  constructor
  rw [twoPointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.coe_add, h, ENNReal.coe_one]

/-- The two-point law with parameter `ε` is carried by `[-1, 1]` exactly when `ε ≤ 1`. -/
theorem ae_mem_Icc_twoPointLaw_iff (ε : ℝ≥0) :
    (∀ᵐ q ∂twoPointLaw ε, q ∈ Set.Icc (-1 : ℝ) 1) ↔ ε ≤ 1 := by
  have hne : (1 / (1 + ε) : ℝ≥0) ≠ 0 := by positivity
  have h1 : ∀ᵐ q ∂(ε / (1 + ε)) • Measure.dirac (1 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 :=
    Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).mpr (by norm_num)) _
  rw [twoPointLaw, ae_add_measure_iff, Measure.ae_smul_measure_iff hne,
    ae_dirac_iff (p := fun q => q ∈ Set.Icc (-1 : ℝ) 1) measurableSet_Icc]
  rw [and_iff_right h1, Set.mem_Icc, neg_le_neg_iff, NNReal.coe_le_one]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith [ε.coe_nonneg]⟩⟩

/-- The two-point law integrates a function `g` to `(ε g 1 + g (-ε)) / (1 + ε)`. -/
private theorem integral_twoPointLaw (ε : ℝ≥0) (g : ℝ → ℝ) :
    ∫ q, g q ∂twoPointLaw ε = (ε * g 1 + g (-ε)) / (1 + ε) := by
  have hi : ∀ a : ℝ, Integrable g (Measure.dirac a) := fun a => integrable_dirac enorm_lt_top
  have h1 : (0 : ℝ) < 1 + ε := by positivity
  rw [twoPointLaw, integral_add_measure ((hi 1).smul_measure_nnreal)
      ((hi _).smul_measure_nnreal), integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, NNReal.smul_def, NNReal.smul_def, NNReal.coe_div,
    NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The two-cell rule with parameter `ε`, iterated over `N` cells, is the reading of the
two-point law with parameter `ε`. -/
theorem exchangeableReading_twoPointLaw (ε : ℝ≥0) (N : ℕ) :
    exchangeableReading (twoPointLaw ε) N = iteratedReading ε N := by
  funext x y
  have h1 : (-1 : ℝ) < ε := by linarith [ε.coe_nonneg]
  rw [exchangeableReading, integral_twoPointLaw, iteratedReading_eq_div h1.ne']
  have hp : independentReading 1 x y = 1 := Finset.prod_eq_one fun a _ => by ring
  have hn : independentReading (-(ε : ℝ)) x y = ∏ a, (quaternionModel.kappa (x a) (y a) -
      ε * (1 - quaternionModel.kappa (x a) (y a))) :=
    Finset.prod_congr rfl fun a _ => by ring
  rw [hp, hn, mul_one]

end D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
