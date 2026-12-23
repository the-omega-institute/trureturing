/- GID: D5/S3/Quantum/AURICOmega/Products/ExchangeableReadings
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/ExchangeableReadings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixtures over a law on [-1,1] of independent-cell readings and their moments. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
import D5.S3.Quantum.AURICOmega.Products.MarginalComparison
import D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
import D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Mixtures of independent-cell readings.

For a real parameter `q` the independent-cell reading of `N` unit-quaternion cells is
`∏ a, (kₐ + q (1 - kₐ))`, where `kₐ = (1 + ⟪xₐ, yₐ⟫) / 2` is the single-cell reading of cell `a`.
In terms of the overlaps it is the mixture with the weights
`((1 + q) / 2) ^ (N - |S|) * ((1 - q) / 2) ^ |S|` of `N` independent bits. For a measure `μ` on
the real line the reading `exchangeableReading μ N` integrates these readings against `μ`.

Every such reading is invariant under permutations of the cells, and holding one cell equal
turns the reading of `N + 1` cells into the reading of the other `N` cells. Its value at a flip
configuration of `m` cells is the `m`-th moment of `μ`. For a finite measure carried by `[-1, 1]`
the reading of `N` cells is determined by the moments of order at most `N` and determines them,
and it is nonnegative exactly when these moments are nonnegative. For a measure carried by
`[-1, 1]` it is a marginal reading exactly when `N = 0` or `μ` is a probability measure with
mean zero.

For a probability measure with mean zero carried by `[-1, 1]` and `N ≥ 1`: if `μ` gives positive
mass to `(-1, 1)` every weight is positive and the least feature dimension is `5 ^ N`; otherwise
the reading is the tensor reading and the least feature dimension is `1 + 4 ^ N`. The reading is
the tensor reading exactly when `N ≤ 1` or `μ` gives no mass to `(-1, 1)`, and it is the product
reading exactly when `N ≤ 1` or `μ` is carried by `0`. For `ε ≥ 0` the two-cell rule with
parameter `ε`, iterated over `N` cells, is the reading of the probability measure with mass
`ε / (1 + ε)` at `1` and mass `1 / (1 + ε)` at `-ε`, which is carried by `[-1, 1]` exactly when
`ε ≤ 1`. -/

open scoped InnerProductSpace Quaternion NNReal
open MeasureTheory

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.QuaternionTwoPointHomogeneity (kappa_mul_mul)
open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalComparison (mixture_eq_sum_flip)
open D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
  (tensorReading tensorReading_least_feature_rank)
open D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
  (iteratedReading iteratedReading_eq_div)

variable {N : ℕ} {μ : Measure ℝ}

/-- The independent-cell reading with parameter `q`: `∏ a, (kₐ + q (1 - kₐ))`, where `kₐ` is
the single-cell reading of cell `a`. -/
def independentReading (q : ℝ) (x y : Fin N → unitary ℍ[ℝ]) : ℝ :=
  ∏ a, (quaternionModel.kappa (x a) (y a) + q * (1 - quaternionModel.kappa (x a) (y a)))

/-- The mixture of the independent-cell readings of `N` cells over a measure on the parameter. -/
def exchangeableReading (μ : Measure ℝ) (N : ℕ) (x y : Fin N → unitary ℍ[ℝ]) : ℝ :=
  ∫ q, independentReading q x y ∂μ

/-- The two-point law with mass `ε / (1 + ε)` at `1` and mass `1 / (1 + ε)` at `-ε`. -/
def twoPointLaw (ε : ℝ≥0) : Measure ℝ :=
  (ε / (1 + ε)) • Measure.dirac 1 + (1 / (1 + ε)) • Measure.dirac (-(ε : ℝ))

/-- The single-cell reading of the unit-quaternion model. -/
private theorem kappa_def (a b : unitary ℍ[ℝ]) :
    quaternionModel.kappa a b = (1 + ⟪(a : ℍ[ℝ]), (b : ℍ[ℝ])⟫_ℝ) / 2 :=
  rfl

/-- The single-cell reading of `1` against `-1` is zero. -/
private theorem kappa_one_neg_one : quaternionModel.kappa (1 : unitary ℍ[ℝ]) (-1) = 0 := by
  norm_num [kappa_def, Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq]

/-- The single-cell readings of the configuration of ones against a flip configuration. -/
private theorem kappa_one_signFlip (A : Finset (Fin N)) (a : Fin N) :
    quaternionModel.kappa ((1 : Fin N → unitary ℍ[ℝ]) a) (signFlip A a) =
      if a ∈ A then 0 else 1 := by
  unfold signFlip
  split_ifs
  · exact kappa_one_neg_one
  · exact quaternionModel.kappa_self _

/-- A continuous function is integrable against a finite measure carried by `[-1, 1]`. -/
private theorem integrable_of_continuous [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  have h := hg.integrableOn_Icc (μ := μ) (a := -1) (b := 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- The integral of an affine function of the parameter. -/
private theorem integral_affine [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1)
    (α β : ℝ) : ∫ q, α + q * β ∂μ = μ.real Set.univ * α + (∫ q, q ∂μ) * β := by
  have hi := (integrable_of_continuous hμ (g := fun q => q) continuous_id).mul_const β
  rw [integral_add (integrable_const α) hi, integral_const, integral_mul_const, smul_eq_mul]

/-- The independent-cell reading in terms of the overlaps: the weight of a set `S` of cells is
`((1 + q) / 2) ^ (N - |S|) * ((1 - q) / 2) ^ |S|`. -/
private theorem independentReading_eq_sum (q : ℝ) (x y : Fin N → unitary ℍ[ℝ]) :
    independentReading q x y = ∑ S : Finset (Fin N), ((1 + q) / 2) ^ (N - S.card) *
      ((1 - q) / 2) ^ S.card * ∏ a ∈ S, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ := by
  have h : ∀ a, quaternionModel.kappa (x a) (y a) +
      q * (1 - quaternionModel.kappa (x a) (y a)) =
      (1 - q) / 2 * ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ + (1 + q) / 2 := fun a => by
    rw [kappa_def]
    ring
  rw [independentReading, Finset.prod_congr rfl fun a _ => h a, Finset.prod_add,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff,
    Fintype.card_fin]
  ring

/-- The reading does not depend on the order of the cells. -/
theorem exchangeableReading_comp_perm (μ : Measure ℝ) (σ : Equiv.Perm (Fin N))
    (x y : Fin N → unitary ℍ[ℝ]) :
    exchangeableReading μ N (x ∘ σ) (y ∘ σ) = exchangeableReading μ N x y := by
  unfold exchangeableReading independentReading
  congr 1
  funext q
  exact Equiv.prod_comp σ fun a =>
    quaternionModel.kappa (x a) (y a) + q * (1 - quaternionModel.kappa (x a) (y a))

/-- If two configurations of `N + 1` cells agree in cell `a`, their reading is the reading of
the other `N` cells. -/
theorem exchangeableReading_succ_of_eq (μ : Measure ℝ) (a : Fin (N + 1))
    {x y : Fin (N + 1) → unitary ℍ[ℝ]} (h : x a = y a) :
    exchangeableReading μ (N + 1) x y =
      exchangeableReading μ N (x ∘ a.succAbove) (y ∘ a.succAbove) := by
  unfold exchangeableReading independentReading
  congr 1
  funext q
  rw [Fin.prod_univ_succAbove _ a, h, quaternionModel.kappa_self]
  simp only [sub_self, mul_zero, add_zero, one_mul, Function.comp_apply]

/-- The value at the configuration of ones and the flip configuration of a set `A` of cells is
the moment of order `|A|`. -/
theorem exchangeableReading_one_signFlip (μ : Measure ℝ) (A : Finset (Fin N)) :
    exchangeableReading μ N 1 (signFlip A) = ∫ q, q ^ A.card ∂μ := by
  unfold exchangeableReading independentReading
  congr 1
  funext q
  have h : ∀ a, quaternionModel.kappa ((1 : Fin N → unitary ℍ[ℝ]) a) (signFlip A a) +
      q * (1 - quaternionModel.kappa ((1 : Fin N → unitary ℍ[ℝ]) a) (signFlip A a)) =
      if a ∈ A then q else 1 := fun a => by
    rw [kappa_one_signFlip]
    split_ifs <;> ring
  rw [Finset.prod_congr rfl fun a _ => h a, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- For a finite measure carried by `[-1, 1]` the reading is the mixture of products of cell
overlaps whose weight on a set `S` of cells is `∫ ((1 + q) / 2) ^ (N - |S|) ((1 - q) / 2) ^ |S|`. -/
theorem exchangeableReading_eq_mixture [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    exchangeableReading μ N = mixture fun S =>
      ∫ q, ((1 + q) / 2) ^ (N - S.card) * ((1 - q) / 2) ^ S.card ∂μ := by
  funext x y
  simp only [exchangeableReading, independentReading_eq_sum, mixture]
  rw [integral_finsetSum _ fun S _ => (integrable_of_continuous hμ (by fun_prop)).mul_const _]
  exact Finset.sum_congr rfl fun S _ => integral_mul_const _ _

/-- The reading is the combination of the moments with the products of the single-cell readings
and their complements as coefficients. -/
private theorem exchangeableReading_eq_sum_flip [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (x y : Fin N → unitary ℍ[ℝ]) :
    exchangeableReading μ N x y = ∑ A : Finset (Fin N), (∫ q, q ^ A.card ∂μ) *
      ∏ a, if a ∈ A then 1 - quaternionModel.kappa (x a) (y a)
        else quaternionModel.kappa (x a) (y a) := by
  rw [exchangeableReading_eq_mixture hμ, mixture_eq_sum_flip]
  simp only [← exchangeableReading_eq_mixture hμ, exchangeableReading_one_signFlip]

/-- For finite measures carried by `[-1, 1]` the readings of `N` cells agree exactly when the
moments of order at most `N` agree. -/
theorem exchangeableReading_eq_iff {ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hν : ∀ᵐ q ∂ν, q ∈ Set.Icc (-1 : ℝ) 1) :
    exchangeableReading μ N = exchangeableReading ν N ↔
      ∀ m ≤ N, ∫ q, q ^ m ∂μ = ∫ q, q ^ m ∂ν := by
  constructor
  · intro h m hm
    obtain ⟨A, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa using hm)
    have hA := congrFun (congrFun h 1) (signFlip A)
    rwa [exchangeableReading_one_signFlip, exchangeableReading_one_signFlip] at hA
  · intro h
    funext x y
    rw [exchangeableReading_eq_sum_flip hμ, exchangeableReading_eq_sum_flip hν]
    exact Finset.sum_congr rfl fun A _ => by
      rw [h _ (by simpa using A.card_le_univ)]

/-- For a finite measure carried by `[-1, 1]` the reading of `N` cells is nonnegative everywhere
exactly when the moments of order at most `N` are nonnegative. -/
theorem exchangeableReading_nonneg_iff [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ x y, 0 ≤ exchangeableReading μ N x y) ↔ ∀ m ≤ N, 0 ≤ ∫ q, q ^ m ∂μ := by
  constructor
  · intro h m hm
    obtain ⟨A, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa using hm)
    rw [← exchangeableReading_one_signFlip]
    exact h _ _
  · intro h x y
    rw [exchangeableReading_eq_sum_flip hμ]
    refine Finset.sum_nonneg fun A _ => mul_nonneg (h _ (by simpa using A.card_le_univ))
      (Finset.prod_nonneg fun a _ => ?_)
    split_ifs
    · linarith [TernaryComparisonProduct.kappa_le_one quaternionModel (x a) (y a)]
    · exact quaternionModel.kappa_nonneg _ _

/-- The value at a configuration that differs from the configuration of ones in one cell. -/
private theorem exchangeableReading_one_mulSingle [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (a : Fin N) (v : unitary ℍ[ℝ]) :
    exchangeableReading μ N 1 (Pi.mulSingle a v) =
      μ.real Set.univ * quaternionModel.kappa 1 v +
        (∫ q, q ∂μ) * (1 - quaternionModel.kappa 1 v) := by
  have h : ∀ q, independentReading q 1 (Pi.mulSingle a v) =
      quaternionModel.kappa 1 v + q * (1 - quaternionModel.kappa 1 v) := fun q => by
    rw [independentReading, Finset.prod_eq_single a (fun b _ hb => by
      rw [Pi.mulSingle_eq_of_ne hb, Pi.one_apply, quaternionModel.kappa_self]
      ring) (by simp), Pi.mulSingle_eq_same, Pi.one_apply]
  simp only [exchangeableReading, h]
  exact integral_affine hμ _ _

/-- For a measure carried by `[-1, 1]` the reading of `N` cells is a marginal reading exactly
when `N = 0`, or the measure has total mass one and mean zero. -/
theorem isMarginalReading_exchangeableReading_iff (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) :
    IsMarginalReading (exchangeableReading μ N) ↔
      N = 0 ∨ μ.real Set.univ = 1 ∧ ∫ q, q ∂μ = 0 := by
  have hone : exchangeableReading μ N 1 1 = μ.real Set.univ := by
    simp [exchangeableReading, independentReading, quaternionModel.kappa_self]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact Or.inl hN
    have h1 := h.marginal ⟨0, hN⟩ 1
    rw [Pi.mulSingle_one, hone, quaternionModel.kappa_self] at h1
    have := isProbabilityMeasure_iff_real.mpr h1
    have h2 := h.marginal ⟨0, hN⟩ (-1)
    rw [exchangeableReading_one_mulSingle hμ, kappa_one_neg_one] at h2
    simp only [mul_zero, zero_add, sub_zero, mul_one] at h2
    exact Or.inr ⟨h1, h2⟩
  · intro h
    refine ⟨fun g h' x y => ?_, fun n p c => ?_, fun a v => ?_⟩
    · simp only [exchangeableReading, independentReading, Pi.mul_apply, kappa_mul_mul]
    · rcases h with rfl | ⟨h1, -⟩
      · have h0 : exchangeableReading μ 0 = mixture fun _ => μ.real Set.univ := by
          funext x y
          simp [exchangeableReading, independentReading, mixture, Finset.prod_of_isEmpty]
        rw [h0]
        exact (gram_nonneg_mixture_iff _).mpr (fun _ => measureReal_nonneg) n p c
      · have := isProbabilityMeasure_iff_real.mpr h1
        rw [exchangeableReading_eq_mixture hμ]
        refine (gram_nonneg_mixture_iff _).mpr
          (fun S => integral_nonneg_of_ae (hμ.mono fun q hq => ?_)) n p c
        exact mul_nonneg (pow_nonneg (by linarith [hq.1]) _) (pow_nonneg (by linarith [hq.2]) _)
    · rcases h with rfl | ⟨h1, h0⟩
      · exact a.elim0
      · have := isProbabilityMeasure_iff_real.mpr h1
        rw [exchangeableReading_one_mulSingle hμ, h1, h0]
        ring

/-- For a probability measure with mean zero and at most one cell the reading is the product of
the single-cell readings. -/
private theorem exchangeableReading_of_le_one [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) (hN : N ≤ 1)
    (x y : Fin N → unitary ℍ[ℝ]) :
    exchangeableReading μ N x y = ∏ a, quaternionModel.kappa (x a) (y a) := by
  interval_cases N
  · simp [exchangeableReading, independentReading]
  · simp only [exchangeableReading, independentReading, Finset.univ_unique,
      Finset.prod_singleton]
    rw [integral_affine hμ, probReal_univ, hm]
    ring

/-- A probability measure with mean zero carried by `{-1, 1}` integrates every continuous
function to the average of its values at `-1` and `1`. -/
private theorem integral_eq_of_carried [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) (h0 : μ (Set.Ioo (-1) 1) = 0)
    {g : ℝ → ℝ} (hg : Continuous g) : ∫ q, g q ∂μ = (g (-1) + g 1) / 2 := by
  have hs : ∀ᵐ q ∂μ, q ∈ (({-1, 1} : Finset ℝ) : Set ℝ) := by
    filter_upwards [hμ, measure_eq_zero_iff_ae_notMem.mp h0] with q hq hq'
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hq'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases hq' with h | h
    · exact Or.inl (le_antisymm h hq.1)
    · exact Or.inr (le_antisymm hq.2 h)
  have hsum : ∀ f : ℝ → ℝ, Continuous f →
      ∫ q, f q ∂μ = μ.real {-1} * f (-1) + μ.real {1} * f 1 := by
    intro f hf
    have h := setIntegral_finset ({-1, 1} : Finset ℝ) (integrable_of_continuous hμ hf).integrableOn
    rw [Measure.restrict_eq_self_of_ae_mem hs, Finset.sum_pair (by norm_num)] at h
    simpa only [smul_eq_mul] using h
  have h1 := hsum (fun _ => 1) continuous_const
  have h2 := hsum (fun q => q) continuous_id
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  rw [hm] at h2
  rw [hsum g hg]
  have ha : μ.real {-1} = 1 / 2 := by linarith
  have hb : μ.real {1} = 1 / 2 := by linarith
  rw [ha, hb]
  ring

/-- A probability measure with mean zero carried by `{-1, 1}` gives the tensor reading. -/
private theorem exchangeableReading_eq_tensorReading_of_carried [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) (hm : ∫ q, q ∂μ = 0) (h0 : μ (Set.Ioo (-1) 1) = 0) :
    exchangeableReading μ N = tensorReading N := by
  funext x y
  rw [exchangeableReading, integral_eq_of_carried (g := fun q => independentReading q x y) hμ hm
    h0 (by unfold independentReading; fun_prop), tensorReading]
  have hp : independentReading 1 x y = 1 := Finset.prod_eq_one fun a _ => by ring
  have hn : independentReading (-1) x y = ∏ a, ⟪(x a : ℍ[ℝ]), (y a : ℍ[ℝ])⟫_ℝ :=
    Finset.prod_congr rfl fun a _ => by
      rw [kappa_def]
      ring
  rw [hp, hn]
  ring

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
        0 < ∫ q, ((1 + q) / 2) ^ (N - S.card) * ((1 - q) / 2) ^ S.card ∂μ := by
      intro S
      have hnn : 0 ≤ᵐ[μ] fun q => ((1 + q) / 2) ^ (N - S.card) * ((1 - q) / 2) ^ S.card :=
        hμ.mono fun q hq =>
          mul_nonneg (pow_nonneg (by linarith [hq.1]) _) (pow_nonneg (by linarith [hq.2]) _)
      rw [integral_pos_iff_support_of_nonneg_ae hnn (integrable_of_continuous hμ (by fun_prop))]
      refine lt_of_lt_of_le (pos_iff_ne_zero.mpr h0) (measure_mono fun q hq => ?_)
      exact Function.mem_support.mpr
        (mul_pos (pow_pos (by linarith [hq.1]) _) (pow_pos (by linarith [hq.2]) _)).ne'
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
      · simp [tensorReading]
      · simp only [tensorReading, Finset.univ_unique, Finset.prod_singleton, kappa_def]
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
    let A : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, hN⟩}
    have hA : A.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
    have h := congrFun (congrFun hP 1) (signFlip A)
    rw [exchangeableReading_one_signFlip, hA, productReading,
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by
        rw [kappa_one_signFlip, ite_eq_left (by simp [A])])] at h
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun q => sq_nonneg q)
      (integrable_of_continuous hμ (by fun_prop))).mp h
    exact hz.mono fun q hq => pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hq
  · rintro (hN | h0)
    · funext x y
      rw [exchangeableReading_of_le_one hμ hm hN]
      rfl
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

end D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
