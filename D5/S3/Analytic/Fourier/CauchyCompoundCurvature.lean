/- GID: D5/S3/Analytic/Fourier/CauchyCompoundCurvature
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompoundCurvature
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Derivatives and log curvature of the continued Cauchy determinant. -/

import D5.S3.Analytic.Fourier.CauchyCompoundMoment
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Log curvature of the continued Cauchy compound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompoundCurvature

open MeasureTheory Set Filter
open CauchyCompoundMoment
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open scoped BigOperators Topology

noncomputable section

/-- The first logarithmic parameter derivative of the reciprocal product. -/
def compactScore {k : ℕ} (M : ℝ) (a c y : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, (y j / M * reciprocalFactor (a i) (y j) -
    y j / M * reciprocalFactor (c i) (y j))

/-- The second logarithmic parameter derivative of the reciprocal product. -/
def compactHessian {k : ℕ} (M : ℝ) (a c y : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, ((y j / M * reciprocalFactor (a i) (y j)) ^ 2 +
    (y j / M * reciprocalFactor (c i) (y j)) ^ 2)

/-- The mean with respect to the normalized ordered, tilted Vandermonde density. -/
def compactMean {k : ℕ} (a c : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ y in orderedChamber 1, (orderedDifferences y ^ 2 * compactTilt a c y) * f y) /
    compactNormalizer a c

private theorem hasDerivAt_prod_mul_sum {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {r : ι → ℝ} {b : ℝ}
    (h : ∀ i, HasDerivAt (f i) (f i b * r i) b) :
    HasDerivAt (fun t => ∏ i, f i t) ((∏ i, f i b) * ∑ i, r i) b := by
  classical
  convert HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h i) using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul _ _ hi]

section Derivatives

variable {k : ℕ} (N m : ℝ) (U X : Fin k → ℝ)

private abbrev a (b : ℝ) (i : Fin k) : ℝ := (m + b - U i) / (N + m)
private abbrev c (b : ℝ) (i : Fin k) : ℝ := (m - b - X i) / (N + m)

local notation "A" => a N m U
local notation "C" => c N m X
local notation "M" => (N + m)

private def parameterRegion : Set ℝ :=
  {b | (∀ i, 0 < N - b + U i) ∧ ∀ i, 0 < N + b + X i}

local notation "J" => parameterRegion N U X
local notation "B" => (Icc (0 : Fin k → ℝ) 1)
local notation "μ" => (volume.restrict (orderedChamber (k := k) 1))

private theorem parameterRegion_open : IsOpen J := by
  rw [show J = (⋂ i, {b : ℝ | 0 < N - b + U i}) ∩
      ⋂ i, {b : ℝ | 0 < N + b + X i} by ext b; simp [parameterRegion]]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop))

private theorem denominator_pos (hM : 0 < M) {b : ℝ} (hb : b ∈ J)
    {y : Fin k → ℝ} (hy : y ∈ B) (i j : Fin k) :
    0 < 1 - A b i * y j ∧ 0 < 1 - C b i * y j := by
  exact ⟨compactDenominator_pos ((div_lt_one hM).mpr (by linarith [hb.1 i]))
      ⟨hy.1 j, hy.2 j⟩,
    compactDenominator_pos ((div_lt_one hM).mpr (by linarith [hb.2 i])) ⟨hy.1 j, hy.2 j⟩⟩

private theorem reciprocal_hasDerivAt {f : ℝ → ℝ} {s b y : ℝ}
    (hf : HasDerivAt f s b) (h : 1 - f b * y ≠ 0) :
    HasDerivAt (fun t => reciprocalFactor (f t) y)
      (reciprocalFactor (f b) y * (s * y * reciprocalFactor (f b) y)) b := by
  have hd := ((hasDerivAt_const b (1 : ℝ)).sub (hf.mul_const y)).inv h
  change HasDerivAt (fun t => reciprocalFactor (f t) y)
    (-(0 - s * y) / (1 - f b * y) ^ 2) b at hd
  convert hd using 1
  simp only [reciprocalFactor, zero_sub, neg_neg, div_eq_mul_inv, ← inv_pow]
  ring

private theorem factor_derivatives (hM : 0 < M) {b : ℝ} (hb : b ∈ J)
    {y : Fin k → ℝ} (hy : y ∈ B) (i j : Fin k) :
    HasDerivAt (fun t => reciprocalFactor (A t i) (y j))
      (reciprocalFactor (A b i) (y j) * (y j / M * reciprocalFactor (A b i) (y j))) b ∧
    HasDerivAt (fun t => reciprocalFactor (C t i) (y j))
      (-(reciprocalFactor (C b i) (y j) * (y j / M * reciprocalFactor (C b i) (y j)))) b := by
  have ha : HasDerivAt (fun t => A t i) (1 / M) b := by
    simpa only [zero_add, sub_zero, Pi.add_apply, Pi.sub_apply, id_eq] using
      (((hasDerivAt_const b m).add (hasDerivAt_id b)).sub (hasDerivAt_const b (U i))).div_const M
  have hc : HasDerivAt (fun t => C t i) (-1 / M) b := by
    simpa only [zero_sub, sub_zero, Pi.sub_apply, id_eq] using (((hasDerivAt_const b m).sub
      (hasDerivAt_id b)).sub (hasDerivAt_const b (X i))).div_const M
  obtain ⟨hA, hC⟩ := denominator_pos N m U X hM hb hy i j
  constructor
  · convert reciprocal_hasDerivAt ha hA.ne' using 1
    simp only [div_eq_mul_inv]
    ring
  · convert reciprocal_hasDerivAt hc hC.ne' using 1
    simp only [div_eq_mul_inv]
    ring

private abbrev density (b : ℝ) (y : Fin k → ℝ) : ℝ :=
  orderedDifferences y ^ 2 * compactTilt (A b) (C b) y

local notation "W" => density N m U X
local notation "S" => fun b => compactScore M (A b) (C b)
local notation "Q" => fun b => compactHessian M (A b) (C b)
local notation "W₁" => fun b y => W b y * S b y
local notation "W₂" => fun b y => W b y * ((S b y) ^ 2 + Q b y)

private theorem density_hasDerivAt (hM : 0 < M) {b : ℝ} (hb : b ∈ J)
    {y : Fin k → ℝ} (hy : y ∈ B) :
    HasDerivAt (fun t => W t y) (W₁ b y) b := by
  have hpair (i j : Fin k) := factor_derivatives N m U X hM hb hy i j
  have htilt : HasDerivAt (fun t => compactTilt (A t) (C t) y)
      (compactTilt (A b) (C b) y * S b y) b := by
    apply hasDerivAt_prod_mul_sum
    intro i
    apply hasDerivAt_prod_mul_sum
    intro j
    convert (hpair i j).1.mul (hpair i j).2 using 1
    ring
  simpa only [mul_assoc] using htilt.const_mul (orderedDifferences y ^ 2)

private theorem score_hasDerivAt (hM : 0 < M) {b : ℝ} (hb : b ∈ J)
    {y : Fin k → ℝ} (hy : y ∈ B) :
    HasDerivAt (fun t => S t y) (Q b y) b := by
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  obtain ⟨hA, hC⟩ := factor_derivatives N m U X hM hb hy i j
  convert (hA.const_mul (y j / M)).sub (hC.const_mul (y j / M)) using 1
  ring

private theorem density_first_hasDerivAt (hM : 0 < M) {b : ℝ} (hb : b ∈ J)
    {y : Fin k → ℝ} (hy : y ∈ B) :
    HasDerivAt (fun t => W₁ t y) (W₂ b y) b := by
  convert (density_hasDerivAt N m U X hM hb hy).mul
    (score_hasDerivAt N m U X hM hb hy) using 1
  dsimp
  ring

private theorem factor_continuousOn (hM : 0 < M) (i j : Fin k) :
    ContinuousOn (fun p : ℝ × (Fin k → ℝ) => reciprocalFactor (A p.1 i) (p.2 j)) (J ×ˢ B) ∧
    ContinuousOn (fun p : ℝ × (Fin k → ℝ) => reciprocalFactor (C p.1 i) (p.2 j)) (J ×ˢ B) := by
  constructor <;> unfold reciprocalFactor
  · exact (show Continuous (fun p : ℝ × (Fin k → ℝ) => 1 - A p.1 i * p.2 j) by
      fun_prop).continuousOn.inv₀ fun p hp =>
        (denominator_pos N m U X hM hp.1 hp.2 i j).1.ne'
  · exact (show Continuous (fun p : ℝ × (Fin k → ℝ) => 1 - C p.1 i * p.2 j) by
      fun_prop).continuousOn.inv₀ fun p hp =>
        (denominator_pos N m U X hM hp.1 hp.2 i j).2.ne'

private theorem compact_continuousOn (hM : 0 < M) :
    ContinuousOn (fun p : ℝ × (Fin k → ℝ) => W p.1 p.2) (J ×ˢ B) ∧
    ContinuousOn (fun p : ℝ × (Fin k → ℝ) => S p.1 p.2) (J ×ˢ B) ∧
    ContinuousOn (fun p : ℝ × (Fin k → ℝ) => Q p.1 p.2) (J ×ˢ B) := by
  have hf := factor_continuousOn N m U X hM
  have hcoord (j : Fin k) :
      ContinuousOn (fun p : ℝ × (Fin k → ℝ) => p.2 j / M) (J ×ˢ B) :=
    (show Continuous (fun p : ℝ × (Fin k → ℝ) => p.2 j / M) by fun_prop).continuousOn
  refine ⟨?_, ?_, ?_⟩
  · exact ((differences_continuous.comp continuous_snd).pow 2).continuousOn.mul
      (continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ =>
        (hf i j).1.mul (hf i j).2)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hcoord j).mul (hf i j).1).sub ((hcoord j).mul (hf i j).2)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (((hcoord j).mul (hf i j).1).pow 2).add (((hcoord j).mul (hf i j).2).pow 2)

private theorem slice_integrable {v : ℝ → (Fin k → ℝ) → ℝ}
    (hv : ContinuousOn (fun p => v p.1 p.2) (J ×ˢ B)) {t : ℝ} (ht : t ∈ J) :
    Integrable (v t) μ := by
  have hcont : ContinuousOn (v t) B :=
    hv.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht, hy⟩)
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set chamber_subset_cube

private theorem integral_hasDerivAt {f g : ℝ → (Fin k → ℝ) → ℝ}
    (hf : ContinuousOn (fun p => f p.1 p.2) (J ×ˢ B))
    (hg : ContinuousOn (fun p => g p.1 p.2) (J ×ˢ B))
    (hd : ∀ t ∈ J, ∀ y ∈ B, HasDerivAt (fun s => f s y) (g t y) t)
    {b : ℝ} (hb : b ∈ J) :
    HasDerivAt (fun t => ∫ y, f t y ∂μ) (∫ y, g b y ∂μ) b := by
  have hJ : ∀ᶠ t in 𝓝 b, t ∈ J := (parameterRegion_open N U X).mem_nhds hb
  obtain ⟨l, r, _, hnb, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hJ
  have hrect : Icc l r ×ˢ B ⊆ J ×ˢ B := Set.prod_mono hsub Subset.rfl
  obtain ⟨bound, hbound⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((hg.mono hrect).norm)).bddAbove
  have hs := (orderedChamber_open (k := k) 1).measurableSet
  have hcube : ∀ᵐ y ∂μ, y ∈ B :=
    (ae_restrict_iff' hs).mpr (ae_of_all _ fun _ hy => chamber_subset_cube hy)
  have hsint (d : ℝ) : Integrable (fun _ : Fin k → ℝ => d) μ :=
    slice_integrable N U X (v := fun _ _ => d) continuousOn_const hb
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnb
    (hJ.mono fun _ ht => (slice_integrable N U X hf ht).aestronglyMeasurable)
    (slice_integrable N U X hf hb)
    (slice_integrable N U X hg hb).aestronglyMeasurable
    (hcube.mono fun y hy t ht => hbound ⟨(t, y), ⟨ht, hy⟩, rfl⟩)
    (hsint bound) (hcube.mono fun y hy t ht => hd t (hsub ht) y hy)).2

private theorem normalizer_derivatives (hM : 0 < M) {b : ℝ} (hb : b ∈ J) :
    HasDerivAt (fun t => compactNormalizer (A t) (C t)) (∫ y, W₁ b y ∂μ) b ∧
    HasDerivAt (fun t => ∫ y, W₁ t y ∂μ) (∫ y, W₂ b y ∂μ) b := by
  obtain ⟨hw, hs, hq⟩ := compact_continuousOn N m U X hM
  have hw₁ := hw.mul hs
  exact ⟨integral_hasDerivAt N U X hw hw₁
      (fun _ ht _ hy => density_hasDerivAt N m U X hM ht hy) hb,
    integral_hasDerivAt N U X hw₁ (hw.mul ((hs.pow 2).add hq))
      (fun _ ht _ hy => density_first_hasDerivAt N m U X hM ht hy) hb⟩

private theorem mem_parameterRegion {b : ℝ} (hb : b ∈ Icc (-N) N)
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) : b ∈ J :=
  ⟨fun i => by linarith [hb.2, (hU.2 i).1], fun i => by linarith [hb.1, (hX.2 i).1]⟩

local notation "Z" => fun t => compactNormalizer (A t) (C t)
local notation "I₁" => fun t => ∫ y, W₁ t y ∂μ
local notation "I₂" => fun t => ∫ y, W₂ t y ∂μ
local notation "K" => fun t => continuedCauchyCompound N t U X
local notation "L" => fun t => Real.log (continuedCauchyCompound N t U X)
local notation "P" =>
  (M⁻¹ ^ (k * k) * orderedDifferences U * orderedDifferences X)

private theorem kernel_locally_eq (hk : 0 < k) (hM : 0 < M) {b : ℝ} (hb : b ∈ J) :
    K =ᶠ[𝓝 b] (fun t => P * Z t) :=
  (show ∀ᶠ t in 𝓝 b, t ∈ J from (parameterRegion_open N U X).mem_nhds hb).mono fun t ht =>
    (continuedCauchyCompound_eq_compact_of_pos hk N m t hM U X ht.1 ht.2).1

/-- The first two real derivatives of the determinant, including at the endpoints
of the signed continuation interval. -/
theorem continuedCauchyCompound_derivatives (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℝ} (hb : b ∈ Icc (-N) N)
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    HasDerivAt K (P * I₁ b) b ∧ HasDerivAt (deriv K) (P * I₂ b) b := by
  have hM := add_pos hN hm
  have hb' := mem_parameterRegion N m U X hb hU hX
  have hfirst (t : ℝ) (ht : t ∈ J) : HasDerivAt K (P * I₁ t) t :=
    ((normalizer_derivatives N m U X hM ht).1.const_mul P).congr_of_eventuallyEq
      (kernel_locally_eq N m U X hk hM ht)
  have hJ : ∀ᶠ t in 𝓝 b, t ∈ J := (parameterRegion_open N U X).mem_nhds hb'
  have hsecond := (normalizer_derivatives N m U X hM hb').2.const_mul P
  exact ⟨hfirst b hb', hsecond.congr_of_eventuallyEq (hJ.mono fun t ht => (hfirst t ht).deriv)⟩

private theorem log_derivatives (hk : 0 < k) (hM : 0 < M)
    (hU : StrictMono U) (hX : StrictMono X) {b : ℝ} (hb : b ∈ J) :
    HasDerivAt L (I₁ b / Z b) b ∧
    HasDerivAt (deriv L) ((I₂ b * Z b - I₁ b * I₁ b) / Z b ^ 2) b := by
  have hP : 0 < P :=
    mul_pos (mul_pos (pow_pos (inv_pos.mpr hM) _) (differences_pos hU)) (differences_pos hX)
  have hZ (t : ℝ) (ht : t ∈ J) : 0 < Z t :=
    (continuedCauchyCompound_eq_compact_of_pos hk N m t hM U X ht.1 ht.2).2
  have hfirst (t : ℝ) (ht : t ∈ J) : HasDerivAt L (I₁ t / Z t) t := by
    have heq := kernel_locally_eq N m U X hk hM ht
    have hK := heq.eq_of_nhds
    have hd := (normalizer_derivatives N m U X hM ht).1.const_mul P
    have h := hd.congr_of_eventuallyEq heq
    convert h.log (hK.symm ▸ (mul_pos hP (hZ t ht)).ne') using 1
    rw [hK, mul_div_mul_left _ _ hP.ne']
  obtain ⟨h₁, h₂⟩ := normalizer_derivatives N m U X hM hb
  have hJ : ∀ᶠ t in 𝓝 b, t ∈ J := (parameterRegion_open N U X).mem_nhds hb
  exact ⟨hfirst b hb, (h₂.div h₁ (hZ b hb).ne').congr_of_eventuallyEq
    (hJ.mono fun t ht => (hfirst t ht).deriv)⟩

/-- Equation (5) for the actual determinant. Its log curvature is the tilted
mean of the reciprocal Hessian plus the tilted mean of the centered score
squared. The ordinary real derivatives exist at both endpoints. -/
theorem continuedCauchyCompound_logCurvature (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℝ} (hb : b ∈ Icc (-N) N)
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    let mean := compactMean (A b) (C b)
    let score := S b
    HasDerivAt L (mean score) b ∧
    HasDerivAt (deriv L)
      (mean (Q b) + mean (fun y => (score y - mean score) ^ 2)) b ∧
    0 ≤ mean (fun y => (score y - mean score) ^ 2) := by
  dsimp only
  have hM := add_pos hN hm
  have hb' := mem_parameterRegion N m U X hb hU hX
  have hZ := (continuedCauchyCompound_eq_compact_of_pos hk N m b hM U X hb'.1 hb'.2).2
  obtain ⟨h₁, h₂⟩ := log_derivatives N m U X hk hM hU.1 hX.1 hb'
  refine ⟨h₁, ?_, ?_⟩
  · obtain ⟨hw, hs, hq⟩ := compact_continuousOn N m U X hM
    let s : ℝ := I₁ b / Z b
    have hw₀ := slice_integrable N U X hw hb'
    have hw₁ := slice_integrable N U X (v := W₁) (hw.mul hs) hb'
    have hwsq := slice_integrable N U X (v := fun t y => W t y * S t y ^ 2) (hw.mul (hs.pow 2)) hb'
    have hwq := slice_integrable N U X (v := fun t y => W t y * Q t y) (hw.mul hq) hb'
    have hlin := hw₁.const_mul (2 * s)
    have hconst := hw₀.const_mul (s ^ 2)
    have hcenter : (∫ y, W b y * (S b y - s) ^ 2 ∂μ) =
        (∫ y, W b y * S b y ^ 2 ∂μ) - 2 * s * I₁ b + s ^ 2 * Z b := by
      change _ = (∫ y, W b y * S b y ^ 2 ∂μ) -
        2 * s * I₁ b + s ^ 2 * ∫ y, W b y ∂μ
      rw [← integral_const_mul (2 * s), ← integral_const_mul (s ^ 2)]
      change _ = (∫ y, W b y * S b y ^ 2 ∂μ) -
        (∫ y, (2 * s) * W₁ b y ∂μ) + ∫ y, s ^ 2 * W b y ∂μ
      calc
        _ = ∫ y, (W b y * S b y ^ 2 - (2 * s) * W₁ b y) + s ^ 2 * W b y ∂μ :=
          integral_congr_ae (ae_of_all _ fun y => by dsimp; ring)
        _ = _ := (integral_add (hwsq.sub hlin) hconst).trans
          (congrArg (· + _) (integral_sub hwsq hlin))
    have hsplit : I₂ b = (∫ y, W b y * S b y ^ 2 ∂μ) + ∫ y, W b y * Q b y ∂μ := by
      simp only [mul_add, integral_add hwsq hwq]
    convert h₂ using 1
    change (∫ y, W b y * Q b y ∂μ) / Z b + (∫ y, W b y * (S b y - s) ^ 2 ∂μ) / Z b = _
    rw [hcenter, hsplit]
    dsimp only [s]
    field_simp [hZ.ne']
    ring
  · apply div_nonneg _ hZ.le
    apply integral_nonneg_of_ae
    have hs := (orderedChamber_open (k := k) 1).measurableSet
    apply (ae_restrict_iff' hs).mpr
    refine ae_of_all _ fun y hy => mul_nonneg (mul_nonneg (sq_nonneg _) ?_) (sq_nonneg _)
    apply (compactTilt_pos _ _ (chamber_subset_cube hy)).le
    · exact fun i => (div_lt_one hM).mpr (by linarith [hb'.1 i])
    · exact fun i => (div_lt_one hM).mpr (by linarith [hb'.2 i])

private theorem reciprocal_sq_bound {z : ℝ} (hz : |z| < 1) :
    1 + 2 * z + z ^ 2 ≤ (1 - z)⁻¹ ^ 2 := by
  have hp : 0 < 1 - z := sub_pos.mpr (abs_lt.mp hz).2
  have hsq : z ^ 2 < 1 := by
    have hleft : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
    nlinarith [mul_pos hp hleft]
  rw [inv_pow, ← one_div]
  apply (le_div_iff₀ (pow_pos hp 2)).mpr
  nlinarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 2 - z ^ 2 by linarith)]

private abbrev powerSum (r : ℕ) (y : Fin k → ℝ) : ℝ := ∑ j, y j ^ r

private theorem hessian_strict_bound (hN : 0 < N) (hm : 0 < m) {b : ℝ}
    (hb : b ∈ Icc (-N) N) (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m)
    (hk : 0 < k) {y : Fin k → ℝ} (hy : y ∈ orderedChamber 1) :
    2 * (k : ℝ) * powerSum 2 y + (∑ i, ((A b i) ^ 2 + (C b i) ^ 2)) * powerSum 4 y <
      M ^ 2 * Q b y := by
  have hM := add_pos hN hm
  have ha (i : Fin k) : |A b i| < 1 :=
    abs_lt.mpr ⟨(lt_div_iff₀ hM).mpr (by linarith [hb.1, (hU.2 i).2]),
      (div_lt_one hM).mpr (by linarith [hb.2, (hU.2 i).1])⟩
  have hc (i : Fin k) : |C b i| < 1 :=
    abs_lt.mpr ⟨(lt_div_iff₀ hM).mpr (by linarith [hb.2, (hX.2 i).2]),
      (div_lt_one hM).mpr (by linarith [hb.1, (hX.2 i).1])⟩
  have hmul (z : ℝ) (hz : |z| < 1) (j : Fin k) : |z * y j| < 1 := by
    rw [abs_mul, abs_of_pos (hy.2 j).1]
    exact (mul_le_of_le_one_right (abs_nonneg z) (hy.2 j).2.le).trans_lt hz
  have hsum (i : Fin k) : 0 < A b i + C b i := by
    change 0 < (m + b - U i) / M + (m - b - X i) / M
    rw [← add_div]
    exact div_pos (by linarith [(hU.2 i).2, (hX.2 i).2]) hM
  have hrow (i : Fin k) :
      2 * powerSum 2 y + (2 * (A b i + C b i)) * powerSum 3 y +
          ((A b i) ^ 2 + (C b i) ^ 2) * powerSum 4 y ≤
        ∑ j, M ^ 2 * ((y j / M * reciprocalFactor (A b i) (y j)) ^ 2 +
          (y j / M * reciprocalFactor (C b i) (y j)) ^ 2) := by
    simp only [powerSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (reciprocal_sq_bound (hmul _ (ha i) j))
        (reciprocal_sq_bound (hmul _ (hc i) j))) (sq_nonneg (y j))
    convert h using 1
    · ring
    · unfold reciprocalFactor
      field_simp [hM.ne']
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at h
  have hQ : M ^ 2 * Q b y = ∑ i, ∑ j, M ^ 2 *
      ((y j / M * reciprocalFactor (A b i) (y j)) ^ 2 +
        (y j / M * reciprocalFactor (C b i) (y j)) ^ 2) := by
    simp only [compactHessian, Finset.mul_sum]
  rw [← hQ] at h
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hlin : 0 < (∑ i, 2 * (A b i + C b i)) * powerSum 3 y :=
    mul_pos (Finset.sum_pos (fun i _ => mul_pos (by norm_num) (hsum i)) Finset.univ_nonempty)
      (Finset.sum_pos (fun j _ => pow_pos (hy.2 j).1 _) Finset.univ_nonempty)
  have heq (r : ℕ) :
      ((∑ i, (A b i) ^ 2) + ∑ i, (C b i) ^ 2) * powerSum r y =
        (∑ i, ((A b i) ^ 2 + (C b i) ^ 2)) * powerSum r y := by
    rw [Finset.sum_add_distrib]
  rw [← heq]
  linarith only [h, hlin]

/-- Strict quantitative curvature gap, in every positive dimension and at every
signed parameter in the closed continuation interval. -/
theorem continuedCauchyCompound_logCurvature_gap (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℝ} (hb : b ∈ Icc (-N) N)
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    ((k : ℝ) ^ 2 * (3 * (k : ℝ) ^ 2 - 1)) / ((4 * (k : ℝ) ^ 2 - 1) * M ^ 2) +
      (compactMean (0 : Fin k → ℝ) 0 (fun y => ∑ j, y j ^ 4) / M ^ 2) *
        (∑ i, ((A b i) ^ 2 + (C b i) ^ 2)) < deriv (deriv L) b := by
  have hM := add_pos hN hm
  have hb' := mem_parameterRegion N m U X hb hU hX
  have ha (i : Fin k) : A b i < 1 := (div_lt_one hM).mpr (by linarith [hb'.1 i])
  have hc (i : Fin k) : C b i < 1 := (div_lt_one hM).mpr (by linarith [hb'.2 i])
  have hZ : 0 < Z b := compactNormalizer_pos _ _ ha hc
  let d : ℝ := ∑ i, ((A b i) ^ 2 + (C b i) ^ 2)
  let mean := compactMean (A b) (C b)
  let base := compactMean (0 : Fin k → ℝ) 0
  have hmean (r : ℕ) : base (powerSum r) ≤ mean (powerSum r) := by
    simpa only [base, mean, compactMean, powerSum, compactTilt, reciprocalFactor, Pi.zero_apply, zero_mul,
      sub_zero, inv_one, mul_one, Finset.prod_const_one, mul_assoc] using
      continuedCauchyCompound_powerSum_comparison N m b hN hm hb U X hU hX r
  have hbase : base (powerSum 2) = (k : ℝ) * (3 * (k : ℝ) ^ 2 - 1) /
      (2 * (4 * (k : ℝ) ^ 2 - 1)) := by
    simpa only [base, compactMean, powerSum, compactTilt, reciprocalFactor, Pi.zero_apply, zero_mul,
      sub_zero, inv_one, mul_one, one_mul, mul_zero, Finset.prod_const_one, mul_comm] using
      ordered_sqVandermonde_secondMoment hk
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcomp := add_le_add (mul_le_mul_of_nonneg_left (hmean 2) (by positivity : 0 ≤ 2 * (k : ℝ)))
    (mul_le_mul_of_nonneg_left (hmean 4) hd)
  have hstrict : 2 * (k : ℝ) * mean (powerSum 2) + d * mean (powerSum 4) <
      M ^ 2 * mean (Q b) := by
    obtain ⟨hw, _, hq⟩ := compact_continuousOn N m U X hM
    have hpower (r : ℕ) : ContinuousOn (fun p : ℝ × (Fin k → ℝ) => powerSum r p.2) (J ×ˢ B) :=
      (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_snd).pow r).continuousOn
    let f₂ (t : ℝ) (y : Fin k → ℝ) := W t y * powerSum 2 y
    let f₄ (t : ℝ) (y : Fin k → ℝ) := W t y * powerSum 4 y
    let g (t : ℝ) (y : Fin k → ℝ) := W t y * Q t y
    have h₂ := (slice_integrable N U X (v := f₂) (hw.mul (hpower 2)) hb').const_mul (2 * (k : ℝ))
    have h₄ := (slice_integrable N U X (v := f₄) (hw.mul (hpower 4)) hb').const_mul d
    have hg := (slice_integrable N U X (v := g) (hw.mul hq) hb').const_mul (M ^ 2)
    let diff (y : Fin k → ℝ) := M ^ 2 * g b y - (2 * (k : ℝ) * f₂ b y + d * f₄ b y)
    have hpos (y : Fin k → ℝ) (hy : y ∈ orderedChamber 1) : 0 < diff y := by
      have hwpos : 0 < W b y :=
        mul_pos (pow_pos (differences_pos hy.1) _) (compactTilt_pos ha hc (chamber_subset_cube hy))
      have h := mul_lt_mul_of_pos_left (hessian_strict_bound N m U X hN hm hb hU hX hk hy) hwpos
      dsimp only [diff, g, f₂, f₄, d]
      nlinarith only [h]
    have hopen := orderedChamber_open (k := k) 1
    have hint : 0 < ∫ y, diff y ∂μ := by
      apply (integral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ fun y hy => (hpos y hy).le))
        (hg.sub (h₂.add h₄))).mpr
      rw [Measure.restrict_apply' hopen.measurableSet]
      exact (hopen.measure_pos volume orderedChamber_nonempty).trans_le
        (measure_mono (fun y hy => ⟨(hpos y hy).ne', hy⟩))
    have hdiff : (∫ y, diff y ∂μ) = M ^ 2 * (∫ y, g b y ∂μ) -
        (2 * (k : ℝ) * (∫ y, f₂ b y ∂μ) + d * (∫ y, f₄ b y ∂μ)) := by
      calc
        _ = (∫ y, M ^ 2 * g b y ∂μ) -
            (∫ y, ((fun z => 2 * (k : ℝ) * f₂ b z) + fun z => d * f₄ b z) y ∂μ) :=
          integral_sub hg (h₂.add h₄)
        _ = _ := congrArg₂ (· - ·) (integral_const_mul _ _)
          ((integral_add h₂ h₄).trans
            (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _)))
    have h := (div_lt_div_iff_of_pos_right hZ).mpr (sub_pos.mp (hdiff ▸ hint))
    dsimp only [mean, compactMean]
    change 2 * (k : ℝ) * ((∫ y, f₂ b y ∂μ) / Z b) +
      d * ((∫ y, f₄ b y ∂μ) / Z b) < M ^ 2 * ((∫ y, g b y ∂μ) / Z b)
    simpa only [mul_div_assoc, add_div] using h
  obtain ⟨_, hc', hv⟩ := continuedCauchyCompound_logCurvature N m U X hk hN hm hb hU hX
  have hcurv : mean (Q b) ≤ deriv (deriv L) b := by
    rw [hc'.deriv]
    exact le_add_of_nonneg_right hv
  have h : (2 * (k : ℝ) * base (powerSum 2) + d * base (powerSum 4)) / M ^ 2 <
      deriv (deriv L) b := by
    apply (div_lt_iff₀ (pow_pos hM 2)).mpr
    rw [mul_comm (deriv (deriv L) b)]
    exact (hcomp.trans_lt hstrict).trans_le (mul_le_mul_of_nonneg_left hcurv (sq_nonneg M))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkden : (4 * (k : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
  change _ + (base (powerSum 4) / M ^ 2) * d < _
  convert h using 1
  rw [hbase]
  field_simp [hM.ne', hkden]
  <;> ring

end Derivatives

end
end D5.S3.Analytic.Fourier.CauchyCompoundCurvature
