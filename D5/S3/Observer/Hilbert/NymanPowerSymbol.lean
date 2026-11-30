/- GID: D5/S3/Observer/Hilbert/NymanPowerSymbol
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanPowerSymbol
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The minimum of the autocorrelation symbol is the sharp power-supported Nyman synthesis bound. -/

import D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.NatAbs

/-! The autocorrelation of the fractional-part vectors yields the Toeplitz symbol
of normalized Nyman synthesis on powers of one integer base. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanPowerSymbol

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance

noncomputable section

/-- The multiplicative autocorrelation of the fractional-part function. -/
def autocorrelation (a : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Int.fract t * Int.fract (a * t) / t ^ 2

private theorem reciprocal_substitution (g : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), g x) = ∫ t in Ioi (0 : ℝ), g t⁻¹ / t ^ 2 := by
  rw [← integral_comp_rpow_Ioi g (p := -1) (by norm_num : (-1 : ℝ) ≠ 0)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  change (|(-1 : ℝ)| * t ^ ((-1 : ℝ)-1)) • g (t ^ (-1 : ℝ)) = g t⁻¹ / t ^ (2 : ℕ)
  have hpower : t ^ ((-1 : ℝ) - 1) = (t ^ (2 : ℕ))⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht0, Real.rpow_two]
  rw [hpower, Real.rpow_neg_one]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem arithmetic_gram (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ⟪sourceVector m hm, sourceVector n hn⟫_ℂ =
      (((m : ℝ)⁻¹ * autocorrelation ((m : ℝ) / n)) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let g (x : ℝ) := Int.fract (1 / x) * Int.fract ((m : ℝ) / n * (1 / x))
  rw [L2.inner_def]
  calc
    _ = (↑(∫ x in Ioi (0 : ℝ), g ((m : ℝ) * x)) : ℂ) := by
      change (∫ x, ⟪sourceVector m hm x, sourceVector n hn x⟫_ℂ ∂positiveMeasure) =
        Complex.ofReal (∫ x, g ((m : ℝ) * x) ∂positiveMeasure)
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      have hpos : ∀ᵐ x ∂positiveMeasure, x ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      filter_upwards [sourceVector_coe_ae m hm, sourceVector_coe_ae n hn, hpos] with x hx hy hpx
      have hx0 : 0 < x := hpx
      have hquot : (m : ℝ) / n * (1 / ((m : ℝ) * x)) = 1 / ((n : ℝ) * x) := by
        field_simp [hm0.ne', hn0.ne', hx0.ne']
      dsimp only [g]
      rw [hquot]
      simp [hx, hy, RCLike.inner_apply, mul_comm]
    _ = (↑((m : ℝ)⁻¹ * ∫ x in Ioi (0 : ℝ), g x) : ℂ) := by
      rw [integral_comp_mul_left_Ioi g 0 hm0, mul_zero, smul_eq_mul]
    _ = _ := by
      apply congrArg Complex.ofReal
      apply congrArg (fun t : ℝ => (m : ℝ)⁻¹ * t)
      rw [reciprocal_substitution g]
      unfold autocorrelation
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp [g, one_div]

private theorem power_gram (p a b : ℕ) (hp : 2 ≤ p) (hab : a ≤ b) :
    ⟪sourceVector (p ^ a) (Nat.succ_le_of_lt (pow_pos (by omega) a)),
      sourceVector (p ^ b) (Nat.succ_le_of_lt (pow_pos (by omega) b))⟫_ℂ =
      ((((p : ℝ)^a)⁻¹ * autocorrelation (((p : ℝ) ^ (b-a))⁻¹)) : ℝ) := by
  rw [arithmetic_gram]
  push_cast
  have he : (p : ℝ) ^ b = (p : ℝ) ^ a * (p : ℝ) ^ (b-a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  rw [he]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have heq : (p : ℝ) ^ a / ((p : ℝ) ^ a * (p : ℝ) ^ (b-a)) =
      ((p : ℝ) ^ (b-a))⁻¹ := by field_simp
  rw [heq]

private def normalizedPower (p : ℕ) (hp : 2 ≤ p) (a : ℕ) : Carrier :=
  (Real.sqrt ((p : ℝ) ^ a) : ℂ) •
    sourceVector (p ^ a) (Nat.succ_le_of_lt (pow_pos (by omega) a))

private theorem normalized_of_le (p : ℕ) (hp : 2 ≤ p) (a b : ℕ) (hab : a ≤ b) :
    ⟪normalizedPower p hp a, normalizedPower p hp b⟫_ℂ =
      (↑(Real.sqrt ((p : ℝ) ^ (b-a)) * autocorrelation (((p : ℝ) ^ (b-a))⁻¹)) : ℂ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpa : 0 < (p : ℝ) ^ a := pow_pos hp0 _
  have he : (p : ℝ) ^ b = (p : ℝ) ^ a * (p : ℝ) ^ (b-a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  have hi := power_gram p a b hp hab
  unfold normalizedPower
  rw [inner_smul_left, inner_smul_right, hi]
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [he, Real.sqrt_mul hpa.le]
  rw [show Real.sqrt ((p : ℝ) ^ a) * (Real.sqrt ((p : ℝ) ^ a) *
      Real.sqrt ((p : ℝ) ^ (b-a)) * (((p : ℝ) ^ a)⁻¹ *
      autocorrelation (((p : ℝ) ^ (b-a))⁻¹))) =
      (Real.sqrt ((p : ℝ) ^ a)) ^ 2 * Real.sqrt ((p : ℝ) ^ (b-a)) *
      (((p : ℝ) ^ a)⁻¹ * autocorrelation (((p : ℝ) ^ (b-a))⁻¹)) by ring,
    Real.sq_sqrt hpa.le]
  field_simp

private theorem normalized_gram (p : ℕ) (hp : 2 ≤ p) (a b : ℕ) :
    ⟪normalizedPower p hp a, normalizedPower p hp b⟫_ℂ =
      (↑(Real.sqrt ((p : ℝ) ^ (max a b - min a b)) *
        autocorrelation (((p : ℝ) ^ (max a b - min a b))⁻¹)) : ℂ) := by
  by_cases hab : a ≤ b
  · simpa [max_eq_right hab, min_eq_left hab] using normalized_of_le p hp a b hab
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    rw [← inner_conj_symm, normalized_of_le p hp b a hba]
    simp [max_eq_left hba, min_eq_right hba]

private theorem autocorrelation_upper {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    autocorrelation a ≤ a * (2 + Real.log a⁻¹) := by
  let f (t : ℝ) := Int.fract t * Int.fract (a * t) / t ^ 2
  change (∫ t in Ioi 0, f t) ≤ _
  have hm : Measurable f := by
    dsimp only [f]
    fun_prop
  have hnonneg (t : ℝ) : 0 ≤ f t := by
    exact div_nonneg (mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _)) (sq_nonneg _)
  have hfract (t : ℝ) (ht : 0 ≤ t) : Int.fract t ≤ t := by
    have hfloor : (0 : ℝ) ≤ (⌊t⌋ : ℤ) := by exact_mod_cast (Int.floor_nonneg.mpr ht)
    exact sub_le_self _ hfloor
  have hcut : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha1
  have hcut_pos : 0 < a⁻¹ := inv_pos.mpr ha
  have hfront (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : f t ≤ a := by
    apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr
    calc
      Int.fract t * Int.fract (a * t) ≤ t * (a * t) :=
        mul_le_mul (hfract t ht.1.le) (hfract _ (mul_nonneg ha.le ht.1.le))
          (Int.fract_nonneg _) ht.1.le
      _ = a * t ^ 2 := by ring
  have hmid (t : ℝ) (ht : t ∈ Ioc 1 a⁻¹) : f t ≤ a * t⁻¹ := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
    calc
      Int.fract t * Int.fract (a * t) ≤ 1 * (a * t) :=
        mul_le_mul (Int.fract_lt_one _).le (hfract _ (mul_nonneg ha.le ht0.le))
          (Int.fract_nonneg _) zero_le_one
      _ = a * t⁻¹ * t ^ 2 := by field_simp
  have hpow (t : ℝ) (ht : 0 < t) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_two]
  have htail (t : ℝ) (ht : t ∈ Ioi a⁻¹) : f t ≤ t ^ (-2 : ℝ) := by
    have ht0 : 0 < t := hcut_pos.trans ht
    rw [hpow t ht0, ← one_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    calc
      Int.fract t * Int.fract (a * t) ≤ 1 * 1 :=
        mul_le_mul (Int.fract_lt_one _).le (Int.fract_lt_one _).le
          (Int.fract_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have compareOn {s : Set ℝ} {g : ℝ → ℝ} (hs : MeasurableSet s)
      (hg : IntegrableOn g s) (hle : ∀ t ∈ s, f t ≤ g t) :
      IntegrableOn f s ∧ (∫ t in s, f t) ≤ (∫ t in s, g t) := by
    have hf : IntegrableOn f s := hg.mono' hm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hs] with t ht
      exact (Real.norm_of_nonneg (hnonneg t)).symm ▸ hle t ht)
    exact ⟨hf, setIntegral_mono_on hf hg hs hle⟩
  have hfrontInt : IntervalIntegrable (fun _ : ℝ => a) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hmidInt : IntervalIntegrable (fun t : ℝ => a * t⁻¹) volume 1 a⁻¹ := by
    apply ContinuousOn.intervalIntegrable_of_Icc hcut
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => (zero_lt_one.trans_le ht.1).ne')
  obtain ⟨hf, hIf⟩ := compareOn measurableSet_Ioc
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfrontInt) hfront
  obtain ⟨hm, hIm⟩ := compareOn measurableSet_Ioc
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcut).mp hmidInt) hmid
  obtain ⟨ht, hIt⟩ := compareOn measurableSet_Ioi
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hcut_pos) htail
  have hIf' : (∫ t in Ioc (0 : ℝ) 1, f t) ≤ a := by
    simpa [← intervalIntegral.integral_of_le zero_le_one] using hIf
  have hIm' : (∫ t in Ioc 1 a⁻¹, f t) ≤ a * Real.log a⁻¹ := by
    calc
      _ ≤ (∫ t in Ioc 1 a⁻¹, a * t⁻¹) := hIm
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hcut, intervalIntegral.integral_const_mul,
          integral_inv_of_pos zero_lt_one hcut_pos, div_one]
  have hIt' : (∫ t in Ioi a⁻¹, f t) ≤ a := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hcut_pos] at hIt
    norm_num [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at hIt
    exact hIt
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hcut),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hf.union hm).mono_set Ioc_subset_Ioc_union_Ioc) ht,
    ← Ioc_union_Ioc_eq_Ioc zero_le_one hcut,
    setIntegral_union (by
      refine Set.disjoint_left.mpr ?_
      exact fun _ hx hy => (not_lt_of_ge hx.2) hy.1) measurableSet_Ioc hf hm]
  linarith

/-- The autocorrelation of two normalized vectors at exponent difference `k`. -/
def powerCoeff (p : ℕ) (k : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) ^ k) * autocorrelation (((p : ℝ) ^ k)⁻¹)

private theorem powerCoeff_nonneg (p k : ℕ) : 0 ≤ powerCoeff p k := by
  unfold powerCoeff autocorrelation
  refine mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi ?_)
  intro t _
  exact div_nonneg (mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _)) (sq_nonneg _)

private theorem powerCoeff_le (p k : ℕ) (hp : 2 ≤ p) :
    powerCoeff p k ≤ ((Real.sqrt (p : ℝ))⁻¹) ^ k * (2 + k * Real.log p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  have hpow : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 _
  have hbound := autocorrelation_upper (inv_pos.mpr hpow)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
  unfold powerCoeff
  refine (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)).trans_eq ?_
  rw [inv_inv, Real.log_pow, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp0.le]
  have hs : (p : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) = Real.sqrt p ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp0.le, mul_comm]
  rw [hs, ← inv_pow, ← mul_pow]
  have he : Real.sqrt (p : ℝ) * (p : ℝ)⁻¹ = (Real.sqrt p)⁻¹ := by
    have hpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    calc
      _ = Real.sqrt (p : ℝ) * ((Real.sqrt (p : ℝ)) ^ 2)⁻¹ := by
        rw [Real.sq_sqrt hp0.le]
      _ = _ := by field_simp
  rw [he]

private theorem powerCoeff_summable (p : ℕ) (hp : 2 ≤ p) : Summable (powerCoeff p) := by
  let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hs : (1 : ℝ) < Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hp1
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_lt_one_of_one_lt₀ hs
  have ha : Summable (fun k : ℕ => 2 * r ^ k) :=
    (summable_geometric_of_norm_lt_one hr).mul_left 2
  have hb : Summable (fun k : ℕ => Real.log p * ((k : ℝ) * r ^ k)) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (Real.log p)
  have hmajor : Summable (fun k : ℕ => r ^ k * (2 + k * Real.log p)) :=
    (ha.add hb).congr (fun k => by ring)
  exact hmajor.of_nonneg_of_le (powerCoeff_nonneg p) (fun k => powerCoeff_le p k hp)

/-- The real Fourier symbol of the normalized power-supported Gram form. -/
def symbol (p : ℕ) (θ : ℝ) : ℝ :=
  powerCoeff p 0 + 2 * ∑' k : ℕ, powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ)

private theorem cosineTerm_bound (p k : ℕ) (θ : ℝ) :
    ‖powerCoeff p k * Real.cos ((k : ℝ) * θ)‖ ≤ powerCoeff p k := by
  rw [norm_mul, Real.norm_of_nonneg (powerCoeff_nonneg p k), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (powerCoeff_nonneg p k) (abs_le.mpr
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

private theorem symbol_continuous (p : ℕ) (hp : 2 ≤ p) : Continuous (symbol p) := by
  have hsum : Summable (fun k : ℕ => powerCoeff p (k + 1)) :=
    (summable_nat_add_iff 1).mpr (powerCoeff_summable p hp)
  have hcont : Continuous (fun θ => ∑' k : ℕ, powerCoeff p (k + 1) *
      Real.cos ((k + 1 : ℕ) * θ)) := by
    exact continuous_tsum (fun k => by fun_prop) hsum (fun k => cosineTerm_bound p (k + 1))
  exact continuous_const.add (continuous_const.mul hcont)

private def normalizedSynthesis (p : ℕ) (hp : 2 ≤ p) (N : ℕ) (c : ℕ → ℂ) : Carrier :=
  ∑ a ∈ Finset.range N, c a • normalizedPower p hp a

local notation "Period" => (2 * Real.pi)
local notation "PhaseCircle" => AddCircle Period

private def character (k : ℤ) : C(PhaseCircle, ℂ) := fourier k
private def phaseMeasure : Measure PhaseCircle :=
  @AddCircle.haarAddCircle Period ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure phaseMeasure := by
  unfold phaseMeasure
  infer_instance

private theorem character_re (n : ℤ) (θ : ℝ) :
    (character n (θ : PhaseCircle)).re = Real.cos (n * θ) := by
  unfold character
  rw [fourier_coe_apply, show (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (θ : ℂ) /
      (↑Period : ℂ)) = (↑((n : ℝ) * θ) : ℂ) * Complex.I by
    push_cast
    field_simp [Real.pi_ne_zero]]
  exact Complex.exp_ofReal_mul_I_re _

private theorem character_norm (n : ℤ) (x : PhaseCircle) : ‖character n x‖ = 1 := by
  unfold character
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem character_integral (n : ℤ) :
    (∫ x, character n x ∂phaseMeasure) = if n = 0 then 1 else 0 := by
  let _ : Fact (0 < Period) := ⟨Real.two_pi_pos⟩
  have h := congrFun (fourierCoeff_fourier (T := Period) n) 0
  simpa [fourierCoeff, fourier_zero, character, phaseMeasure, Pi.single_apply, eq_comm] using h

private def symbolTerm (p k : ℕ) (x : PhaseCircle) : ℂ :=
  (powerCoeff p (k + 1) : ℂ) * (character (k + 1 : ℕ) x + character (-(k + 1 : ℕ) : ℤ) x)

private def circleSymbol (p : ℕ) (x : PhaseCircle) : ℂ :=
  (powerCoeff p 0 : ℂ) + ∑' k : ℕ, symbolTerm p k x

private theorem symbolTerm_bound (p k : ℕ) (x : PhaseCircle) :
    ‖symbolTerm p k x‖ ≤ 2 * powerCoeff p (k + 1) := by
  unfold symbolTerm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (powerCoeff_nonneg p _)]
  have h := norm_add_le (character (k + 1 : ℕ) x) (character (-(k + 1 : ℕ) : ℤ) x)
  rw [character_norm, character_norm, one_add_one_eq_two] at h
  calc
    _ ≤ powerCoeff p (k + 1) * 2 := mul_le_mul_of_nonneg_left h (powerCoeff_nonneg p _)
    _ = _ := mul_comm _ _

private theorem symbolTerm_continuous (p k : ℕ) : Continuous (symbolTerm p k) :=
  continuous_const.mul ((character _).continuous.add (character _).continuous)

private theorem symbolTerm_major_summable (p : ℕ) (hp : 2 ≤ p) :
    Summable (fun k : ℕ => 2 * powerCoeff p (k + 1)) :=
  ((summable_nat_add_iff 1).mpr (powerCoeff_summable p hp)).mul_left 2

private theorem circleSymbol_continuous (p : ℕ) (hp : 2 ≤ p) : Continuous (circleSymbol p) :=
  continuous_const.add (continuous_tsum (symbolTerm_continuous p)
    (symbolTerm_major_summable p hp) (symbolTerm_bound p))

private theorem circleSymbol_re (p : ℕ) (hp : 2 ≤ p) (θ : ℝ) :
    (circleSymbol p (θ : PhaseCircle)).re = symbol p θ := by
  have hs : Summable (fun k => symbolTerm p k (θ : PhaseCircle)) :=
    (symbolTerm_major_summable p hp).of_norm_bounded (fun k => symbolTerm_bound p k _)
  unfold circleSymbol symbol
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_tsum hs, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  simp only [symbolTerm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_re, character_re, Int.cast_neg, Int.cast_natCast, neg_mul,
    Real.cos_neg]
  ring

private theorem character_mul (m n : ℤ) (x : PhaseCircle) :
    character m x * character n x = character (m + n) x :=
  fourier_add.symm

private theorem symbolTerm_shift_integral (p k : ℕ) (n : ℤ) :
    (∫ x, character (-n) x * symbolTerm p k x ∂phaseMeasure) =
      (powerCoeff p (k + 1) : ℂ) *
        ((if (↑(k + 1) : ℤ) = n then 1 else 0) +
          (if -(↑(k + 1) : ℤ) = n then 1 else 0)) := by
  let _ : Fact (0 < Period) := ⟨Real.two_pi_pos⟩
  have hf : (fun x => character (-n) x * symbolTerm p k x) =
      fun x => (powerCoeff p (k + 1) : ℂ) *
        (character ((k + 1 : ℕ) + -n) x + character (-(k + 1 : ℕ) + -n) x) := by
    funext x
    unfold symbolTerm
    rw [mul_left_comm, mul_add, ← character_mul, ← character_mul]
    ring_nf
  rw [hf, integral_const_mul, integral_add ((character _).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((character _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    character_integral, character_integral]
  simp [add_neg_eq_zero]

private theorem circleSymbol_coefficient (p : ℕ) (hp : 2 ≤ p) (n : ℤ) :
    (∫ x, character (-n) x * circleSymbol p x ∂phaseMeasure) =
      (powerCoeff p n.natAbs : ℂ) := by
  let _ : Fact (0 < Period) := ⟨Real.two_pi_pos⟩
  let g (k : ℕ) (x : PhaseCircle) := character (-n) x * symbolTerm p k x
  have hgcont (k : ℕ) : Continuous (g k) := (character _).continuous.mul (symbolTerm_continuous p k)
  have hg (k : ℕ) : Integrable (g k) phaseMeasure :=
    (hgcont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound (k : ℕ) (x : PhaseCircle) : ‖g k x‖ ≤ 2 * powerCoeff p (k + 1) := by
    dsimp only [g]
    rw [norm_mul, character_norm, one_mul]
    exact symbolTerm_bound p k x
  have hsum : Summable (fun k => ∫ x, ‖g k x‖ ∂phaseMeasure) :=
    (symbolTerm_major_summable p hp).of_nonneg_of_le
      (fun k => integral_nonneg (fun x => norm_nonneg _))
      (fun k => by
        simpa using integral_mono (hg k).norm (integrable_const (2 * powerCoeff p (k + 1)))
          (hbound k))
  have hcont : Continuous (fun x => ∑' k, g k x) :=
    continuous_tsum hgcont (symbolTerm_major_summable p hp) hbound
  have hsplit (x : PhaseCircle) : character (-n) x * circleSymbol p x =
      (powerCoeff p 0 : ℂ) * character (-n) x + ∑' k, g k x := by
    unfold circleSymbol
    rw [mul_add, tsum_mul_left, mul_comm (character (-n) x) (powerCoeff p 0 : ℂ)]
  simp_rw [hsplit]
  have hfirst : Integrable (fun x => (powerCoeff p 0 : ℂ) * character (-n) x) phaseMeasure :=
    (continuous_const.mul (character (-n)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hfirst (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, character_integral, ← integral_tsum_of_summable_integral_norm hg hsum]
  simp_rw [g, symbolTerm_shift_integral]
  by_cases hn : n = 0
  · subst n
    have ht : (∑' k : ℕ, (powerCoeff p (k + 1) : ℂ) *
        ((if (↑(k + 1) : ℤ) = 0 then 1 else 0) +
          (if -(↑(k + 1) : ℤ) = 0 then 1 else 0))) = 0 := by
      calc
        _ = ∑' _ : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro k
          have hk : (↑(k + 1) : ℤ) ≠ 0 := by omega
          have hk' : -(↑(k + 1) : ℤ) ≠ 0 := by omega
          simp only [ite_eq_right hk, ite_eq_right hk', zero_add, mul_zero]
        _ = _ := tsum_zero
    simp only [neg_zero, ite_true, mul_one, Int.natAbs_zero, ht, add_zero]
  · have ha : n.natAbs ≠ 0 := by simpa using hn
    have hs : (∑' k : ℕ, (powerCoeff p (k + 1) : ℂ) *
        ((if (↑(k + 1) : ℤ) = n then 1 else 0) +
          (if -(↑(k + 1) : ℤ) = n then 1 else 0))) =
        (powerCoeff p n.natAbs : ℂ) := by
      rw [tsum_eq_single (n.natAbs - 1)]
      · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)]
        have hne : -n ≠ n := by omega
        by_cases hneg : n < 0
        · have hnabs : (n.natAbs : ℤ) = -n := by
            simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (neg_nonneg.mpr hneg.le)
          simp [hnabs, hne]
        · rw [Int.natAbs_of_nonneg (le_of_not_gt hneg)]
          simp [hne]
      · intro k hk
        have hp : (↑(k + 1) : ℤ) ≠ n := by
          intro h
          have := congrArg Int.natAbs h
          simp at this
          omega
        have hq : -(↑(k + 1) : ℤ) ≠ n := by
          intro h
          have := congrArg Int.natAbs h
          simp at this
          omega
        simp only [ite_eq_right hp, ite_eq_right hq, zero_add, mul_zero]
    simpa [hn] using hs

private def phasePolynomial (N : ℕ) (c : ℕ → ℂ) (x : PhaseCircle) : ℂ :=
  ∑ a ∈ Finset.range N, c a * character a x

private theorem polynomial_continuous (N : ℕ) (c : ℕ → ℂ) :
    Continuous (phasePolynomial N c) :=
  continuous_finsetSum _ (fun a _ => continuous_const.mul (character a).continuous)

private theorem polynomial_energy (N : ℕ) (c : ℕ → ℂ) (B : PhaseCircle → ℂ)
    (hB : Continuous B) (K : ℤ → ℂ)
    (hK : ∀ k : ℤ, (∫ x, character k x * B x ∂phaseMeasure) = K k) :
    (∫ x, (↑(‖phasePolynomial N c x‖ ^ 2) : ℂ) * B x ∂phaseMeasure) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        (starRingEnd ℂ) (c a) * c b * K ((b : ℤ) - a) := by
  let _ : Fact (0 < Period) := ⟨Real.two_pi_pos⟩
  have hterm (a b : ℕ) :
      Integrable (fun x => (starRingEnd ℂ) (c a) * c b *
        (character ((b : ℤ) - a) x * B x)) phaseMeasure := by
    have hc : Continuous (fun x => (starRingEnd ℂ) (c a) * c b *
        (character ((b : ℤ) - a) x * B x)) :=
      continuous_const.mul ((character ((b : ℤ) - a)).continuous.mul hB)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexpand (x : PhaseCircle) :
      (↑(‖phasePolynomial N c x‖ ^ 2) : ℂ) * B x =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        (starRingEnd ℂ) (c a) * c b * (character ((b : ℤ) - a) x * B x) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm (phasePolynomial N c x)]
    unfold phasePolynomial
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    have hstar : (starRingEnd ℂ) (character a x) = character (-(a : ℤ)) x :=
      fourier_neg.symm
    rw [map_mul, hstar]
    have hmul := character_mul (-(a : ℤ)) (b : ℤ) x
    rw [add_comm, ← sub_eq_add_neg] at hmul
    calc
      _ = (starRingEnd ℂ) (c a) * c b *
          ((character (-(a : ℤ)) x * character b x) * B x) := by ring
      _ = _ := by rw [hmul]
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hterm a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hterm a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, hK]

private theorem circleEnergy (N : ℕ) (c : ℕ → ℂ) :
    (∫ x, ‖phasePolynomial N c x‖ ^ 2 ∂phaseMeasure) =
      ∑ a ∈ Finset.range N, ‖c a‖ ^ 2 := by
  have h1 (k : ℤ) :
      (∫ x, character k x * (1 : ℂ) ∂phaseMeasure) = if k = 0 then 1 else 0 := by
    simp only [mul_one, character_integral]
  have h := polynomial_energy N c (fun _ => 1) continuous_const _ h1
  simp only [mul_one, integral_complex_ofReal] at h
  rw [← Complex.ofReal_inj]
  rw [h, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single a]
  · simp only [sub_self, ite_true, mul_one]
    rw [mul_comm]
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  · intro b _ hab
    have hne : (b : ℤ) - a ≠ 0 := by omega
    simp [hne]
  · exact fun h => (h ha).elim

private theorem weightedCircleEnergy (p : ℕ) (hp : 2 ≤ p) (N : ℕ) (c : ℕ → ℂ) :
    (∫ x, ‖phasePolynomial N c x‖ ^ 2 * (circleSymbol p x).re ∂phaseMeasure) =
      ‖normalizedSynthesis p hp N c‖ ^ 2 := by
  let _ : Fact (0 < Period) := ⟨Real.two_pi_pos⟩
  have hcoef (k : ℤ) :
      (∫ x, character k x * circleSymbol p x ∂phaseMeasure) = (powerCoeff p k.natAbs : ℂ) := by
    simpa only [neg_neg, Int.natAbs_neg] using circleSymbol_coefficient p hp (-k)
  have hc : Continuous (fun x => (↑(‖phasePolynomial N c x‖ ^ 2) : ℂ) * circleSymbol p x) :=
    (Complex.continuous_ofReal.comp ((polynomial_continuous N c).norm.pow 2)).mul
      (circleSymbol_continuous p hp)
  have hre : (∫ x, ‖phasePolynomial N c x‖ ^ 2 * (circleSymbol p x).re ∂phaseMeasure) =
      (∫ x, (↑(‖phasePolynomial N c x‖ ^ 2) : ℂ) * circleSymbol p x ∂phaseMeasure).re := by
    simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using
      integral_re (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hre, polynomial_energy N c _ (circleSymbol_continuous p hp) _ hcoef,
    @norm_sq_eq_re_inner ℂ]
  congr 1
  unfold normalizedSynthesis
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [inner_smul_left, inner_smul_right, normalized_gram]
  have he : ((b : ℤ) - a).natAbs = max a b - min a b := by
    by_cases hab : a ≤ b
    · rw [max_eq_right hab, min_eq_left hab, Int.natAbs_natCast_sub_natCast_of_ge hab]
    · have hba := (lt_of_not_ge hab).le
      rw [max_eq_left hba, min_eq_right hba, Int.natAbs_natCast_sub_natCast_of_le hba]
  rw [he, powerCoeff, mul_assoc]

private theorem lowerFromSymbol (p : ℕ) (hp : 2 ≤ p) (m : ℝ)
    (hm : ∀ θ ∈ Icc 0 Period, m ≤ symbol p θ) (N : ℕ) (c : ℕ → ℂ) :
    m * (∑ a ∈ Finset.range N, ‖c a‖ ^ 2) ≤ ‖normalizedSynthesis p hp N c‖ ^ 2 := by
  let _ : Fact (0 < Period) := ⟨Real.two_pi_pos⟩
  have hl (x : PhaseCircle) : m ≤ (circleSymbol p x).re := by
    let y := AddCircle.equivIoc Period 0 x
    have hy : (y : ℝ) ∈ Icc 0 Period := ⟨y.property.1.le, by simpa using y.property.2⟩
    have hyx : ((y : ℝ) : PhaseCircle) = x := AddCircle.coe_equivIoc
    rw [← hyx, circleSymbol_re p hp]
    exact hm _ hy
  rw [← circleEnergy, ← weightedCircleEnergy p hp, ← integral_const_mul]
  have hP := (polynomial_continuous N c).norm.pow 2
  have hS := Complex.continuous_re.comp (circleSymbol_continuous p hp)
  have h₁ : Continuous (fun x : PhaseCircle => m * ‖phasePolynomial N c x‖ ^ 2) :=
    continuous_const.mul hP
  have h₂ : Continuous (fun x : PhaseCircle =>
      ‖phasePolynomial N c x‖ ^ 2 * (circleSymbol p x).re) := hP.mul hS
  exact integral_mono (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => (mul_comm m _).trans_le (mul_le_mul_of_nonneg_left (hl x) (sq_nonneg _)))

private theorem character_shift (a : ℕ) (x y : PhaseCircle) :
    character a (-y) * character a x = (character 1 (x - y)) ^ a := by
  unfold character
  rw [fourier_apply, fourier_apply, fourier_one,
    ← Circle.coe_mul, ← AddCircle.toCircle_add, ← smul_add]
  rw [natCast_zsmul, add_comm (-y) x, ← sub_eq_add_neg]
  simpa only [Circle.coe_pow] using congrArg (fun z : Circle => (z : ℂ))
    (AddCircle.toCircle_nsmul (x - y) a)

private theorem phasePolynomial_off_center (N : ℕ) (x y : PhaseCircle) {d : ℝ}
    (hd : 0 < d) (hl : d ≤ ‖character 1 (x - y) - 1‖) :
    ‖phasePolynomial N (fun a => character a (-y)) x‖ ≤ 2 / d := by
  have he : phasePolynomial N (fun a => character a (-y)) x *
      (character 1 (x - y) - 1) = character 1 (x - y) ^ N - 1 := by
    unfold phasePolynomial
    simp_rw [character_shift]
    exact geom_sum_mul _ _
  have hb := norm_sub_le (character 1 (x - y) ^ N) 1
  rw [← he, norm_mul, norm_pow, character_norm, one_pow, norm_one, one_add_one_eq_two] at hb
  exact (le_div_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hb)

private theorem character_one_separates (x y : PhaseCircle) (h : character 1 (x - y) = 1) :
    x = y := by
  apply sub_eq_zero.mp
  apply AddCircle.injective_toCircle (show Period ≠ 0 from Real.two_pi_pos.ne')
  have h' : ((AddCircle.toCircle (x - y) : Circle) : ℂ) = 1 := by
    simpa only [character, fourier_one] using h
  exact Subtype.ext (by simpa only [AddCircle.toCircle_zero, Circle.coe_one] using h')

private theorem phaseEnergy_tendsto (p : ℕ) (hp : 2 ≤ p) (y : PhaseCircle) :
    Tendsto (fun N : ℕ =>
      ‖normalizedSynthesis p hp N (fun a => character a (-y))‖ ^ 2 / N)
      atTop (𝓝 (circleSymbol p y).re) := by
  let _ : Fact (0 < Period) := ⟨Real.two_pi_pos⟩
  let F : PhaseCircle → ℝ := fun x => (circleSymbol p x).re
  let D : PhaseCircle → ℝ := fun x => |F x - F y|
  let distance : PhaseCircle → ℝ := fun x => ‖character 1 (x - y) - 1‖
  let c : ℕ → ℂ := fun a => character a (-y)
  have hF : Continuous F := Complex.continuous_re.comp (circleSymbol_continuous p hp)
  have hD : Continuous D := (hF.sub continuous_const).abs
  have hdcont : Continuous distance :=
    (((character 1).continuous.comp (continuous_id.sub continuous_const)).sub continuous_const).norm
  obtain ⟨w, _, hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := PhaseCircle))
    hD.continuousOn
  have hDom (x : PhaseCircle) : D x ≤ D w := hmax (Set.mem_univ x)
  have hDnonneg (x : PhaseCircle) : 0 ≤ D x := abs_nonneg _
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have nex : ∃ d > 0, ∀ x, ε / 2 ≤ D x → d ≤ distance x := by
    let K : Set PhaseCircle := {x | ε / 2 ≤ D x}
    by_cases hk : K.Nonempty
    · have hclosed : IsClosed K := isClosed_le continuous_const hD
      obtain ⟨z, hz, hmin⟩ := hclosed.isCompact.exists_isMinOn hk hdcont.continuousOn
      have hd : 0 < distance z := by
        apply lt_of_le_of_ne (norm_nonneg _)
        intro hzero
        have hEq : character 1 (z - y) = 1 := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
        have hr := character_one_separates z y hEq
        subst z
        have hz' : ε / 2 ≤ |F y - F y| := hz
        rw [sub_self, abs_zero] at hz'
        exact (not_le_of_gt hhalf) hz'
      exact ⟨distance z, hd, fun x hx => hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hk ⟨x, hx⟩).elim⟩
  obtain ⟨d, hd, haway⟩ := nex
  let C := (2 / d) ^ 2 * D w
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (hDnonneg _)
  have hlimit : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlimit.eventually_lt_const hhalf] with N hN hlarge
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let E : PhaseCircle → ℝ := fun x => ‖phasePolynomial N c x‖ ^ 2
  have hE : Continuous E := (polynomial_continuous N c).norm.pow 2
  have hmass : (∫ x, E x ∂phaseMeasure) = N := by
    change (∫ x, ‖phasePolynomial N c x‖ ^ 2 ∂phaseMeasure) = N
    rw [circleEnergy]
    simp [c, character_norm]
  have hinter {g : PhaseCircle → ℝ} (hg : Continuous g) : Integrable g phaseMeasure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : PhaseCircle) : E x * D x ≤ (ε / 2) * E x + C := by
    have he : 0 ≤ E x := sq_nonneg _
    by_cases hx : ε / 2 ≤ D x
    · have hp := phasePolynomial_off_center N x y hd (haway x hx)
      have he' : E x ≤ (2 / d) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hp _
      have hb : E x * D x ≤ C :=
        mul_le_mul he' (hDom x) (hDnonneg _) (sq_nonneg _)
      exact hb.trans (le_add_of_nonneg_left (mul_nonneg hhalf.le he))
    · exact ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (le_of_not_ge hx) he)).trans
        (le_add_of_nonneg_right hC)
  have hbound : (∫ x, E x * D x ∂phaseMeasure) ≤ (ε / 2) * N + C := by
    refine (integral_mono (hinter (hE.mul hD))
      (hinter ((continuous_const.mul hE).add continuous_const)) hpoint).trans_eq ?_
    change (∫ x, (ε / 2) * E x + C ∂phaseMeasure) = _
    have heps : Integrable (fun x => (ε / 2) * E x) phaseMeasure :=
      hinter (continuous_const.mul hE)
    rw [integral_add heps (integrable_const C), integral_const_mul, hmass, integral_const]
    simp
  have henergy : (∫ x, E x * F x ∂phaseMeasure) = ‖normalizedSynthesis p hp N c‖ ^ 2 :=
    weightedCircleEnergy p hp N c
  have herr : ‖‖normalizedSynthesis p hp N c‖ ^ 2 - (N : ℝ) * F y‖ ≤ (ε / 2) * N + C := by
    have hshift : (∫ x, E x * F y ∂phaseMeasure) = (N : ℝ) * F y := by
      rw [integral_mul_const, hmass]
    have hEF : Integrable (fun x => E x * F x) phaseMeasure := hinter (hE.mul hF)
    have hEY : Integrable (fun x => E x * F y) phaseMeasure := hinter (hE.mul continuous_const)
    rw [← henergy, ← hshift, ← integral_sub hEF hEY]
    calc
      _ ≤ ∫ x, ‖E x * F x - E x * F y‖ ∂phaseMeasure := norm_integral_le_integral_norm _
      _ = ∫ x, E x * D x ∂phaseMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (show 0 ≤ E x from sq_nonneg _)]
        rfl
      _ ≤ _ := hbound
  change dist (‖normalizedSynthesis p hp N c‖ ^ 2 / N) (F y) < ε
  have hdiv : ‖normalizedSynthesis p hp N c‖ ^ 2 / N - F y =
      (‖normalizedSynthesis p hp N c‖ ^ 2 - (N : ℝ) * F y) / N := by
    field_simp [hN'.ne']
  rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hN']
  apply (div_lt_iff₀ hN').mpr
  have hlarge' := (div_lt_iff₀ hN').mp hlarge
  rw [Real.norm_eq_abs] at herr
  exact herr.trans_lt (by linarith)

private theorem sharpNormalized (p : ℕ) (hp : 2 ≤ p) :
    ∃ θ ∈ Icc 0 Period, IsMinOn (symbol p) (Icc 0 Period) θ ∧
      IsGreatest {m : ℝ | ∀ N (c : ℕ → ℂ),
        m * (∑ a ∈ Finset.range N, ‖c a‖ ^ 2) ≤ ‖normalizedSynthesis p hp N c‖ ^ 2}
        (symbol p θ) := by
  obtain ⟨θ, hθ, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (show (0 : ℝ) ≤ Period from by positivity))
    (symbol_continuous p hp).continuousOn
  refine ⟨θ, hθ, hmin, ?_, ?_⟩
  · exact lowerFromSymbol p hp _ (fun t ht => hmin ht)
  · intro m hm
    have hlim := phaseEnergy_tendsto p hp (θ : PhaseCircle)
    rw [circleSymbol_re p hp θ] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    apply (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr
    have h := hm N (fun a => character a (-(θ : PhaseCircle)))
    simpa [character_norm] using h

private def powerEmbedding (p M N : ℕ) (hp : 2 ≤ p) (h : ∀ a : Fin M, p ^ a.val ≤ N) :
    Fin M ↪ Fin N where
  toFun a := ⟨p ^ a.val - 1, by
    have hpos := pow_pos (show 0 < p by omega) a.val
    have hle := h a
    omega⟩
  inj' a b hab := by
    have hpos (k : ℕ) : 0 < p ^ k := pow_pos (show 0 < p by omega) _
    have he : p ^ a.val - 1 = p ^ b.val - 1 := congrArg Fin.val hab
    exact Fin.ext ((pow_right_strictMono₀ (show 1 < p by omega)).injective
      (by have := hpos a.val; have := hpos b.val; omega))

private theorem powerEmbedding_index (p M N : ℕ) (hp : 2 ≤ p)
    (h : ∀ a : Fin M, p ^ a.val ≤ N) (a : Fin M) :
    (powerEmbedding p M N hp h a).val + 1 = p ^ a.val := by
  change p ^ a.val - 1 + 1 = p ^ a.val
  have hpos := pow_pos (show 0 < p by omega) a.val
  omega

private def normalizedCoordinates {M N : ℕ} (p : ℕ) (f : Fin M ↪ Fin N)
    (c : EuclideanSpace ℂ (Fin N)) (a : ℕ) : ℂ :=
  if ha : a < M then c (f ⟨a, ha⟩) / (Real.sqrt ((p : ℝ) ^ a) : ℂ) else 0

private theorem coordinateCorrespondence {p M N : ℕ} (hp : 2 ≤ p)
    (h : ∀ a : Fin M, p ^ a.val ≤ N) (c : EuclideanSpace ℂ (Fin N))
    (hz : ∀ i ∉ Set.range (powerEmbedding p M N hp h), c i = 0) :
    let f := powerEmbedding p M N hp h
    let z := normalizedCoordinates p f c
    synthesis N c = normalizedSynthesis p hp M z ∧
      (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) =
        ∑ a ∈ Finset.range M, ‖z a‖ ^ 2 := by
  classical
  dsimp only
  let f := powerEmbedding p M N hp h
  let z := normalizedCoordinates p f c
  have hpow (a : ℕ) : (0 : ℝ) < (p : ℝ) ^ a := by
    have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    exact pow_pos hpos _
  have hsqrt (a : ℕ) : (0 : ℝ) < Real.sqrt ((p : ℝ) ^ a) :=
    Real.sqrt_pos.mpr (hpow a)
  have hidx (a : Fin M) : (f a).val + 1 = p ^ a.val :=
    powerEmbedding_index p M N hp h a
  have hzdef (a : Fin M) : z a.val = c (f a) / (Real.sqrt ((p : ℝ) ^ a.val) : ℂ) :=
    dite_eq_left a.isLt
  have hreindex {V : Type} [AddCommMonoid V] (g : Fin N → V)
      (hzero : ∀ i, c i = 0 → g i = 0) : (∑ i, g i) = ∑ a, g (f a) := by
    rw [← Finset.sum_map, Finset.map_eq_image, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    intro i _ hi
    refine hzero i (hz i ?_)
    simpa using hi
  constructor
  · change synthesis N c = normalizedSynthesis p hp M z
    rw [synthesis_apply, hreindex (fun i => c i • sourceVector (i.val + 1) (by omega))
      (fun i hi => by simp [hi])]
    unfold normalizedSynthesis
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro a _
    have hne : (Real.sqrt ((p : ℝ) ^ a.val) : ℂ) ≠ 0 := by
      exact_mod_cast (hsqrt a.val).ne'
    rw [hzdef, normalizedPower, smul_smul, div_mul_cancel₀ _ hne]
    congr 2
    exact hidx a
  · change _ = ∑ a ∈ Finset.range M, ‖z a‖ ^ 2
    rw [hreindex (fun i => ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ))
      (fun i hi => by simp [hi]), ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro a _
    rw [hzdef, hidx, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (hsqrt _).le,
      Real.sq_sqrt (hpow _).le, Nat.cast_pow]

/-- All nonzero coefficients have arithmetic indices that are powers of `p`. -/
def SupportsPower (p N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ i, c i ≠ 0 → ∃ a : ℕ, i.val + 1 = p ^ a

private def ActualLowerBound (p : ℕ) (m : ℝ) : Prop :=
  ∀ N (c : EuclideanSpace ℂ (Fin N)), SupportsPower p N c →
    m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ ‖synthesis N c‖ ^ 2

private theorem normBound_iff_actual (p : ℕ) (hp : 2 ≤ p) (m : ℝ) :
    (∀ N (c : ℕ → ℂ), m * (∑ a ∈ Finset.range N, ‖c a‖ ^ 2) ≤
      ‖normalizedSynthesis p hp N c‖ ^ 2) ↔ ActualLowerBound p m := by
  classical
  have hp1 : 1 < p := by omega
  have hmono := pow_right_strictMono₀ hp1
  constructor
  · intro hnorm N c hsup
    by_cases hN : N = 0
    · subst N
      simp
    let M := Nat.log p N + 1
    have hbound (a : Fin M) : p ^ a.val ≤ N :=
      (hmono.monotone (Nat.le_of_lt_succ a.isLt)).trans (Nat.pow_log_le_self p hN)
    let f := powerEmbedding p M N hp hbound
    have hf (a : Fin M) : (f a).val + 1 = p ^ a.val :=
      powerEmbedding_index p M N hp hbound a
    have hz (i : Fin N) (hi : i ∉ Set.range f) : c i = 0 := by
      by_contra hci
      obtain ⟨a, ha⟩ := hsup i hci
      have hia : p ^ a ≤ N := by have := i.isLt; omega
      have ham : a < M := Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp1 hia)
      have hh := hf ⟨a, ham⟩
      change (f ⟨a, ham⟩).val + 1 = p ^ a at hh
      exact hi ⟨⟨a, ham⟩, Fin.ext (by omega)⟩
    obtain ⟨hS, hC⟩ := coordinateCorrespondence hp hbound c hz
    rw [hS, hC]
    exact hnorm M _
  · intro hactual M z
    cases M with
    | zero => simp [normalizedSynthesis]
    | succ n =>
      let M := n + 1
      let N := p ^ M
      have hbound (a : Fin M) : p ^ a.val ≤ N := hmono.monotone a.isLt.le
      let f := powerEmbedding p M N hp hbound
      let z' (i : Fin N) : ℂ := if i ∈ Set.range f then
        z (Function.invFun f i).val * (Real.sqrt ((p : ℝ) ^ (Function.invFun f i).val) : ℂ)
        else 0
      let c : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 z'
      have hz (i : Fin N) (hi : i ∉ Set.range f) : c i = 0 := by
        change z' i = 0
        exact ite_eq_right hi
      have hc (a : Fin M) : c (f a) = z a.val * (Real.sqrt ((p : ℝ) ^ a.val) : ℂ) := by
        change z' (f a) = _
        dsimp only [z']
        rw [ite_eq_left (Set.mem_range_self a), Function.leftInverse_invFun f.injective a]
      have hsup : SupportsPower p N c := by
        intro i hi
        by_contra hn
        apply hi
        apply hz
        rintro ⟨a, rfl⟩
        exact hn ⟨a.val, powerEmbedding_index p M N hp hbound a⟩
      obtain ⟨hS, hC⟩ := coordinateCorrespondence hp hbound c hz
      have h := hactual N c hsup
      rw [hC, hS] at h
      have hzmem (a : ℕ) (ha : a ∈ Finset.range M) :
          normalizedCoordinates p f c a = z a := by
        have ham := Finset.mem_range.mp ha
        have hne : (Real.sqrt ((p : ℝ) ^ a) : ℂ) ≠ 0 := by
          have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
          exact_mod_cast (Real.sqrt_pos.mpr (pow_pos hp' a)).ne'
        unfold normalizedCoordinates
        rw [dite_eq_left ham, hc, mul_div_cancel_right₀ _ hne]
      have hnorm : normalizedSynthesis p hp M (normalizedCoordinates p f c) =
          normalizedSynthesis p hp M z := by
        unfold normalizedSynthesis
        apply Finset.sum_congr rfl
        intro a ha
        rw [hzmem a ha]
      have hweight : (∑ a ∈ Finset.range M, ‖normalizedCoordinates p f c a‖ ^ 2) =
          ∑ a ∈ Finset.range M, ‖z a‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hzmem a ha]
      change m * (∑ a ∈ Finset.range M, ‖normalizedCoordinates p f c a‖ ^ 2) ≤
        ‖normalizedSynthesis p hp M (normalizedCoordinates p f c)‖ ^ 2 at h
      rw [hweight, hnorm] at h
      exact h

/-- The symbol series converges absolutely and uniformly, and its minimum is
the greatest actual power-supported half-line synthesis bound. -/
theorem power_synthesis_sharp (p : ℕ) (hp : 2 ≤ p) :
    (∀ θ : ℝ, Summable (fun k : ℕ =>
      ‖powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ)‖)) ∧
    TendstoUniformly
      (fun N θ => ∑ k ∈ Finset.range N, powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ))
      (fun θ => ∑' k : ℕ, powerCoeff p (k + 1) * Real.cos ((k + 1 : ℕ) * θ)) atTop ∧
    ∃ θ ∈ Icc 0 (2 * Real.pi), IsMinOn (symbol p) (Icc 0 (2 * Real.pi)) θ ∧
      IsGreatest {m : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)), SupportsPower p N c →
        m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤ ‖synthesis N c‖ ^ 2}
        (symbol p θ) := by
  have hmajor : Summable (fun k : ℕ => powerCoeff p (k + 1)) :=
    (summable_nat_add_iff 1).mpr (powerCoeff_summable p hp)
  refine ⟨fun θ => hmajor.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => cosineTerm_bound p (k + 1) θ),
    tendstoUniformly_tsum_nat hmajor (fun k => cosineTerm_bound p (k + 1)), ?_⟩
  obtain ⟨θ, hθ, hmin, hgreat⟩ := sharpNormalized p hp
  refine ⟨θ, hθ, hmin, ?_⟩
  have hsets : {m : ℝ | ActualLowerBound p m} = {m : ℝ | ∀ N (c : ℕ → ℂ),
    m * (∑ a ∈ Finset.range N, ‖c a‖ ^ 2) ≤ ‖normalizedSynthesis p hp N c‖ ^ 2} := by
    ext m
    exact (normBound_iff_actual p hp m).symm
  change IsGreatest {m : ℝ | ActualLowerBound p m} (symbol p θ)
  rwa [hsets]

#print axioms power_synthesis_sharp

end


end D5.S3.Observer.Hilbert.NymanPowerSymbol
