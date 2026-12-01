/- GID: D5/S3/Weil/Analytic/NymanRieszHalflineRate
   generality: I
   mirror-B: D5/B/S3/Weil/Analytic/NymanRieszHalflineRate
   mirror-E: none(waiver:unbounded-analytic-estimate)
   anchors: []
   utility: none
   digest: Quantitative half-line convergence for damped Riesz dilations. -/

import D5.S3.Zeros.GRH
import D5.S3.Weil.ZetaPntBounds.NymanWeightedFractionalInjectivity
import D5.S3.Weil.Analytic.NymanRieszMellinError
import D5.S3.Weil.Analytic.NymanMellinL2
import D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Analytic.NymanRieszHalflineRate

open Set Filter MeasureTheory Complex
open scoped Topology ArithmeticFunction.Moebius ENNReal

open D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct

private theorem weightedMemLp (a e : ℝ) (ha : 1 ≤ a) (he : 0 ≤ e) (hequarter : e ≤ 1 / 4) :
    MemLp (fun x : ℝ => (x ^ (-e) * Int.fract (1 / (a * x)) : ℝ)) 2 positiveMeasure := by
  let f : ℝ → ℝ := fun x => x ^ (-e) * Int.fract (1 / (a * x))
  have hf : Measurable f :=
    (measurable_id.pow_const _).mul (measurable_const.div (measurable_const.mul measurable_id)).fract
  change MemLp f 2 positiveMeasure
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  change IntegrableOn (fun x : ℝ => (f x) ^ 2) (Ioi 0)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hnear : IntegrableOn (fun x : ℝ => x ^ (-e * 2)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    refine hnear.mono' ((hf.pow_const 2).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_mul hx.1.le, Real.rpow_two]
    change (x ^ (-e) * Int.fract (1 / (a * x))) ^ 2 ≤ (x ^ (-e)) ^ 2
    exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Int.fract_nonneg _))
      (mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (Int.fract_lt_one _).le) 2
  · have hfar : IntegrableOn (fun x : ℝ => x ^ ((-e - 1) * 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hfar.mono' ((hf.pow_const 2).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_mul hx0.le, Real.rpow_two,
      sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_neg_one]
    change (x ^ (-e) * Int.fract (1 / (a * x))) ^ 2 ≤ (x ^ (-e) * x⁻¹) ^ 2
    rw [realSourceVector_tail a ha hx]
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0.le _)
    simpa only [one_div] using (one_div_le_one_div_of_le hx0 (le_mul_of_one_le_left hx0.le ha))

private theorem series_summable (e x : ℝ) (he : 0 < e) (hx : 0 < x) :
    Summable (fun n : ℕ => ‖((μ n : ℤ) : ℂ) * ((n : ℝ) ^ (-2 * e) : ℝ) *
      (Int.fract (1 / ((n : ℝ) * x)) : ℝ)‖) := by
  have hs := (Real.summable_nat_rpow.mpr (show -2 * e - 1 < (-1 : ℝ) by linarith)).mul_right (x⁻¹)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ArithmeticFunction.map_zero]
    positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfract := Int.fract_nonneg (1 / ((n : ℝ) * x))
  have hfractUp : Int.fract (1 / ((n : ℝ) * x)) ≤ 1 / ((n : ℝ) * x) := by
    exact sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
  have hm : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg hnR.le _), abs_of_nonneg hfract]
  calc
    _ ≤ (n : ℝ) ^ (-2 * e) * (1 / ((n : ℝ) * x)) := by
      calc
        _ ≤ (n : ℝ) ^ (-2 * e) * Int.fract (1 / ((n : ℝ) * x)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (Real.rpow_nonneg hnR.le _) hm) hfract
        _ ≤ _ := mul_le_mul_of_nonneg_left hfractUp (Real.rpow_nonneg hnR.le _)
    _ = (n : ℝ) ^ (-2 * e - 1) * x⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hnR, Real.rpow_neg_one]
      simp [one_div, mul_inv_rev, mul_assoc, mul_comm]

private theorem sequence_limit (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
      (1 - (n : ℝ) / (N + 1 : ℕ)) • a n) atTop (𝓝 (∑' n, a n)) := by
  let f (N n : ℕ) : ℂ := if n ≤ N then (1 - (n : ℝ) / (N + 1 : ℕ)) • a n else 0
  have hl (n : ℕ) : Tendsto (fun N => f N n) atTop (𝓝 (a n)) := by
    have hdiv : Tendsto (fun N : ℕ => (n : ℝ) / (N + 1 : ℕ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hs : Tendsto (fun N : ℕ => (1 - (n : ℝ) / (N + 1 : ℕ)) • a n) atTop (𝓝 (a n)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).smul (tendsto_const_nhds (x := a n))
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    simp only [f, ite_eq_left hN]
  have hb : ∀ᶠ N in (atTop : Filter ℕ), ∀ n, ‖f N n‖ ≤ ‖a n‖ := by
    filter_upwards with N n
    by_cases hn : n ≤ N
    · have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      have hrange : 0 ≤ (n : ℝ) / (N + 1 : ℕ) := by positivity
      have hupper : (n : ℝ) / (N + 1 : ℕ) ≤ 1 := by
        exact (div_le_one hN).2 (by exact_mod_cast Nat.le_succ_of_le hn)
      simp only [f, ite_eq_left hn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hupper)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · simpa only [f, ite_eq_right hn, norm_zero] using norm_nonneg (a n)
  refine (tendsto_tsum_of_dominated_convergence ha hl hb).congr ?_
  intro N
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn => by
    have hnot : ¬ n ≤ N := fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    simp only [f, ite_eq_right hnot])]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [f, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]

open D5.S3.Weil.ZetaPntBounds.NymanWeightedFractionalInjectivity
  (fractionalBase fractional_integrable mellin_fractionalBase)

private theorem finiteMellin (s : ℂ) (S : Finset ℕ) (f : ℕ → ℝ → ℂ) (m : ℕ → ℂ)
    (h : ∀ n ∈ S, HasMellin (f n) s (m n)) :
    HasMellin (fun x => ∑ n ∈ S, f n x) s (∑ n ∈ S, m n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | @insert n S hn ih =>
      simp only [Finset.sum_insert hn]
      have hn' := h n (Finset.mem_insert_self _ _)
      have hS := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have hAdd := hasMellin_add hn'.1 hS.1
      exact ⟨hAdd.1, hAdd.2.trans (congrArg₂ (· + ·) hn'.2 hS.2)⟩

private theorem weighted_mellin (s : ℂ) (e X : ℝ) (h₀ : 0 < (s - (e : ℂ)).re) (h₁ : (s - (e : ℂ)).re < 1) :
    HasMellin
      (fun x : ℝ => (x : ℂ) ^ (-(e : ℂ)) *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((μ n : ℂ) / (n : ℂ) ^ (2 * (e : ℂ))) *
          (1 - (n : ℂ) / (X : ℂ)) * ((Int.fract (1 / ((n : ℝ) * x)) : ℝ) : ℂ))
      s
      ((-riemannZeta (s - (e : ℂ)) / (s - (e : ℂ))) *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((μ n : ℂ) / (n : ℂ) ^ (s + (e : ℂ))) *
          (1 - (n : ℂ) / (X : ℂ))) := by
  let z : ℂ := s - (e : ℂ)
  let coeff (n : ℕ) : ℂ := ((μ n : ℂ) / (n : ℂ) ^ (2 * (e : ℂ))) *
    (1 - (n : ℂ) / (X : ℂ))
  let F (n : ℕ) (x : ℝ) : ℂ := coeff n * fractionalBase ((n : ℝ) * x)
  let m (n : ℕ) : ℂ := (-riemannZeta z / z) *
    (((μ n : ℂ) / (n : ℂ) ^ (s + (e : ℂ))) * (1 - (n : ℂ) / (X : ℂ)))
  have hm : HasMellin (fun x => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F n x) z
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, m n) := by
    apply finiteMellin
    intro n hn
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
    have hBase : MellinConvergent fractionalBase z := by
      simpa only [MellinConvergent, smul_eq_mul, mul_comm] using fractional_integrable z h₀ h₁
    have hScale := (MellinConvergent.comp_mul_left hnR).mpr hBase
    change MellinConvergent (fun x => coeff n • fractionalBase ((n : ℝ) * x)) z ∧ _
    refine ⟨hScale.const_smul (coeff n), ?_⟩
    change mellin (fun x => coeff n • fractionalBase ((n : ℝ) * x)) z = _
    rw [mellin_const_smul, mellin_comp_mul_left fractionalBase z hnR, mellin_fractionalBase z h₀ h₁]
    simp only [m, coeff, smul_eq_mul, ofReal_natCast, cpow_neg, div_eq_mul_inv]
    have hpow : (n : ℂ) ^ (s + (e : ℂ)) =
        (n : ℂ) ^ (2 * (e : ℂ)) * (n : ℂ) ^ z := by
      rw [← cpow_add _ _ hnC]
      unfold z
      ring_nf
    rw [hpow, mul_inv_rev]
    ring
  have hh : HasMellin (fun x : ℝ => (x : ℂ) ^ (-(e : ℂ)) •
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, F n x) s
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, m n) :=
    ⟨MellinConvergent.cpow_smul.mpr hm.1, (mellin_cpow_smul _ _ _).trans hm.2⟩
  simpa only [m, F, fractionalBase, smul_eq_mul, Finset.mul_sum] using hh

open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open D5.S3.Observer.Hilbert.NymanTailCentering (squared_norm_integral)
open D5.S3.Weil.Analytic.NymanMellinL2 (mellin_critical_norm_sq)

private theorem angular_plancherel (f : ℝ → ℂ) (hf : MemLp f 2 positiveMeasure)
    (hM : MellinConvergent f (1 / 2 : ℂ)) :
    (∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖mellin f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  let g := hf.toLp f
  have hg : (g : ℝ → ℂ) =ᵐ[positiveMeasure] f := MemLp.coeFn_toLp _
  have hconv : MellinConvergent (g : ℝ → ℂ) (1 / 2 : ℂ) := by
    unfold MellinConvergent IntegrableOn at hM ⊢
    apply hM.congr
    filter_upwards [hg.symm] with x hx
    rw [hx]
  have hme (s : ℂ) : mellin (g : ℝ → ℂ) s = mellin f s := by
    unfold mellin
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  have hnorm : (∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2) = ‖g‖ ^ 2 := by
    rw [squared_norm_integral]
    apply integral_congr_ae
    filter_upwards [hg.symm] with x hx
    rw [hx]
  rw [hnorm, ← mellin_critical_norm_sq g hconv]
  simp_rw [hme]
  let energy : ℝ → ℝ := fun t => ‖mellin f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  have heq : (∫ ξ : ℝ, ‖mellin f ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      ∫ ξ : ℝ, energy (-(2 * Real.pi) * ξ) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      dsimp [energy]
      simp [neg_mul, sub_eq_add_neg]
  rw [heq, Measure.integral_comp_mul_left, inv_neg, abs_neg, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (by positivity))]

private noncomputable def line (e t : ℝ) : ℂ := ((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I

private noncomputable def cutoff (e X t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((μ n : ℂ) / (n : ℂ) ^ line e t) * (1 - (n : ℂ) / (X : ℂ))

private noncomputable def ratioError (e X t : ℝ) : ℂ :=
  (riemannZeta (line (-e) t) / line (-e) t) * (cutoff e X t - (riemannZeta (line e t))⁻¹)

private theorem bounded_frequency_diff
    (hzero : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    {e b : ℝ} (he : e ≤ 1 / 4) (hb : 0 < b) (hbe : b < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      (∫ t : ℝ, ‖(riemannZeta (line (-e) t) / line (-e) t) *
        (cutoff e X t - cutoff e Y t)‖ ^ 2) ≤ K * (X ^ (-2 * b) + Y ^ (-2 * b)) := by
  obtain ⟨C, hC, hbound⟩ :=
    D5.S3.Weil.Analytic.NymanRieszMellinError.riesz_mellin_error hzero he hb hbe
  have hbound' (X : ℝ) (hX : 1 ≤ X) :
      Integrable (fun t => ‖ratioError e X t‖ ^ 2) ∧
        (∫ t, ‖ratioError e X t‖ ^ 2) ≤ C * X ^ (-2 * b) := by
    simpa only [ratioError, cutoff, line, sub_eq_add_neg] using hbound X hX
  refine ⟨2 * C, by positivity, fun X Y hX hY => ?_⟩
  obtain ⟨hIX, hBX⟩ := hbound' X hX
  obtain ⟨hIY, hBY⟩ := hbound' Y hY
  have hle (t : ℝ) : ‖ratioError e X t - ratioError e Y t‖ ^ 2 ≤
      2 * (‖ratioError e X t‖ ^ 2 + ‖ratioError e Y t‖ ^ 2) := by
    calc
      _ ≤ (‖ratioError e X t‖ + ‖ratioError e Y t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖ratioError e X t‖ - ‖ratioError e Y t‖)]
  have heq (t : ℝ) :
      (riemannZeta (line (-e) t) / line (-e) t) * (cutoff e X t - cutoff e Y t) =
        ratioError e X t - ratioError e Y t := by
    unfold ratioError
    ring
  simp only [heq]
  calc
    _ ≤ ∫ t : ℝ, 2 * (‖ratioError e X t‖ ^ 2 + ‖ratioError e Y t‖ ^ 2) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((hIX.add hIY).const_mul 2) (Filter.Eventually.of_forall hle)
    _ = 2 * ((∫ t, ‖ratioError e X t‖ ^ 2) + ∫ t, ‖ratioError e Y t‖ ^ 2) := by
      rw [integral_const_mul, integral_add hIX hIY]
    _ ≤ (2 * C) * (X ^ (-2 * b) + Y ^ (-2 * b)) := by
      linarith

private theorem bounded_limit_integral {α : Type*} [MeasurableSpace α] {nu : Measure α}
    (F : ℕ → α → ℝ) (f : α → ℝ) (bound : ℕ → ℝ) (K : ℝ)
    (hF_nonneg : ∀ n x, 0 ≤ F n x) (hf_nonneg : ∀ x, 0 ≤ f x) (hK : 0 ≤ K)
    (hint : ∀ n, Integrable (F n) nu)
    (hlim : ∀ᵐ x ∂nu, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hle : ∀ n, (∫ x, F n x ∂nu) ≤ bound n)
    (hbound : Tendsto bound atTop (𝓝 K)) :
    Integrable f nu ∧ (∫ x, f x ∂nu) ≤ K := by
  have hm : AEStronglyMeasurable f nu :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hint n).aestronglyMeasurable) hlim
  have hlim' : ∀ᵐ x ∂nu, Tendsto (fun n => ENNReal.ofReal (F n x)) atTop (𝓝 (ENNReal.ofReal (f x))) :=
    hlim.mono fun x hx => (ENNReal.continuous_ofReal.tendsto (f x)).comp hx
  have hn (n : ℕ) : (∫⁻ x, ENNReal.ofReal (F n x) ∂nu) ≤ ENNReal.ofReal (bound n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall (hF_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hbound' : Tendsto (fun n => ENNReal.ofReal (bound n)) atTop (𝓝 (ENNReal.ofReal K)) :=
    (ENNReal.continuous_ofReal.tendsto K).comp hbound
  have hfinal : (∫⁻ x, ENNReal.ofReal (f x) ∂nu) ≤ ENNReal.ofReal K := calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂nu :=
      lintegral_congr_ae (hlim'.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂nu) atTop :=
      lintegral_liminf_le' fun n => (hint n).aemeasurable.ennreal_ofReal
    _ ≤ liminf (fun n => ENNReal.ofReal (bound n)) atTop := liminf_le_liminf (Eventually.of_forall hn)
    _ = ENNReal.ofReal K := hbound'.liminf_eq
  have hfin : HasFiniteIntegral f nu := by
    apply hasFiniteIntegral_iff_enorm.mpr
    simp_rw [Real.enorm_eq_ofReal (hf_nonneg _)]
    exact hfinal.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hm, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nonneg) hm]
  calc
    _ ≤ (ENNReal.ofReal K).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal
    _ = K := ENNReal.toReal_ofReal hK

/-- The damped finite fractional-part synthesis with first-order Riesz weights. -/
def weighted (e X : ℝ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (-(e : ℂ)) *
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((μ n : ℂ) / (n : ℂ) ^ (2 * (e : ℂ))) *
      (1 - (n : ℂ) / (X : ℂ)) * ((Int.fract (1 / ((n : ℝ) * x)) : ℝ) : ℂ)

private def term (e x : ℝ) (n : ℕ) : ℂ :=
  ((μ n : ℂ) / (n : ℂ) ^ (2 * (e : ℂ))) * ((Int.fract (1 / ((n : ℝ) * x)) : ℝ) : ℂ)

/-- The pointwise sum of the damped fractional-part series. -/
def infinite (e x : ℝ) : ℂ :=
  (x : ℂ) ^ (-(e : ℂ)) * ∑' n, term e x n

private theorem weighted_memLp {e : ℝ} (he : 0 ≤ e) (hequarter : e ≤ 1 / 4) (X : ℝ) :
    MemLp (weighted e X) 2 positiveMeasure := by
  unfold weighted
  simp only [Finset.mul_sum]
  apply memLp_finsetSum
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hterm := Complex.ofRealCLM.comp_memLp' (weightedMemLp (n : ℝ) e hnR he hequarter)
  let c := ((μ n : ℂ) / (n : ℂ) ^ (2 * (e : ℂ))) * (1 - (n : ℂ) / (X : ℂ))
  refine (memLp_congr_ae ?_).mp (hterm.const_smul c)
  filter_upwards [ae_restrict_mem («μ» := volume) measurableSet_Ioi] with x hx
  have hxle : 0 ≤ x := (mem_Ioi.mp hx).le
  have hp : ((x ^ (-e) : ℝ) : ℂ) = (x : ℂ) ^ (-(e : ℂ)) := by
    rw [ofReal_cpow hxle, ofReal_neg]
  change c * ((x ^ (-e) * Int.fract (1 / ((n : ℝ) * x)) : ℝ) : ℂ) = _
  rw [ofReal_mul, hp]
  exact (mul_left_comm c _ _)

private theorem term_eq_rpow (e x : ℝ) (n : ℕ) :
    term e x n = ((μ n : ℤ) : ℂ) * ((n : ℝ) ^ (-2 * e) : ℝ) *
      (Int.fract (1 / ((n : ℝ) * x)) : ℝ) := by
  unfold term
  rw [ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rw [show (-2 : ℂ) * ↑e = -(2 * ↑e) by ring, cpow_neg, div_eq_mul_inv]

private theorem weighted_tendsto {e x : ℝ} (he : 0 < e) (hx : 0 < x) :
    Tendsto (fun N : ℕ => weighted e (N + 1 : ℕ) x) atTop (𝓝 (infinite e x)) := by
  have hs : Summable (fun n => ‖term e x n‖) := by
    simpa only [term_eq_rpow] using series_summable e x he hx
  have h := (sequence_limit (term e x) hs).const_mul ((x : ℂ) ^ (-(e : ℂ)))
  refine h.congr ?_
  intro N
  unfold weighted
  rw [Nat.floor_natCast]
  congr 1
  have hset : Finset.range (N+1) ⊆ insert 0 (Finset.Icc 1 (N+1)) := by
    intro n hn
    rw [Finset.mem_insert]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_Icc.2 ⟨hn0, (Finset.mem_range.mp hn).le⟩)
  let g (n : ℕ) : ℂ := (1 - (n : ℝ) / (N + 1 : ℕ)) • term e x n
  have hsum := Finset.sum_subset hset (f := g) (fun n hn hnot => by
    have hn' : n = N + 1 := by
      have h0 : n ≠ 0 := by
        intro heq
        subst n
        exact hnot (Finset.mem_range.mpr (by omega))
      have hle := (Finset.mem_Icc.mp ((Finset.mem_insert.mp hn).resolve_left h0)).2
      have hnot' : ¬ n < N + 1 := fun hh => hnot (Finset.mem_range.mpr hh)
      omega
    subst n
    unfold g
    rw [div_self (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0), sub_self, zero_smul])
  change (∑ n ∈ Finset.range (N + 1), g n) = _
  rw [hsum, Finset.sum_insert (by simp)]
  have hg0 : g 0 = 0 := by simp [g, term]
  rw [hg0, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [g, term, Complex.real_smul, ofReal_sub, ofReal_one, ofReal_div, ofReal_natCast]
  ring

private theorem weighted_hasMellin {e : ℝ} (he : 0 < e) (hequarter : e ≤ 1 / 4)
    (X t : ℝ) :
    HasMellin (weighted e X) (line 0 t)
      ((-riemannZeta (line (-e) t) / line (-e) t) * cutoff e X t) := by
  have hm : line 0 t - (e : ℂ) = line (-e) t := by unfold line; push_cast; ring
  have hp : line 0 t + (e : ℂ) = line e t := by unfold line; push_cast; ring
  have hy : (line (-e) t).re = 1 / 2 - e := by simp [line]; ring
  have hh := weighted_mellin (line 0 t) e X (by rw [hm,hy]; linarith)
    (by rw [hm,hy]; linarith)
  change HasMellin (weighted e X) _ _ at hh
  rw [hm, hp] at hh
  exact hh

private theorem physical_diff
    (hzero : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0)
    {e b : ℝ} (he : e ≤ 1 / 4) (hb : 0 < b) (hbe : b < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      (∫ x in Ioi (0 : ℝ), ‖weighted e X x - weighted e Y x‖ ^ 2) ≤
        K * (X ^ (-2 * b) + Y ^ (-2 * b)) := by
  have he0 := hb.trans hbe
  obtain ⟨C, hC, hF⟩ := bounded_frequency_diff hzero he hb hbe
  refine ⟨(2 * Real.pi)⁻¹ * C, by positivity, fun X Y hX hY => ?_⟩
  have hmem : MemLp (fun x => weighted e X x - weighted e Y x) 2 positiveMeasure :=
    (weighted_memLp he0.le he X).sub (weighted_memLp he0.le he Y)
  have hline : line 0 0 = (1 / 2 : ℂ) := by norm_num [line]
  have hXM := (weighted_hasMellin he0 he X 0).1
  have hYM := (weighted_hasMellin he0 he Y 0).1
  rw [hline] at hXM hYM
  rw [angular_plancherel _ hmem (hasMellin_sub hXM hYM).1]
  have heq (t : ℝ) :
      ‖mellin (fun x => weighted e X x - weighted e Y x) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        ‖(riemannZeta (line (-e) t) / line (-e) t) * (cutoff e X t - cutoff e Y t)‖ ^ 2 := by
    have hline' : line 0 t = (1 / 2 : ℂ) + (t : ℂ) * I := by norm_num [line]
    rw [← hline']
    have hX' := weighted_hasMellin he0 he X t
    have hY' := weighted_hasMellin he0 he Y t
    rw [(hasMellin_sub hX'.1 hY'.1).2, hX'.2, hY'.2]
    rw [show -riemannZeta (line (-e) t) / line (-e) t * cutoff e X t -
      -riemannZeta (line (-e) t) / line (-e) t * cutoff e Y t =
        -((riemannZeta (line (-e) t) / line (-e) t) * (cutoff e X t - cutoff e Y t)) by
          rw [neg_div]; ring, norm_neg]
  simp_rw [heq]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF X Y hX hY) (by positivity)

set_option maxHeartbeats 1000000 in
/-- The damped pointwise series lies in the positive-half-line L² space.
For each fixed damping and shift, the integral of the squared Riesz truncation
error decays as the cutoff to the power minus twice the shift. -/
theorem halfline_rate_fixed_damping
    {e b : ℝ} (he : e ≤ 1 / 4) (hb : 0 < b) (hbe : b < e) :
    MemLp (infinite e) 2 positiveMeasure ∧ ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 < X →
      MemLp (weighted e X) 2 positiveMeasure ∧
      Integrable (fun x => ‖infinite e x - weighted e X x‖ ^ 2) positiveMeasure ∧
      (∫ x in Ioi (0 : ℝ), ‖infinite e x - weighted e X x‖ ^ 2) ≤ K * X ^ (-2 * b) := by
  have he0 := hb.trans hbe
  have hzero (z : ℂ) (hz : 1 / 2 < z.re) (hpole : z ≠ 1) : riemannZeta z ≠ 0 := by
    intro hzeta
    have htrivial : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp at hz
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (ne_of_gt hz) (riemannHypothesis z hzeta htrivial hpole)
  obtain ⟨K, hK, hKbound⟩ := physical_diff hzero he hb hbe
  have hRate (X : ℝ) (hX : 1 ≤ X) :
      Integrable (fun x => ‖infinite e x - weighted e X x‖ ^ 2) positiveMeasure ∧
        (∫ x in Ioi (0 : ℝ), ‖infinite e x - weighted e X x‖ ^ 2) ≤ K * X ^ (-2 * b) := by
    have hi (N : ℕ) :
        Integrable (fun x => ‖weighted e (N + 1 : ℕ) x - weighted e X x‖ ^ 2) positiveMeasure :=
      (memLp_two_iff_integrable_sq_norm
        ((weighted_memLp he0.le he (N + 1 : ℕ)).sub (weighted_memLp he0.le he X)).aestronglyMeasurable).1
          ((weighted_memLp he0.le he (N + 1 : ℕ)).sub (weighted_memLp he0.le he X))
    have hl : ∀ᵐ x ∂positiveMeasure, Tendsto
        (fun N : ℕ => ‖weighted e (N + 1 : ℕ) x - weighted e X x‖ ^ 2)
        atTop (𝓝 (‖infinite e x - weighted e X x‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem («μ» := volume) measurableSet_Ioi] with x hx
      exact (((weighted_tendsto he0 hx).sub tendsto_const_nhds).norm).pow 2
    have hpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-2 * b)) atTop (𝓝 0) :=
      by
        have hN : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa only [neg_mul, Function.comp_def] using
          (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * b)).comp hN
    apply bounded_limit_integral
      (fun N x => ‖weighted e (N + 1 : ℕ) x - weighted e X x‖ ^ 2) _
      (fun N : ℕ => K * (((N + 1 : ℕ) : ℝ) ^ (-2 * b) + X ^ (-2 * b))) _
      (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _) (by positivity) hi hl
    · intro N
      exact hKbound (N + 1 : ℕ) X (by exact_mod_cast Nat.succ_pos N) hX
    · simpa only [zero_add] using (hpow.add tendsto_const_nhds).const_mul K
  have hzeroF : weighted e 1 = 0 := by
    funext x
    unfold weighted
    norm_num [Finset.Icc_self]
  refine ⟨?_, K, hK, ?_⟩
  · have hQ := (hRate 1 le_rfl).1
    rw [hzeroF] at hQ
    simp only [Pi.zero_apply, sub_zero] at hQ
    have hinf : AEStronglyMeasurable (infinite e) positiveMeasure := by
      apply aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (weighted_memLp he0.le he (n + 1 : ℕ)).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem («μ» := volume) measurableSet_Ioi] with x hx
      exact weighted_tendsto he0 hx
    exact (memLp_two_iff_integrable_sq_norm hinf).2 hQ
  · intro X hX
    refine ⟨weighted_memLp he0.le he X, ?_⟩
    by_cases hLarge : 1 ≤ X
    · exact hRate X hLarge
    · have hSmall : X < 1 := lt_of_not_ge hLarge
      have hCutoff : weighted e X = weighted e 1 := by
        rw [hzeroF]
        funext x
        simp [weighted, Nat.floor_eq_zero.mpr hSmall,
          Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1)]
      rw [hCutoff]
      refine ⟨(hRate 1 le_rfl).1, (hRate 1 le_rfl).2.trans ?_⟩
      rw [Real.one_rpow]
      exact mul_le_mul_of_nonneg_left
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX hSmall.le (by linarith)) hK.le

end D5.S3.Weil.Analytic.NymanRieszHalflineRate
