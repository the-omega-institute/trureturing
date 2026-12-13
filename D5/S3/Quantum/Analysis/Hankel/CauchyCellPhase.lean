/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellPhase
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The trace-norm Cauchy phase mean and its zero-width limit. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
The trace-normalized signed Bloch field on the unit cell and its mean over
one phase period. The scalar trace imbalance controls the zero-width limit.
-/

open MeasureTheory Real Set Filter Function
open D5.S3.Quantum.Analysis.Hankel
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell
noncomputable section

abbrev phasePeriod : ℝ := 2 * π
abbrev PhaseCircle := AddCircle phasePeriod
instance positivePhasePeriod : Fact (0 < phasePeriod) := ⟨by unfold phasePeriod; positivity⟩

local notation "ν" => (@AddCircle.haarAddCircle phasePeriod positivePhasePeriod)

private abbrev CellTrace := TraceClass (Cell 1)

private theorem density_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ density b t := by
  unfold density
  split <;> positivity

private theorem density_measurable (b : ℝ) : Measurable (density b) := by
  unfold density
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

private def component (b t : ℝ) : CellTrace := density b t • unitCellProjection t

private theorem component_norm {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ‖component b t‖ = density b t := by
  rw [component, norm_smul, unitCellProjection_norm, Real.norm_eq_abs, abs_of_nonneg (density_nonneg hb t),
    mul_one]

private theorem aliasComponent_summable {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    Summable (fun j : ℤ => component b (θ + phasePeriod * j)) := by
  refine (aliasDensity_summable (Fact.out : 0 < phasePeriod) hb θ).of_norm_bounded ?_
  intro j
  rw [component_norm hb]

/-- Shifting the physical phase by one period only reindexes the aliases. -/
theorem equalCellOscillation_periodic (b : ℝ) : Periodic (equalCellOscillation b) phasePeriod := by
  intro θ
  let f (j : ℤ) := component b (θ + phasePeriod * j)
  have h : (∑' j : ℤ, component b (θ + phasePeriod + phasePeriod * j)) = ∑' j : ℤ, f j := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq f]
    apply tsum_congr
    intro j
    apply congrArg (component b)
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    ring
  change phasePeriod • (∑' j : ℤ, component b (θ + phasePeriod + phasePeriod * j)) - (∫ t, component b t) =
    phasePeriod • (∑' j : ℤ, f j) - ∫ t, component b t
  rw [h]

def equalCellCircleField (b : ℝ) : PhaseCircle → CellTrace :=
  (equalCellOscillation_periodic b).lift

@[simp] theorem equalCellCircleField_coe (b θ : ℝ) :
    equalCellCircleField b (θ : PhaseCircle) = equalCellOscillation b θ :=
  (equalCellOscillation_periodic b).lift_coe θ

private theorem equalCellOscillation_stronglyMeasurable {b : ℝ} (hb : 0 < b) :
    StronglyMeasurable (equalCellOscillation b) := by
  let F (j : ℤ) (θ : ℝ) := component b (θ + phasePeriod * j)
  have hF (j : ℤ) : StronglyMeasurable (F j) := by
    have hθ : Continuous (fun θ : ℝ => θ + phasePeriod * (j : ℝ)) := by fun_prop
    exact (((density_measurable b).comp hθ.measurable).stronglyMeasurable).smul
      ((unitCellProjection_lipschitz.continuous.comp hθ).stronglyMeasurable)
  have hsum : StronglyMeasurable (fun θ => ∑' j, F j θ) := by
    apply stronglyMeasurable_of_tendsto (u := atTop) (f := fun q : Finset ℤ => fun θ => ∑ j ∈ q, F j θ)
    · intro q
      exact Finset.stronglyMeasurable_fun_sum q fun j _ => hF j
    · exact tendsto_pi_nhds.mpr fun θ => (aliasComponent_summable hb θ).hasSum
  exact (hsum.const_smul phasePeriod).sub stronglyMeasurable_const

private def phaseRepresentative (θ : PhaseCircle) : ℝ :=
  (AddCircle.measurableEquivIoc phasePeriod 0 θ).val

private theorem phaseRepresentative_coe (θ : PhaseCircle) :
    (phaseRepresentative θ : PhaseCircle) = θ := AddCircle.coe_equivIoc

private theorem equalCellCircleField_stronglyMeasurable {b : ℝ} (hb : 0 < b) :
    StronglyMeasurable (equalCellCircleField b) := by
  have hm : Measurable phaseRepresentative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc phasePeriod 0).measurable
  have hf : equalCellOscillation b ∘ phaseRepresentative = equalCellCircleField b := by
    funext θ
    change equalCellOscillation b (phaseRepresentative θ) = equalCellCircleField b θ
    calc
      _ = equalCellCircleField b (phaseRepresentative θ : PhaseCircle) :=
        (equalCellCircleField_coe b (phaseRepresentative θ)).symm
      _ = _ := congrArg (equalCellCircleField b) (phaseRepresentative_coe θ)
  rw [← hf]
  exact (equalCellOscillation_stronglyMeasurable hb).comp_measurable hm

private theorem oscillation_norm_le {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    ‖equalCellOscillation b θ‖ ≤ aliasMass phasePeriod b θ + ‖∫ t, component b t‖ := by
  let g (j : ℤ) := component b (θ + phasePeriod * j)
  let P := phasePeriod
  have hP : 0 < P := Fact.out
  have hs : Summable (fun j => ‖g j‖) := by
    simp only [g, component_norm hb]
    exact aliasDensity_summable hP hb θ
  have h := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hP.le
  change ‖P • (∑' j : ℤ, g j) - (∫ t, component b t)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hP.le]
  simp only [g, component_norm hb, aliasMass] at h ⊢
  exact add_le_add h le_rfl

private theorem oscillation_norm_uniform {b : ℝ} (hb : 0 < b) {t : ℝ}
    (ht : t ∈ Ioc 0 phasePeriod) :
    ‖equalCellOscillation b t‖ ≤
      (phasePeriod / b) / (1 - exp (-phasePeriod / b)) + ‖∫ t, component b t‖ := by
  refine (oscillation_norm_le hb t).trans (add_le_add ?_ le_rfl)
  rw [aliasMass_eq_geometric hb ht]
  have hp : 0 < phasePeriod := Fact.out
  have hden : 0 < 1 - exp (-phasePeriod / b) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hb))
  apply div_le_div_of_nonneg_right _ hden.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) hb.le))
    (div_nonneg hp.le hb.le)

/-- The signed physical oscillation is Bochner integrable on the phase circle. -/
theorem equalCellCircleField_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (equalCellCircleField b) ν := by
  let C := (phasePeriod / b) / (1 - exp (-phasePeriod / b)) + ‖∫ t, component b t‖
  apply (integrable_const C).mono' (equalCellCircleField_stronglyMeasurable hb).aestronglyMeasurable
  refine Eventually.of_forall fun θ => ?_
  let t := phaseRepresentative θ
  have ht : t ∈ Ioc 0 phasePeriod := by
    simpa only [t, phaseRepresentative, zero_add] using
      (AddCircle.measurableEquivIoc phasePeriod 0 θ).property
  have hfield : equalCellCircleField b θ = equalCellOscillation b t :=
    (congrArg (equalCellCircleField b) (phaseRepresentative_coe θ)).symm.trans
      (equalCellCircleField_coe b t)
  rw [hfield]
  exact oscillation_norm_uniform hb ht

/-- The phase-probability mean trace-norm disturbance of the unit-cell compression. -/
def profile (b : ℝ) : ℝ := ∫ θ, ‖equalCellCircleField b θ‖ ∂ν

/-- Averaging the trace-norm disturbance over phase gives a strictly
positive value at each positive cell width. -/
theorem profile_pos {b : ℝ} (hb : 0 < b) : 0 < profile b := by
  unfold profile
  apply (integral_pos_iff_support_of_nonneg (fun θ => norm_nonneg (equalCellCircleField b θ))
    (equalCellCircleField_integrable hb).norm).mpr
  have h (θ : PhaseCircle) : equalCellCircleField b θ ≠ 0 := by
    rw [← phaseRepresentative_coe θ, equalCellCircleField_coe]
    exact equalCellOscillation_ne_zero hb
  have hs : Function.support (fun θ => ‖equalCellCircleField b θ‖) = univ := by
    ext θ
    simp [Function.mem_support, h θ]
  rw [hs, measure_univ]
  exact zero_lt_one

private def geometricAlias (b t : ℝ) : ℝ :=
  (phasePeriod / b) * exp (-t / b) / (1 - exp (-phasePeriod / b))

private theorem geometricAlias_continuous (b : ℝ) : Continuous (geometricAlias b) := by
  unfold geometricAlias
  fun_prop

private theorem geometricAlias_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) :
    0 ≤ geometricAlias b t := by
  unfold geometricAlias
  have hp : 0 < phasePeriod := Fact.out
  have hd : 0 < 1 - exp (-phasePeriod / b) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hb))
  positivity

private theorem geometricAlias_integral {b : ℝ} (hb : 0 < b) :
    (∫ t in 0..phasePeriod, geometricAlias b t) = phasePeriod := by
  let p := phasePeriod
  have hp : 0 < p := Fact.out
  let d := 1 - exp (-p / b)
  have hd : 0 < d := sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hb))
  let F (t : ℝ) := (-p / d) * exp (-t / b)
  let G (t : ℝ) := (p / b) * exp (-t / b) / d
  have hG : Continuous G := by fun_prop
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    have h : HasDerivAt F ((-p / d) * (exp (-t / b) * (-1 / b))) t :=
      ((hasDerivAt_id t).neg.div_const b).exp.const_mul (-p / d)
    convert h using 1
    dsimp only [G]
    ring
  change (∫ t in (0 : ℝ)..p, G t) = p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hG.intervalIntegrable _ _)]
  dsimp [F]
  rw [neg_zero, zero_div, exp_zero, mul_one]
  have hcancel : d = 1 - exp (-p/b) := rfl
  calc
    _ = p*(1 - exp (-p / b))/d := by ring
    _ = p := by rw [← hcancel, mul_div_cancel_right₀ _ hd.ne']

private theorem profile_eq_intervalIntegral (b : ℝ) :
    profile b = phasePeriod⁻¹ * ∫ t in 0..phasePeriod, ‖equalCellOscillation b t‖ := by
  unfold profile
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage phasePeriod 0]
  simp only [zero_add, smul_eq_mul, equalCellCircleField_coe]

private theorem oscillation_norm_intervalIntegrable {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (fun t => ‖equalCellOscillation b t‖) volume 0 phasePeriod := by
  let p := phasePeriod
  have hp : 0 < p := Fact.out
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le]
  apply Integrable.of_bound ((equalCellOscillation_stronglyMeasurable hb).norm.aestronglyMeasurable)
    ((p / b) / (1 - exp (-p / b)) + ‖∫ t, component b t‖)
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun t ht => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact oscillation_norm_uniform hb ht

private theorem component_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (component b) :=
  (canonicalDensity_integrable hb).smul_bdd 1
    unitCellProjection_lipschitz.continuous.aestronglyMeasurable
    (ae_of_all _ fun t => (unitCellProjection_norm t).le)

private theorem scaled_projection_sub_reference_lt {b θ a : ℝ}
    (hb : 0 < b) (hθ : 0 < θ) (ha : 0 < a) :
    ‖a • unitCellProjection θ - ∫ t, component b t‖ < a + 1 := by
  let f (t : ℝ) := ‖a • unitCellProjection θ - unitCellProjection t‖
  let gap (t : ℝ) := density b t * (a + 1) - density b t * f t
  have hf : Continuous f :=
    (continuous_const.sub unitCellProjection_lipschitz.continuous).norm
  have hle (t : ℝ) : f t ≤ a + 1 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, unitCellProjection_norm, unitCellProjection_norm,
      Real.norm_of_nonneg ha.le, mul_one]
  have hless : f θ < a + 1 := by
    change ‖a • unitCellProjection θ - unitCellProjection θ‖ < a + 1
    nth_rw 2 [← one_smul ℝ (unitCellProjection θ)]
    rw [← sub_smul]
    rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsign (t : ℝ) : 0 ≤ gap t :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hle t) (density_nonneg hb t))
  have hconst : Integrable (fun t => density b t * (a + 1)) :=
    (canonicalDensity_integrable hb).mul_const _
  have hnorm : Integrable (fun t => density b t * f t) := by
    apply hconst.mono' ((density_measurable b).mul hf.measurable).aestronglyMeasurable
    apply ae_of_all
    intro t
    change ‖density b t * f t‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg hb t) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hle t) (density_nonneg hb t)
  have hgap : 0 < ∫ t, gap t := by
    apply (integral_pos_iff_support_of_nonneg hsign (hconst.sub hnorm)).mpr
    let s := Ioi (0 : ℝ) ∩ {t | f t < a + 1}
    have hopen : IsOpen s := isOpen_Ioi.inter (isOpen_lt hf continuous_const)
    have hmem : θ ∈ s := ⟨hθ, hless⟩
    have hsubset : s ⊆ Function.support gap := by
      intro t ht
      have hd : 0 < density b t := by
        rw [density, ite_eq_left (show 0 < t from ht.1)]
        positivity
      exact (sub_pos.mpr (mul_lt_mul_of_pos_left ht.2 hd)).ne'
    exact (hopen.measure_pos volume ⟨θ, hmem⟩).trans_le (measure_mono hsubset)
  change 0 < ∫ t, density b t * (a + 1) - density b t * f t at hgap
  rw [integral_sub hconst hnorm, integral_mul_const, integral_canonicalDensity_eq_one hb,
    one_mul, sub_pos] at hgap
  let difference (t : ℝ) := density b t • (a • unitCellProjection θ - unitCellProjection t)
  have hnorm_eq (t : ℝ) : ‖difference t‖ = density b t * f t := by
    dsimp only [difference]
    rw [norm_smul, Real.norm_of_nonneg (density_nonneg hb t)]
  have hscaled : Integrable (fun t => density b t • (a • unitCellProjection θ)) :=
    (canonicalDensity_integrable hb).smul_const _
  have hint : (∫ t, difference t) = a • unitCellProjection θ - ∫ t, component b t := by
    have hdiff (t : ℝ) : difference t =
        density b t • (a • unitCellProjection θ) - component b t := smul_sub _ _ _
    simp_rw [hdiff]
    rw [integral_sub hscaled (component_integrable hb), integral_smul_const,
      integral_canonicalDensity_eq_one hb, one_smul]
  rw [← hint]
  exact (norm_integral_le_of_norm_le hnorm (ae_of_all _ fun t => (hnorm_eq t).le)).trans_lt hgap

private theorem oscillation_norm_lt_alias_add_one {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) :
    ‖equalCellOscillation b θ‖ < aliasMass phasePeriod b θ + 1 := by
  let p := phasePeriod
  have hp : 0 < p := Fact.out
  let weight (j : ℤ) := p * density b (θ + p * j)
  let term (j : ℤ) := weight j • unitCellProjection (θ + p * j)
  have hweight : Summable weight := (aliasDensity_summable hp hb θ).mul_left p
  have hnorm (j : ℤ) : ‖term j‖ = weight j := by
    dsimp only [term]
    rw [norm_smul, unitCellProjection_norm, mul_one]
    exact Real.norm_of_nonneg (mul_nonneg hp.le (density_nonneg hb _))
  have hterm : Summable term := hweight.of_norm_bounded fun j => (hnorm j).le
  let rest := ∑' j : ℤ, if j = 0 then 0 else term j
  let restMass := ∑' j : ℤ, if j = 0 then 0 else weight j
  have hrest : ‖rest‖ ≤ restMass := by
    have hEq (j : ℤ) : ‖if j = 0 then (0 : CellTrace) else term j‖ =
        if j = 0 then 0 else weight j := by
      split <;> simp_all only [norm_zero]
    have hs : Summable (fun j : ℤ => if j = 0 then 0 else weight j) := by
      apply Summable.of_nonneg_of_le (f := weight)
      · intro j
        split
        · exact le_rfl
        · exact mul_nonneg hp.le (density_nonneg hb _)
      · intro j
        split
        · exact mul_nonneg hp.le (density_nonneg hb _)
        · exact le_rfl
      · exact hweight
    simp_rw [← hEq] at hs
    simpa only [rest, restMass, hEq] using norm_tsum_le_tsum_norm hs
  have hmass : aliasMass p b θ = weight 0 + restMass := by
    unfold aliasMass
    rw [← tsum_mul_left]
    exact hweight.tsum_eq_add_tsum_ite 0
  have hzero : term 0 = weight 0 • unitCellProjection θ := by simp [term]
  have ha : 0 < weight 0 := by
    simp only [weight, Int.cast_zero, mul_zero, add_zero]
    rw [density, ite_eq_left hθ]
    positivity
  have hosc : equalCellOscillation b θ =
      (weight 0 • unitCellProjection θ - ∫ t, component b t) + rest := by
    change p • (∑' j : ℤ, component b (θ + p * j)) - (∫ t, component b t) = _
    rw [← (aliasComponent_summable hb θ).tsum_const_smul p]
    change (∑' j : ℤ, p • component b (θ + p * j)) - (∫ t, component b t) = _
    simp_rw [component, smul_smul]
    change (∑' j, term j) - (∫ t, component b t) = _
    rw [hterm.tsum_eq_add_tsum_ite 0, hzero]
    abel
  rw [hosc, hmass]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add_of_lt_of_le (scaled_projection_sub_reference_lt hb hθ ha) hrest).trans_eq (by ring))

/-- The phase mean is strictly smaller than twice the reference trace.
A positive alias overlaps the reference mixture at nearby frequencies. -/
theorem profile_lt_two {b : ℝ} (hb : 0 < b) : profile b < 2 := by
  let p := phasePeriod
  have hp : 0 < p := Fact.out
  let f (t : ℝ) := ‖equalCellOscillation b t‖
  let g (t : ℝ) := geometricAlias b t + 1
  have hg : Continuous g := (geometricAlias_continuous b).add continuous_const
  have hlt (t : ℝ) (ht : t ∈ Ioc 0 p) : f t < g t := by
    change ‖equalCellOscillation b t‖ < geometricAlias b t + 1
    rw [geometricAlias, ← aliasMass_eq_geometric hb (show t ∈ Ioc 0 phasePeriod from ht)]
    exact oscillation_norm_lt_alias_add_one hb ht.1
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc 0 p)), f t < g t :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hlt)
  have hpos : volume.restrict (Ioc 0 p) {t | f t < g t} ≠ 0 := by
    have hs : {t | f t < g t} =ᵐ[volume.restrict (Ioc 0 p)] univ :=
      hae.mono fun _ ht => propext (iff_of_true ht trivial)
    rw [measure_congr hs]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  have h := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    hp.le (oscillation_norm_intervalIntegrable hb) (hg.intervalIntegrable 0 p)
    (hae.mono fun _ ht => ht.le) hpos
  have hg_int : (∫ t in (0 : ℝ)..p, g t) = 2 * p := by
    change (∫ t in (0 : ℝ)..p, geometricAlias b t + 1) = _
    rw [intervalIntegral.integral_add ((geometricAlias_continuous b).intervalIntegrable 0 p)
      (continuous_const.intervalIntegrable 0 p), intervalIntegral.integral_const,
      show (∫ t in (0 : ℝ)..p, geometricAlias b t) = p from geometricAlias_integral hb]
    simp [two_mul]
  change (∫ t in (0 : ℝ)..p, f t) < (∫ t in (0 : ℝ)..p, g t) at h
  rw [hg_int] at h
  rw [profile_eq_intervalIntegral]
  exact (mul_lt_mul_of_pos_left h (inv_pos.mpr hp)).trans_eq (by field_simp [hp.ne'])

private theorem integral_min_alias_lower {b : ℝ} (hb : 0 < b) :
    2 - 2 * phasePeriod⁻¹ * (∫ t in 0..phasePeriod, min (geometricAlias b t) 1) ≤ profile b := by
  let p := phasePeriod
  have hp : 0 < p := Fact.out
  let g := geometricAlias b
  have hg := geometricAlias_continuous b
  have hmin := hg.min (continuous_const (y := (1 : ℝ)))
  have htrace (t : ℝ) (ht : t ∈ Ioo 0 p) :
      g t + 1 - 2 * min (g t) 1 ≤ ‖equalCellOscillation b t‖ := by
    have h := (TraceClass.tracePairing (1 : Cell 1 →L[ℂ] Cell 1)).le_opNorm
      (equalCellOscillation b t)
    refine le_trans ?_ (h.trans ?_)
    · rw [trace_equalCellOscillation_eq hb, aliasMass_eq_geometric hb ⟨ht.1, ht.2.le⟩]
      change g t + 1 - 2 * min (g t) 1 ≤ ‖(g t : ℂ) - 1‖
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rcases le_total (g t) 1 with ht | ht
      · rw [min_eq_left ht, abs_of_nonpos (sub_nonpos.mpr ht)]
        linarith
      · rw [min_eq_right ht, abs_of_nonneg (sub_nonneg.mpr ht)]
        linarith
    · have hc : ‖TraceClass.tracePairing (1 : Cell 1 →L[ℂ] Cell 1)‖ ≤ 1 :=
        (TraceClass.norm_tracePairing_le _).trans ContinuousLinearMap.norm_id_le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hupper : IntervalIntegrable (fun t => g t + 1) volume 0 p :=
    (hg.add continuous_const).intervalIntegrable 0 p
  have hloss : IntervalIntegrable (fun t => 2 * min (g t) 1) volume 0 p :=
    (continuous_const.mul hmin).intervalIntegrable 0 p
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hp.le
    (hupper.sub hloss) (oscillation_norm_intervalIntegrable hb) htrace
  change (∫ t in (0 : ℝ)..p, g t + 1 - 2 * min (g t) 1) ≤ _ at h
  rw [intervalIntegral.integral_sub hupper hloss,
    intervalIntegral.integral_add (hg.intervalIntegrable 0 p) (continuous_const.intervalIntegrable 0 p),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    show (∫ t in (0 : ℝ)..p, g t) = p from geometricAlias_integral hb] at h
  rw [profile_eq_intervalIntegral]
  have hscale := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
  simp only [sub_zero, smul_eq_mul, mul_one] at hscale
  change 2 - 2 * p⁻¹ * _ ≤ p⁻¹ * _
  have hcancel : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
  nlinarith only [hscale, hcancel]

private theorem geometricAlias_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun b => geometricAlias b t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : 0 < phasePeriod := Fact.out
  have hpow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 t ht).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hnum : Tendsto (fun b : ℝ => (phasePeriod / b) * exp (-t / b))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hpow.const_mul phasePeriod
    rw [mul_zero] at h
    refine h.congr fun b => ?_
    simp only [Function.comp_apply, rpow_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hscaled : Tendsto (fun b : ℝ => phasePeriod / b) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using (tendsto_const_mul_atTop_of_pos hp).mpr
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hexp : Tendsto (fun b : ℝ => exp (-phasePeriod / b)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp hscaled).congr fun b => ?_
    simp [neg_div]
  have hden := hexp.const_sub (1 : ℝ)
  rw [sub_zero] at hden
  unfold geometricAlias
  convert hnum.div hden one_ne_zero using 1
  simp

/-- The phase mean tends to twice the reference trace as the cell width tends
to zero through positive values. -/
theorem profile_tendsto_two : Tendsto profile (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have hp : 0 < phasePeriod := Fact.out
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] (0 : ℝ), 0 < b := eventually_mem_nhdsWithin
  have hmin : Tendsto (fun b => ∫ t in 0..phasePeriod, min (geometricAlias b t) 1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _t : ℝ in 0..phasePeriod, (0 : ℝ) by simp]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun b =>
        ((geometricAlias_continuous b).min continuous_const).aestronglyMeasurable
    · filter_upwards [hpos] with b hb
      exact ae_of_all _ fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (geometricAlias_nonneg hb t) zero_le_one)]
        exact min_le_right _ _
    · exact continuous_const.intervalIntegrable _ _
    · exact ae_of_all _ fun t ht => by
        rw [uIoc_of_le hp.le] at ht
        simpa only [min_eq_left zero_le_one] using
          (geometricAlias_tendsto_zero ht.1).min (tendsto_const_nhds (x := (1 : ℝ)))
  have hlow := (hmin.const_mul (2 * phasePeriod⁻¹)).const_sub (2 : ℝ)
  simp only [mul_zero, sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hpos.mono fun _ hb => integral_min_alias_lower hb)
    (hpos.mono fun _ hb => (profile_lt_two hb).le)

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
