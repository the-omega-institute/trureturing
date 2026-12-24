/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthMoment
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual held and shuffled angular clocks yield exact fourth moments and prime-power derivative jumps. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthTable
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.WidthOneCalibration
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

open Complex MeasureTheory Set
open scoped BigOperators ENNReal
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace
open ActualPoissonWidth WidthOneCalibration
open D5.S3.Zeros.CompletedZeta (xiReading)

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthMoment

open FiniteReader AngularFourthTable
open Observability (Row Column lookup)

private def ofPair (p : ℚ × ℚ) : ℂ :=
  ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * I

noncomputable def lookupPhase (g : Row) (h : Column) : ℂ :=
  ofPair (phaseCoordinates (lookup g h))

private theorem fourth_power (p : Phase) : ofPair (phaseCoordinates p)^4 = ofPair (fourth p) := by
  rcases hp : phaseCoordinates p with ⟨x,y⟩
  simp only [fourth, hp, ofPair, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_ofNat]
  calc
    _ = ((x : ℝ) : ℂ)^4 + 4 * ((x : ℝ) : ℂ)^3 * ((y : ℝ) : ℂ) * I +
        6 * ((x : ℝ) : ℂ)^2 * ((y : ℝ) : ℂ)^2 * I^2 +
        4 * ((x : ℝ) : ℂ) * ((y : ℝ) : ℂ)^3 * I^3 + ((y : ℝ) : ℂ)^4 * I^4 := by ring
    _ = _ := by
      rw [show I^3 = -I by rw [pow_succ, I_sq, neg_one_mul],
        show I^4 = 1 by rw [show (4:ℕ)=2*2 by decide, pow_mul, I_sq]; norm_num, I_sq]
      ring

noncomputable def lawFourth (law : Row → Column → ℚ) : ℂ :=
  ∑ g : Row, ∑ h : Column, ((law g h : ℝ) : ℂ) * lookupPhase g h^4

private theorem lawFourth_table (law : Row → Column → ℚ) : lawFourth law = ofPair (fourthReading law) := by
  simp only [lawFourth, lookupPhase, fourth_power]
  simp only [ofPair, fourthReading, Rat.cast_sum, Rat.cast_mul, ofReal_sum, ofReal_mul,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

noncomputable def contrast : ℂ := ofPair (-221140365143/6575631562500,-92140796161/17177160000000)

noncomputable def observedMoment (law : Row → Column → ℚ) (t : ℝ) : ℂ :=
  ∑ g : Row, ∑ h : Column, ((law g h : ℝ) : ℂ) *
    ∫ γ : ℝ, (lookupPhase g h * exp (((t * γ : ℝ) : ℂ)*I))^4 ∂actualSignedLaw

private theorem clock_factor (law : Row → Column → ℚ) (t : ℝ) :
    observedMoment law t = lawFourth law * charFun actualSignedLaw (4*t) := by
  unfold observedMoment lawFourth
  simp only [Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  rw [charFun_apply_real, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with γ
  rw [mul_pow, ← exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The exact fourth moments agree with the geometric held ray and the independently drawn marginals. -/
theorem actual_fourth_moments (t : ℝ) : observedMoment held t = 0 ∧
    observedMoment shuffled t = contrast * ↑(clockVisibility (4*t)) := by
  simp only [clock_factor, lawFourth_table, held_fourth, shuffled_fourth, contrast, actual_signed_char,
    clockVisibility, ofPair, Rat.cast_zero, ofReal_zero, zero_mul, add_zero, and_self]

/-- At a prime power, the two one-sided complex derivatives of the fourth moment have the exact jump. -/
theorem actual_prime_power_jump {n : ℕ} (hp : IsPrimePow n) :
    HasDerivAt (observedMoment held) 0 (Real.log n/4) ∧
    ∃ l r : ℂ,
      HasDerivWithinAt (observedMoment shuffled) l (Iic (Real.log n/4)) (Real.log n/4) ∧
      HasDerivWithinAt (observedMoment shuffled) r (Ici (Real.log n/4)) (Real.log n/4) ∧
      r - l = 4 * contrast * ↑(ArithmeticFunction.vonMangoldt n /
        ((logDeriv xiReading (3/2 : ℂ)).re * Real.sqrt n)) := by
  have held_equation : observedMoment held = fun _ : ℝ => (0 : ℂ) :=
    funext fun t => (actual_fourth_moments t).1
  refine ⟨?_, ?_⟩
  · rw [held_equation]
    exact hasDerivAt_const _ _
  rw [← actual_trace_mass_logDeriv]
  let t := Real.log n / 4
  have point : (4:ℝ)*t = Real.log n := by dsimp [t]; ring
  obtain ⟨hl,hr,hd⟩ := (ActualPoissonPrimePowers.classify (by norm_num : (0:ℝ)<1)).2.2 hp
  let l := derivWithin (actualTrace 1) (Iic (Real.log n)) (Real.log n)
  let r := derivWithin (actualTrace 1) (Ici (Real.log n)) (Real.log n)
  have scale := (hasDerivAt_id t).const_mul (4:ℝ)
  have src_l : HasDerivWithinAt (actualTrace 1) l (Iic (4*t)) (4*t) := by
    rw [point]
    exact hl.hasDerivWithinAt
  have src_r : HasDerivWithinAt (actualTrace 1) r (Ici (4*t)) (4*t) := by
    rw [point]
    exact hr.hasDerivWithinAt
  have ll := src_l.comp t scale.hasDerivWithinAt (show MapsTo (fun s : ℝ => 4*s) (Iic t) (Iic (4*t)) from
    fun _ hs => mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
  have rr := src_r.comp t scale.hasDerivWithinAt (show MapsTo (fun s : ℝ => 4*s) (Ici t) (Ici (4*t)) from
    fun _ hs => mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
  have ll' := ((ll.div_const (actualTrace 1 0)).ofReal_comp).const_mul contrast
  have rr' := ((rr.div_const (actualTrace 1 0)).ofReal_comp).const_mul contrast
  have fn : observedMoment shuffled = fun s : ℝ => contrast * ↑(clockVisibility (4*s)) := by
    funext s
    exact (actual_fourth_moments s).2
  rw [fn]
  refine ⟨contrast * ↑(l*4 / actualTrace 1 0), contrast * ↑(r*4 / actualTrace 1 0), ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, id_eq, mul_one, clockVisibility] using ll'
  · simpa only [Function.comp_apply, id_eq, mul_one, clockVisibility] using rr'
  · rw [← mul_sub, ← ofReal_sub, ← sub_div, ← sub_mul]
    change contrast * ↑((r-l)*4 / actualTrace 1 0) = _
    rw [show r-l = _ from hd]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private noncomputable def phase (t : ℝ) (p : Row × Column) (γ : ℝ) : ℂ :=
  lookupPhase p.1 p.2 * exp (((t * γ : ℝ) : ℂ) * I)

private theorem phase_measurable (t : ℝ) (p : Row × Column) : Measurable (phase t p) := by
  unfold phase
  fun_prop

private theorem lookup_unit (g : Row) (h : Column) : ‖lookupPhase g h‖=1 := by
  have unit := coordinates_on_unit_circle
    (D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability.lookup g h)
  have q : ((phaseCoordinates (D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability.lookup g h)).1)^2 +
      ((phaseCoordinates (D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability.lookup g h)).2)^2 = 1 := unit
  have mass : normSq (lookupPhase g h) = 1 := by
    let label := D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability.lookup g h
    let x := (phaseCoordinates label).1
    let y := (phaseCoordinates label).2
    change normSq (((x:ℝ):ℂ) + ((y:ℝ):ℂ)*I) = 1
    have h : (x:ℝ)^2 + (y:ℝ)^2 = 1 := by exact_mod_cast q
    simpa [normSq_apply, add_re, add_im, mul_re, mul_im, ← pow_two] using h
  rw [norm_def, mass, Real.sqrt_one]

private theorem phase_unit (t : ℝ) (p : Row × Column) (γ : ℝ) : ‖phase t p γ‖=1 := by
  rw [phase, norm_mul, lookup_unit, norm_exp_ofReal_mul_I, one_mul]

noncomputable def law (weights : Row → Column → ℚ) (t : ℝ) : Measure ℂ :=
  ∑ p : Row × Column,
    ENNReal.ofReal (weights p.1 p.2 : ℝ) • Measure.map (phase t p) actualSignedLaw

theorem probability_law (weights : Row → Column → ℚ) (t : ℝ)
    (nonnegative : ∀ g h, 0 ≤ weights g h) (sum : (∑ g : Row, ∑ h : Column, weights g h) = 1) :
    IsProbabilityMeasure (law weights t) := by
  constructor
  simp only [law, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.map_apply (phase_measurable _ _) MeasurableSet.univ, preimage_univ, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => by exact_mod_cast nonnegative p.1 p.2), Fintype.sum_prod_type]
  have h : (∑ g : Row, ∑ h : Column, (weights g h : ℝ)) = 1 := by exact_mod_cast sum
  rw [h, ENNReal.ofReal_one]

theorem unit_law (weights : Row → Column → ℚ) (t : ℝ) : ∀ᵐ z ∂law weights t, ‖z‖=1 := by
  unfold law
  apply ae_finsetSum_measure_iff.mpr
  intro p _
  apply Measure.ae_smul_measure
  apply (ae_map_iff (phase_measurable t p).aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr
  exact ae_of_all _ (phase_unit t p)

theorem fourth_moment_law (weights : Row → Column → ℚ) (t : ℝ)
    (nonnegative : ∀ g h, 0 ≤ weights g h) :
    QuarticPhaseMask.fourthMoment (law weights t) = observedMoment weights t := by
  unfold QuarticPhaseMask.fourthMoment law
  have integrable (p : Row × Column) : Integrable (fun z : ℂ => z^4)
      (Measure.map (phase t p) actualSignedLaw) := by
    let : IsProbabilityMeasure (Measure.map (phase t p) actualSignedLaw) :=
      (Measure.isProbabilityMeasure_map_iff (phase_measurable t p).aemeasurable).mpr inferInstance
    apply Integrable.of_bound (C := 1)
    · exact (continuous_id.pow 4).aestronglyMeasurable
    · apply (ae_map_iff (phase_measurable t p).aemeasurable
        (measurableSet_le (by fun_prop) measurable_const)).mpr
      exact ae_of_all _ (fun γ => by rw [norm_pow, phase_unit, one_pow])
  rw [integral_finsetSum_measure (fun p _ => (integrable p).smul_measure ENNReal.ofReal_ne_top),
    Fintype.sum_prod_type]
  unfold observedMoment
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  rw [integral_smul_measure, integral_map (phase_measurable t (g,h)).aemeasurable
    (f := fun z : ℂ => z^4) (continuous_id.pow 4).aestronglyMeasurable, ENNReal.toReal_ofReal (by exact_mod_cast nonnegative g h)]
  rfl

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.AngularFourthMoment
