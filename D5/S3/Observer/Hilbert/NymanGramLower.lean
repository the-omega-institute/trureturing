/- GID: D5/S3/Observer/Hilbert/NymanGramLower
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanGramLower
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Adjacent reciprocal-cell means control the weighted Gram lower bound. -/

import D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
import D5.S3.Observer.Hilbert.NymanTailCentering
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! A quantitative lower bound for finite arithmetic Nyman synthesis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanGramLower

open Set MeasureTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective (slope floorMoment cell_identity)
open D5.S3.Observer.Hilbert.NymanTailCentering (squared_norm_integral synthesis_representative)
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)

private def reciprocalSynthesis (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (u : ℝ) : ℂ :=
  ∑ i : Fin N, c i *
    ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * u⁻¹)) : ℝ) : ℂ)

private def energy (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (u : ℝ) : ℝ :=
  ‖reciprocalSynthesis N c u / (u : ℂ)‖ ^ 2

private def cell (m : ℕ) : Set ℝ := Ioo (m : ℝ) ((m : ℝ) + 1)

private def cellMean (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (m : ℕ) : ℂ :=
  ∫ u in cell m, reciprocalSynthesis N c u

private theorem cell_affine (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (m : ℕ) {u : ℝ} (hu : u ∈ cell m) :
    reciprocalSynthesis N c u = slope N c * (u : ℂ) - floorMoment N c m := by
  have hm : (m : ℝ) ≤ 1 / u⁻¹ := by simpa [one_div] using hu.1.le
  have hm' : 1 / u⁻¹ < (m : ℝ) + 1 := by simpa [one_div] using hu.2
  simpa [reciprocalSynthesis, div_eq_mul_inv] using cell_identity N c m hm hm'

private theorem cell_subset_pos (m : ℕ) : cell m ⊆ Ioi (0 : ℝ) :=
  fun _ hu => lt_of_le_of_lt (Nat.cast_nonneg m) hu.1

private theorem reciprocal_energy (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    IntegrableOn (energy N c) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), energy N c u) = ‖synthesis N c‖ ^ 2 := by
  let r : ℝ → ℂ := fun x =>
    ∑ i : Fin N, c i * ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)
  let f : ℝ → ℝ := fun x => ‖r x‖ ^ 2
  have ha : (fun x => ‖synthesis N c x‖ ^ 2) =ᵐ[positiveMeasure] f := by
    filter_upwards [synthesis_representative N c] with x hx
    simpa [f, r] using congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := by
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (synthesis N c))).mp
      (Lp.memLp (synthesis N c))).congr ha
  have himage : (fun u : ℝ => u⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact inv_pos.mpr hu
    · intro hx
      exact ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩
  have hder (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun v : ℝ => v⁻¹) (-(u ^ 2)⁻¹) (Ioi 0) u :=
    (hasDerivAt_inv (ne_of_gt hu)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => u⁻¹) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  have heq : EqOn (fun u : ℝ => |-(u ^ 2)⁻¹| • f u⁻¹) (energy N c) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    simp [f, r, energy, reciprocalSynthesis, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu', abs_of_nonneg (show 0 ≤ (u ^ 2)⁻¹ by positivity),
      smul_eq_mul, div_pow, div_eq_mul_inv, mul_comm]
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hder hinj f).mp (himage.symm ▸ hf)
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj f
  rw [himage] at hchange
  refine ⟨hint.congr (heq.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioi)), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← hchange, squared_norm_integral]
  exact integral_congr_ae ha.symm

private theorem cellMean_eq (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    cellMean N c m = slope N c * ((m : ℂ) + 1 / 2) - floorMoment N c m := by
  let affine : ℝ → ℂ := fun u => slope N c * (u : ℂ) - floorMoment N c m
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hc : Continuous (fun u : ℝ => slope N c * (u : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  calc
    cellMean N c m = ∫ u in cell m, affine u :=
      setIntegral_congr_fun measurableSet_Ioo (fun _ hu => cell_affine N c m hu)
    _ = ∫ u in (m : ℝ)..((m : ℝ) + 1), affine u := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      rfl
    _ = _ := by
      dsimp [affine]
      rw [intervalIntegral.integral_sub hc.intervalIntegrable
        continuous_const.intervalIntegrable, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      have hi : (∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ)) =
          (m : ℂ) + 1 / 2 := by
        rw [intervalIntegral.integral_of_le hle, integral_complex_ofReal,
          ← intervalIntegral.integral_of_le hle, integral_id]
        push_cast
        ring
      rw [hi]
      have hwidth : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
      rw [hwidth, one_smul]

private theorem cellMean_sq_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖cellMean N c m‖ ^ 2 ≤ ∫ u in cell m, ‖reciprocalSynthesis N c u‖ ^ 2 := by
  let affine : ℝ → ℂ := fun u => slope N c * (u : ℂ) - floorMoment N c m
  have hc : Continuous affine :=
    (continuous_const.mul Complex.continuous_ofReal).sub continuous_const
  have ha : (reciprocalSynthesis N c) =ᵐ[volume.restrict (cell m)] affine :=
    (show EqOn (reciprocalSynthesis N c) affine (cell m) from
      fun _ hu => cell_affine N c m hu).eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo)
  have hsq : (fun u => ‖reciprocalSynthesis N c u‖ ^ 2)
      =ᵐ[volume.restrict (cell m)] fun u => ‖affine u‖ ^ 2 := by
    filter_upwards [ha] with u hu
    rw [hu]
  have hInt : IntegrableOn (reciprocalSynthesis N c) (cell m) :=
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr ha.symm
  have hIntSq : IntegrableOn (fun u => ‖reciprocalSynthesis N c u‖ ^ 2) (cell m) :=
    (((hc.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr hsq.symm
  have hvol : volume (cell m) = 1 := by
    unfold cell
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]
  have convexSq : ConvexOn ℝ univ (fun z : ℂ => ‖z‖ ^ 2) := by
    have hs : ((norm : ℂ → ℝ) '' univ) ⊆ Ici 0 := by
      rintro _ ⟨z, _, rfl⟩
      exact norm_nonneg _
    have hnorm := convexOn_univ_norm (E := ℂ)
    exact ((convexOn_pow (𝕜 := ℝ) 2).subset hs hnorm.convex_image).comp hnorm
      (fun x hx y _ hxy => pow_le_pow_left₀ (hs hx) hxy 2)
  have h := convexSq.map_set_average_le (continuous_norm.pow 2).continuousOn
    isClosed_univ (by simp [hvol]) (by simp [hvol])
    (Filter.Eventually.of_forall fun _ => mem_univ _) hInt hIntSq
  simpa [cellMean, setAverage_eq, measureReal_def, hvol] using h

private theorem cellMean_weighted_sq_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (m : ℕ) {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (hub : ∀ u ∈ cell m, u ≤ b * d) :
    ‖cellMean N c m / (d : ℂ)‖ ^ 2 ≤ b ^ 2 * ∫ u in cell m, energy N c u := by
  have hInt := (reciprocal_energy N c).1.mono_set (cell_subset_pos m)
  have ha : EqOn (reciprocalSynthesis N c)
      (fun u => slope N c * (u : ℂ) - floorMoment N c m) (cell m) :=
    fun _ hu => cell_affine N c m hu
  have hIntSq : IntegrableOn (fun u => ‖reciprocalSynthesis N c u‖ ^ 2) (cell m) := by
    have hc : Continuous (fun u : ℝ => ‖slope N c * (u : ℂ) - floorMoment N c m‖ ^ 2) :=
      ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).norm.pow 2
    apply (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr
    filter_upwards [ha.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo)] with u hu
    rw [hu]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_pow]
  refine (div_le_div_of_nonneg_right (cellMean_sq_le N c m) (sq_nonneg d)).trans ?_
  have hI := integral_mono_ae (hIntSq.div_const (d ^ 2)) (hInt.const_mul (b ^ 2))
    (show (fun u => ‖reciprocalSynthesis N c u‖ ^ 2 / d ^ 2) ≤ᵐ[volume.restrict (cell m)]
      (fun u => b ^ 2 * energy N c u) from by
      filter_upwards [ae_restrict_mem (s := cell m) measurableSet_Ioo] with u hu
      have hu0 : 0 < u := cell_subset_pos m hu
      have hu2 : (u / d) ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hd).mpr (hub u hu)) 2
      change ‖reciprocalSynthesis N c u‖ ^ 2 / d ^ 2 ≤ b ^ 2 * energy N c u
      calc
        _ = (u / d) ^ 2 * energy N c u := by
          rw [energy, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, div_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hu2 (sq_nonneg _))
  rwa [integral_div, integral_const_mul] at hI

private theorem sum_cell_energy_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (s : ℕ) :
    (∑ i : Fin N, ∫ u in cell (i.val + s), energy N c u) ≤ ‖synthesis N c‖ ^ 2 := by
  have h := reciprocal_energy N c
  rw [← h.2, ← integral_biUnion_finset Finset.univ
    (s := fun i : Fin N => cell (i.val + s)) (fun _ _ => measurableSet_Ioo)]
  · apply setIntegral_mono_set h.1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    apply HasSubset.Subset.eventuallyLE
    intro u hu
    simp only [mem_iUnion, Finset.mem_univ, iUnion_true] at hu
    obtain ⟨i, hi⟩ := hu
    exact cell_subset_pos (i.val + s) hi
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro u hi hj
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcast : ((i.val + s : ℕ) : ℝ) + 1 ≤ (j.val + s : ℕ) := by
        exact_mod_cast (show i.val + s + 1 ≤ j.val + s by omega)
      exact (not_lt_of_ge hcast) (hj.1.trans hi.2)
    · have hcast : ((j.val + s : ℕ) : ℝ) + 1 ≤ (i.val + s : ℕ) := by
        exact_mod_cast (show j.val + s + 1 ≤ i.val + s by omega)
      exact (not_lt_of_ge hcast) (hi.1.trans hj.2)
  · exact fun i _ => h.1.mono_set (cell_subset_pos (i.val + s))

private theorem slope_norm_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    ‖slope N c‖ ≤ ‖synthesis N c‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := reciprocal_energy N c
  calc
    ‖slope N c‖ ^ 2 = ∫ u in cell 0, energy N c u := by
      rw [← setIntegral_congr_fun measurableSet_Ioo
        (show EqOn (fun _ => ‖slope N c‖ ^ 2) (energy N c) (cell 0) from by
          intro u hu
          have hne : (u : ℂ) ≠ 0 := by exact_mod_cast (cell_subset_pos 0 hu).ne'
          rw [energy, cell_affine N c 0 hu]
          simp [floorMoment, hne])]
      simp [cell, measureReal_def, Real.volume_Ioo]
    _ ≤ _ := he.2 ▸ setIntegral_mono_set he.1
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (cell_subset_pos 0).eventuallyLE

end D5.S3.Observer.Hilbert.NymanGramLower
