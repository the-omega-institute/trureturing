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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Defs

/-! A quantitative lower bound for finite arithmetic Nyman synthesis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanGramLower

open Set MeasureTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective (floorMoment cell_identity)
open D5.S3.Observer.Hilbert.NymanTailCentering (tailMoment squared_norm_integral synthesis_representative)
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
    reciprocalSynthesis N c u = tailMoment N c * (u : ℂ) - floorMoment N c m := by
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
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := by
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (synthesis N c))).mp
      (Lp.memLp (synthesis N c))).congr ha
  have himage : (fun u : ℝ => u⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Set.mem_Ioi.mpr (inv_pos.mpr (Set.mem_Ioi.mp hu))
    · intro hx
      exact ⟨x⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr (Set.mem_Ioi.mp hx)), inv_inv x⟩
  have hder (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun v : ℝ => v⁻¹) (-(u ^ 2)⁻¹) (Ioi 0) u :=
    (hasDerivAt_inv (ne_of_gt hu)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => u⁻¹) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  have heq : EqOn (fun u : ℝ => |-(u ^ 2)⁻¹| • f u⁻¹) (energy N c) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    change |-(u ^ 2)⁻¹| * ‖reciprocalSynthesis N c u‖ ^ 2 =
      ‖reciprocalSynthesis N c u / (u : ℂ)‖ ^ 2
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (u ^ 2)⁻¹), norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu', div_pow, div_eq_mul_inv, mul_comm]
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hder hinj f).mp (himage.symm ▸ hf)
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj f
  rw [himage] at hchange
  refine ⟨hint.congr (heq.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioi)), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← hchange, squared_norm_integral]
  exact integral_congr_ae ha.symm

private theorem cellMean_eq (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    cellMean N c m = tailMoment N c * ((m : ℂ) + 1 / 2) - floorMoment N c m := by
  let affine : ℝ → ℂ := fun u => tailMoment N c * (u : ℂ) - floorMoment N c m
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hc : Continuous (fun u : ℝ => tailMoment N c * (u : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  calc
    cellMean N c m = ∫ u in cell m, affine u :=
      setIntegral_congr_fun measurableSet_Ioo (fun _ hu => cell_affine N c m hu)
    _ = ∫ u in (m : ℝ)..((m : ℝ) + 1), affine u := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      rfl
    _ = _ := by
      dsimp [affine]
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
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
  let affine : ℝ → ℂ := fun u => tailMoment N c * (u : ℂ) - floorMoment N c m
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
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hn := (convexOn_univ_norm (E := ℂ)).2 hx hy ha hb hab
    change ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ at hn
    change ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  have h := convexSq.map_set_average_le (continuous_norm.pow 2).continuousOn
    isClosed_univ (by simp [hvol]) (by simp [hvol])
    (Filter.Eventually.of_forall fun _ => mem_univ _) hInt hIntSq
  simpa [cellMean, setAverage_eq, measureReal_def, hvol] using h

private theorem cellMean_weighted_sq_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N))
    (m : ℕ) {d b : ℝ} (hd : 0 < d) (hub : ∀ u ∈ cell m, u ≤ b * d) :
    ‖cellMean N c m / (d : ℂ)‖ ^ 2 ≤ b ^ 2 * ∫ u in cell m, energy N c u := by
  have hInt := (reciprocal_energy N c).1.mono_set (cell_subset_pos m)
  have ha : EqOn (reciprocalSynthesis N c)
      (fun u => tailMoment N c * (u : ℂ) - floorMoment N c m) (cell m) :=
    fun _ hu => cell_affine N c m hu
  have hIntSq : IntegrableOn (fun u => ‖reciprocalSynthesis N c u‖ ^ 2) (cell m) := by
    have hc : Continuous (fun u : ℝ => ‖tailMoment N c * (u : ℂ) - floorMoment N c m‖ ^ 2) :=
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
    refine (show (⋃ i ∈ (Finset.univ : Finset (Fin N)), cell (i.val + s)) ⊆
      Ioi (0 : ℝ) from ?_).eventuallyLE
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
    ‖tailMoment N c‖ ≤ ‖synthesis N c‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := reciprocal_energy N c
  calc
    ‖tailMoment N c‖ ^ 2 = ∫ u in cell 0, energy N c u := by
      rw [← setIntegral_congr_fun (s := cell 0) measurableSet_Ioo
        (show EqOn (fun _ => ‖tailMoment N c‖ ^ 2) (energy N c) (cell 0) from by
          intro u hu
          have hne : (u : ℂ) ≠ 0 := by exact_mod_cast (cell_subset_pos 0 hu).ne'
          rw [energy, cell_affine N c 0 hu]
          simp [floorMoment, hne])]
      simp [cell, measureReal_def, Real.volume_Ioo]
    _ ≤ _ := he.2 ▸ setIntegral_mono_set he.1
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (cell_subset_pos 0).eventuallyLE

private def averageVector {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) (s : ℕ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => cellMean N c (i.val + s) / ((i.val + 1 : ℕ) : ℂ)

private theorem averageVector_norm_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (s : ℕ) :
    ‖averageVector c s‖ ≤ ((s : ℝ) + 1) * ‖synthesis N c‖ := by
  have hnonneg : 0 ≤ ((s : ℝ) + 1) * ‖synthesis N c‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hnonneg).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  calc
    _ ≤ ∑ i : Fin N, ((s : ℝ) + 1) ^ 2 * ∫ u in cell (i.val + s), energy N c u := by
      apply Finset.sum_le_sum
      intro i _
      change ‖cellMean N c (i.val + s) / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2 ≤ _
      have hd : 0 < ((i.val + 1 : ℕ) : ℝ) := by positivity
      rw [← Complex.ofReal_natCast]
      apply cellMean_weighted_sq_le N c (i.val + s) hd
      intro u hu
      have hul : u < ((i.val + s : ℕ) : ℝ) + 1 := hu.2
      push_cast at hul
      push_cast
      exact hul.le.trans (by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (Nat.cast_nonneg s)])
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_cell_energy_le N c s) (sq_nonneg _)

private theorem sum_inv_sq_le (N : ℕ) :
    (∑ i : Fin N, ((i.val : ℝ) + 1)⁻¹ ^ 2) ≤ 2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have hterm : ((N : ℝ) + 1)⁻¹ ^ 2 ≤
        2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 1 + 1) := by
      have h1 : 0 < (N : ℝ) + 1 := by positivity
      have h2 : 0 < (N : ℝ) + 1 + 1 := by positivity
      field_simp
      nlinarith [Nat.cast_nonneg N (α := ℝ)]
    linarith

private def slopeVector {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => tailMoment N c / ((i.val + 1 : ℕ) : ℂ)

private theorem slopeVector_norm_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    ‖slopeVector c‖ ≤ Real.sqrt 2 * ‖synthesis N c‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change (∑ i : Fin N, ‖tailMoment N c / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤ _
  have hfactor (i : Fin N) :
      ‖tailMoment N c / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2 =
        ‖tailMoment N c‖ ^ 2 * (((i.val : ℝ) + 1)⁻¹) ^ 2 := by
    rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_pow]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hsum : (∑ i : Fin N, ((i.val : ℝ) + 1)⁻¹ ^ 2) ≤ 2 :=
    (sum_inv_sq_le N).trans (by linarith [show 0 ≤ 2 / ((N : ℝ) + 1) by positivity])
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (slope_norm_le N c)
  calc
    _ ≤ ‖tailMoment N c‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ ‖synthesis N c‖ ^ 2 * 2 := mul_le_mul_of_nonneg_right hs (by norm_num)
    _ = _ := by ring

private def weightedJumps {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i =>
    (floorMoment N c (i.val + 1) - floorMoment N c i.val) / ((i.val + 1 : ℕ) : ℂ)

private theorem weightedJumps_norm_le (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    ‖weightedJumps c‖ ≤ (3 + Real.sqrt 2) * ‖synthesis N c‖ := by
  have h : weightedJumps c = slopeVector c + averageVector c 0 - averageVector c 1 := by
    ext i
    change (floorMoment N c (i.val + 1) - floorMoment N c i.val) / ((i.val + 1 : ℕ) : ℂ) =
      tailMoment N c / ((i.val + 1 : ℕ) : ℂ) +
        cellMean N c (i.val + 0) / ((i.val + 1 : ℕ) : ℂ) -
        cellMean N c (i.val + 1) / ((i.val + 1 : ℕ) : ℂ)
    rw [Nat.add_zero, cellMean_eq, cellMean_eq]
    push_cast
    ring_nf
  rw [h]
  refine (norm_sub_le _ _).trans
    ((add_le_add_left (norm_add_le (slopeVector c) (averageVector c 0))
      ‖averageVector c 1‖).trans ?_)
  have h0 := averageVector_norm_le N c 0
  have h1 := averageVector_norm_le N c 1
  norm_num at h0 h1
  linarith [slopeVector_norm_le N c]

#print axioms weightedJumps_norm_le

private def coefficient {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) (k : ℕ) : ℂ :=
  if hk : 0 < k ∧ k ≤ N then c ⟨k - 1, by omega⟩ else 0

private theorem coefficient_at {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    coefficient c (i.val + 1) = c i := by
  simp [coefficient, i.isLt]

private def divisorSum {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) (j : ℕ) : ℂ :=
  ∑ k ∈ j.divisors, coefficient c k

private theorem sum_divisors_fin {N j : ℕ} (hj : 0 < j) (hjN : j ≤ N) (f : ℕ → ℂ) :
    (∑ k ∈ j.divisors, f k) =
      ∑ i : Fin N, if i.val + 1 ∣ j then f (i.val + 1) else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk => (⟨k - 1, ?_⟩ : Fin N)) ?_ ?_ ?_ ?_
  · have hk0 := Nat.pos_of_mem_divisors hk
    have hkN := (Nat.le_of_dvd hj (Nat.dvd_of_mem_divisors hk)).trans hjN
    omega
  · intro k hk
    have hk0 := Nat.pos_of_mem_divisors hk
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_add_cancel hk0]
      using Nat.dvd_of_mem_divisors hk
  · intro k hk l hl h
    have hk0 := Nat.pos_of_mem_divisors hk
    have hl0 := Nat.pos_of_mem_divisors hl
    have he : k - 1 = l - 1 := congrArg Fin.val h
    omega
  · intro i hi
    refine ⟨i.val + 1, Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hi).2, hj.ne'⟩, ?_⟩
    exact Fin.ext (by simp)
  · intro k hk
    rw [Nat.sub_add_cancel (Nat.pos_of_mem_divisors hk)]

private theorem floorMoment_jump {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    floorMoment N c (i.val + 1) - floorMoment N c i.val = divisorSum c (i.val + 1) := by
  rw [divisorSum, sum_divisors_fin (N := N) (by omega) (by omega), floorMoment, floorMoment,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.val + 1 ∣ i.val + 1
  · rw [ite_eq_left h, coefficient_at, Nat.succ_div_of_dvd h, Nat.cast_add, Nat.cast_one]
    ring
  · rw [ite_eq_right h, Nat.succ_div_of_not_dvd h, sub_self]

private def quotientIndex {N : ℕ} (d : ℕ) (i : Fin N) : Fin N :=
  ⟨(i.val + 1) / d - 1, by
    have h := Nat.div_le_self (i.val + 1) d
    omega⟩

private def insertMultiples {N : ℕ} (d : ℕ) (v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => if d ∣ i.val + 1 then v (quotientIndex d i) else 0

private theorem insertMultiples_norm_le {N d : ℕ} (hd : 0 < d)
    (v : EuclideanSpace ℂ (Fin N)) : ‖insertMultiples d v‖ ≤ ‖v‖ := by
  classical
  let support := (Finset.univ : Finset (Fin N)).filter (fun i => d ∣ i.val + 1)
  have hinj : Set.InjOn (quotientIndex d : Fin N → Fin N) support := by
    intro i hi j hj he
    have hdi := (Finset.mem_filter.mp hi).2
    have hdj := (Finset.mem_filter.mp hj).2
    have hi0 := Nat.div_pos (Nat.le_of_dvd (by omega) hdi) hd
    have hj0 := Nat.div_pos (Nat.le_of_dvd (by omega) hdj) hd
    have hev : (i.val + 1) / d - 1 = (j.val + 1) / d - 1 := congrArg Fin.val he
    have hq : (i.val + 1) / d = (j.val + 1) / d := by omega
    have hab : i.val + 1 = j.val + 1 :=
      (Nat.div_mul_cancel hdi).symm.trans
        ((congrArg (· * d) hq).trans (Nat.div_mul_cancel hdj))
    exact Fin.ext (by omega)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    (∑ i : Fin N, ‖insertMultiples d v i‖ ^ 2) =
        ∑ i ∈ support, ‖v (quotientIndex d i)‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      change ‖if d ∣ i.val + 1 then v (quotientIndex d i) else 0‖ ^ 2 = _
      split <;> simp_all
    _ = ∑ i ∈ support.image (quotientIndex d), ‖v i‖ ^ 2 :=
      (Finset.sum_image (f := fun i : Fin N => ‖v i‖ ^ 2) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

private def weightedCoefficients {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => c i / ((i.val + 1 : ℕ) : ℂ)

private def moebiusWeight (d : ℕ) : ℂ :=
  (ArithmeticFunction.moebius d : ℂ) / (d : ℂ)

private theorem weighted_recovery {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) :
    weightedCoefficients c = ∑ d : Fin N,
      moebiusWeight (d.val + 1) • insertMultiples (d.val + 1) (weightedJumps c) := by
  classical
  ext i
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := coefficient c) (g := divisorSum c)).mp (fun _ _ => rfl) (i.val + 1) (by omega)
  rw [Nat.sum_divisorsAntidiagonal (fun d k => ArithmeticFunction.moebius d • divisorSum c k)] at h
  change c i / ((i.val + 1 : ℕ) : ℂ) = (EuclideanSpace.projₗ i)
    (∑ d : Fin N, moebiusWeight (d.val + 1) • insertMultiples (d.val + 1) (weightedJumps c))
  rw [map_sum]
  calc
    _ = (∑ d ∈ (i.val + 1).divisors,
        ArithmeticFunction.moebius d • divisorSum c ((i.val + 1) / d)) /
        ((i.val + 1 : ℕ) : ℂ) := by rw [h, coefficient_at]
    _ = ∑ d ∈ (i.val + 1).divisors,
        (ArithmeticFunction.moebius d • divisorSum c ((i.val + 1) / d)) /
          ((i.val + 1 : ℕ) : ℂ) := Finset.sum_div _ _ _
    _ = _ := by
      rw [sum_divisors_fin (N := N) (by omega) (by omega)]
      apply Finset.sum_congr rfl
      intro d _
      change (if d.val + 1 ∣ i.val + 1 then
        (ArithmeticFunction.moebius (d.val + 1) • divisorSum c ((i.val + 1) / (d.val + 1))) /
          ((i.val + 1 : ℕ) : ℂ) else 0) =
        moebiusWeight (d.val + 1) *
          (if d.val + 1 ∣ i.val + 1 then weightedJumps c (quotientIndex (d.val + 1) i) else 0)
      split
      · rename_i hdiv
        let q := quotientIndex (d.val + 1) i
        have hq0 : 0 < (i.val + 1) / (d.val + 1) :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by omega)
        have hq : q.val + 1 = (i.val + 1) / (d.val + 1) :=
          Nat.sub_add_cancel hq0
        have hiq : i.val + 1 = (d.val + 1) * (q.val + 1) := by
          rw [hq, Nat.mul_comm, Nat.div_mul_cancel hdiv]
        have hjump : weightedJumps c q = divisorSum c (q.val + 1) / ((q.val + 1 : ℕ) : ℂ) := by
          change (floorMoment N c (q.val + 1) - floorMoment N c q.val) / _ = _
          rw [floorMoment_jump]
        rw [hjump, zsmul_eq_mul, ← hq, hiq, Nat.cast_mul, moebiusWeight]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      · rw [mul_zero]

private theorem weighted_recovery_norm_le {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) :
    ‖weightedCoefficients c‖ ≤ (harmonic N : ℝ) * ‖weightedJumps c‖ := by
  rw [weighted_recovery c]
  refine (norm_sum_le _ _).trans ?_
  have hnorm (d : Fin N) : ‖moebiusWeight (d.val + 1)‖ ≤ ((d.val + 1 : ℕ) : ℝ)⁻¹ := by
    rw [moebiusWeight, norm_div, Complex.norm_intCast, Complex.norm_natCast, ← one_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d.val + 1)) (by positivity)
  calc
    _ ≤ ∑ d : Fin N, ((d.val + 1 : ℕ) : ℝ)⁻¹ * ‖weightedJumps c‖ := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_smul]
      exact mul_le_mul (hnorm d) (insertMultiples_norm_le (by omega) _)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      rw [harmonic, Rat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ)⁻¹)]
      simp only [Rat.cast_inv, Rat.cast_natCast]

/-- The weighted coefficient energy is bounded by the actual half-line synthesis energy. -/
theorem synthesis_weighted_gram_lower (N : ℕ)
    (c : EuclideanSpace ℂ (Fin N)) :
    (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
      (3 + Real.sqrt 2) ^ 2 * (harmonic N : ℝ) ^ 2 * ‖synthesis N c‖ ^ 2 := by
  have hH : 0 ≤ (harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg fun i _ => by positivity
  have h := (weighted_recovery_norm_le c).trans
    (mul_le_mul_of_nonneg_left (weightedJumps_norm_le N c) hH)
  calc
    _ = ‖weightedCoefficients c‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
    _ ≤ ((harmonic N : ℝ) * ((3 + Real.sqrt 2) * ‖synthesis N c‖)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    _ = _ := by ring

#print axioms synthesis_weighted_gram_lower

end D5.S3.Observer.Hilbert.NymanGramLower
