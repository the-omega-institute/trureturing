/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedCertificates/IntervalStep
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Isometric real step functions and contractive cell averages. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedLpTemplates
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Omega original.

# A contractive finite step-space retraction in real Lp

Each coordinate occupies a disjoint interval. Jensen's inequality controls
averaging on each cell, and a constant value on each cell gives the left inverse.
-/

open MeasureTheory Set Filter Function
open scoped BigOperators MeasureTheory

namespace SimpleGraph.PinnedLp

noncomputable abbrev IntervalSpace (p : ℝ) :=
  MeasureTheory.Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))

namespace Step

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable {D : Type*} [Fintype D] [Nonempty D]

local notation "μ" => (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ)

private noncomputable def cell (D : Type*) [Fintype D] (i : D) : Set ℝ :=
  Ioc (((Fintype.equivFin D i).val : ℝ) / Fintype.card D)
    (((Fintype.equivFin D i).val + 1 : ℝ) / Fintype.card D)

private theorem cell_measurable (i : D) : MeasurableSet (cell D i) := measurableSet_Ioc

private theorem card_pos : (0 : ℝ) < Fintype.card D := by
  exact_mod_cast Fintype.card_pos

private theorem cell_subset (i : D) : cell D i ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hx' : _ < x ∧ x ≤ _ := hx
  have hcard : 0 < (Fintype.card D : ℝ) := card_pos
  have hi : ((Fintype.equivFin D i).val : ℝ) + 1 ≤ Fintype.card D := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.equivFin D i).isLt
  exact ⟨(div_nonneg (by positivity) hcard.le).trans hx'.1.le,
    hx'.2.trans ((div_le_one hcard).2 hi)⟩

private theorem cell_disjoint : Pairwise (Disjoint on cell D) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hcard : 0 < (Fintype.card D : ℝ) := card_pos
  have hne : (Fintype.equivFin D i).val ≠ (Fintype.equivFin D j).val :=
    fun he => hij ((Fintype.equivFin D).injective (Fin.ext he))
  have hi₁ := (div_lt_iff₀ hcard).1 hi.1
  have hi₂ := (le_div_iff₀ hcard).1 hi.2
  have hj₁ := (div_lt_iff₀ hcard).1 hj.1
  have hj₂ := (le_div_iff₀ hcard).1 hj.2
  rcases lt_or_gt_of_ne hne with h | h
  · have hs : ((Fintype.equivFin D i).val : ℝ) + 1 ≤ (Fintype.equivFin D j).val := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have hs : ((Fintype.equivFin D j).val : ℝ) + 1 ≤ (Fintype.equivFin D i).val := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith

private noncomputable def mass (D : Type*) [Fintype D] : ℝ := (Fintype.card D : ℝ)⁻¹

private theorem mass_pos : 0 < mass D := inv_pos.mpr card_pos

private theorem cell_measure (i : D) : μ (cell D i) = ENNReal.ofReal (mass D) := by
  rw [Measure.restrict_apply (cell_measurable i), inter_eq_left.mpr (cell_subset i)]
  unfold cell
  rw [Real.volume_Ioc]
  congr 1
  simp only [mass]
  ring

private theorem cell_real (i : D) : Measure.real μ (cell D i) = mass D := by
  rw [measureReal_def, cell_measure, ENNReal.toReal_ofReal mass_pos.le]

private noncomputable def stepScale (p : ℝ) (D : Type*) [Fintype D] : ℝ :=
  mass D ^ (-(1 / p))

private noncomputable def step (p : ℝ) (x : Space p D) : IntervalSpace p :=
  ∑ i, indicatorConstLp (ENNReal.ofReal p) (cell_measurable i)
    (measure_ne_top μ _) (stepScale p D * x i)

private theorem step_ae (x : Space p D) :
    ∀ᵐ y ∂μ, step p x y =
      ∑ i, (cell D i).indicator (fun _ => stepScale p D * x i) y :=
  (Lp.coeFn_finsetSum _ _).trans <| by
    have h : (∑ i : D, ⇑(indicatorConstLp (ENNReal.ofReal p) (cell_measurable i)
        (measure_ne_top μ _) (stepScale p D * x i) : IntervalSpace p)) =ᵐ[μ]
        ∑ i : D, (cell D i).indicator (fun _ => stepScale p D * x i) :=
      eventuallyEq_sum fun i _ => indicatorConstLp_coeFn
    filter_upwards [h] with y hy
    simpa only [Finset.sum_apply] using hy

private theorem step_value (x : Space p D) (i : D) :
    ∀ᵐ y ∂μ, y ∈ cell D i → step p x y = stepScale p D * x i := by
  classical
  filter_upwards [step_ae x] with y hy hym
  rw [hy, Finset.sum_eq_single i, indicator_of_mem hym]
  · intro j _ hj
    exact indicator_of_notMem (fun hjm => Set.disjoint_left.mp (cell_disjoint hj) hjm hym) _
  · simp

private theorem interval_norm_pow (hp : 0 < p) (u : IntervalSpace p) :
    ‖u‖ ^ p = ∫ y, ‖u y‖ ^ p ∂μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u),
    ENNReal.toReal_ofReal hp.le, Real.rpow_inv_rpow _ hp.ne']
  exact integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _

private theorem integrable_power (hp : 0 < p) (u : IntervalSpace p) :
    Integrable (fun y => ‖u y‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    (Lp.memLp u).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private theorem step_norm_pow (hp : 0 < p) (x : Space p D) :
    ‖step p x‖ ^ p = ‖x‖ ^ p := by
  rw [interval_norm_pow hp, ← sum_power_eq_norm_power hp]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ⋃ i, cell D i) (by
    filter_upwards [step_ae x] with y hy hyout
    rw [hy]
    have hz (i : D) : y ∉ cell D i := fun h => hyout (mem_iUnion.mpr ⟨i, h⟩)
    simp [indicator_of_notMem (hz _), Real.zero_rpow hp.ne'])]
  rw [integral_iUnion_fintype cell_measurable cell_disjoint (fun i =>
    (integrable_power hp (step p x)).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  have hval := (step_value x i).mono fun y hy hmem =>
    congrArg (fun z : ℝ => ‖z‖ ^ p) (hy hmem)
  rw [setIntegral_congr_ae (cell_measurable i) hval, setIntegral_const,
    cell_real, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  have hs : 0 < stepScale p D := Real.rpow_pos_of_pos mass_pos _
  rw [abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _)]
  have hh : (stepScale p D) ^ p = (mass D)⁻¹ := by
    unfold stepScale
    rw [← Real.rpow_mul mass_pos.le, show -(1 / p) * p = -1 by field_simp [hp.ne']]
    exact Real.rpow_neg_one _
  rw [hh, ← mul_assoc, mul_inv_cancel₀ mass_pos.ne', one_mul]

private noncomputable def embedding (hp : 0 < p) :
    Space p D →ₗᵢ[ℝ] IntervalSpace p where
  toFun := step p
  map_add' x y := by
    simp [step, PiLp.add_apply, mul_add, ← indicatorConstLp_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [step, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Lp.ext
    have hcoe (a : ℝ) :
        ⇑(indicatorConstLp (ENNReal.ofReal p) (cell_measurable i)
          (measure_ne_top μ _) a : IntervalSpace p) =ᵐ[μ]
          (cell D i).indicator (fun _ => a) := indicatorConstLp_coeFn
    filter_upwards [hcoe (stepScale p D * (c • x) i),
      Lp.coeFn_smul c (indicatorConstLp (ENNReal.ofReal p) (cell_measurable i)
        (measure_ne_top μ _) (stepScale p D * x i)), hcoe (stepScale p D * x i)] with y hl hm hr
    rw [hl, hm]
    change _ = c * indicatorConstLp _ _ _ _ y
    rw [hr]
    by_cases hy : y ∈ cell D i <;>
      simp [hy, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' x := Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)
    (step_norm_pow hp x)

private noncomputable def averageCell (u : IntervalSpace p) (i : D) : ℝ :=
  (mass D) ^ (1 / p) * (⨍ y in cell D i, u y ∂μ)

private noncomputable def averagingLinear :
    IntervalSpace p →ₗ[ℝ] Space p D where
  toFun u := WithLp.toLp _ (averageCell u)
  map_add' u v := by
    apply PiLp.ext
    intro i
    simp only [averageCell, PiLp.toLp_apply, PiLp.add_apply, setAverage_eq,
      smul_eq_mul]
    rw [setIntegral_congr_ae (cell_measurable i)
      ((Lp.coeFn_add u v).mono fun _ h _ => h)]
    simp only [Pi.add_apply]
    rw [integral_add ((Lp.memLp u).integrable Fact.out).integrableOn
      ((Lp.memLp v).integrable Fact.out).integrableOn]
    ring
  map_smul' c u := by
    apply PiLp.ext
    intro i
    simp only [averageCell, PiLp.toLp_apply, PiLp.smul_apply, setAverage_eq,
      smul_eq_mul, RingHom.id_apply]
    rw [setIntegral_congr_ae (cell_measurable i)
      ((Lp.coeFn_smul c u).mono fun _ h _ => h)]
    simp only [Pi.smul_apply]
    rw [integral_smul, smul_eq_mul]
    ring

private theorem averaging_le (hp : 1 ≤ p) (u : IntervalSpace p) :
    ‖(averagingLinear (D := D)) u‖ ≤ ‖u‖ := by
  have hp' : 0 < p := by linarith
  have hi := integrable_power hp' u
  have hrange : norm '' (univ : Set ℝ) = Ici (0 : ℝ) := by
    ext z
    constructor
    · rintro ⟨x, _, rfl⟩
      exact norm_nonneg x
    · intro hz
      exact ⟨z, mem_univ _, by simpa only [Real.norm_eq_abs] using abs_of_nonneg (mem_Ici.mp hz)⟩
  have hconv : ConvexOn ℝ univ (fun z : ℝ => ‖z‖ ^ p) := by
    have hbase : ConvexOn ℝ (norm '' (univ : Set ℝ)) (fun z : ℝ => z ^ p) := by
      rw [hrange]
      exact convexOn_rpow hp
    apply hbase.comp convexOn_univ_norm
    intro a ha b _ hab
    rw [hrange] at ha
    exact Real.rpow_le_rpow (mem_Ici.mp ha) hab hp'.le
  have hone (i : D) :
      |averageCell u i| ^ p ≤ ∫ y in cell D i, ‖u y‖ ^ p ∂μ := by
    have hcell : μ (cell D i) ≠ 0 := by
      rw [cell_measure]
      exact (ENNReal.ofReal_pos.mpr mass_pos).ne'
    have h := hconv.map_set_average_le
      ((Real.continuous_rpow_const hp'.le).comp continuous_norm).continuousOn
      isClosed_univ hcell (measure_ne_top μ _) (Filter.Eventually.of_forall fun _ => mem_univ _)
      ((Lp.memLp u).integrable Fact.out).integrableOn hi.integrableOn
    have hm : (mass D ^ (1 / p)) ^ p = mass D := by
      rw [one_div, Real.rpow_inv_rpow mass_pos.le hp'.ne']
    have hm0 : 0 < mass D ^ (1 / p) := Real.rpow_pos_of_pos mass_pos _
    rw [averageCell, abs_mul, abs_of_pos hm0, Real.mul_rpow hm0.le (abs_nonneg _), hm]
    simp only [Function.comp_apply, Real.norm_eq_abs, setAverage_eq, cell_real, smul_eq_mul] at h
    simpa only [← mul_assoc, mul_inv_cancel₀ (mass_pos (D := D)).ne', one_mul,
      setAverage_eq, cell_real, smul_eq_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left h (mass_pos (D := D)).le
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp').mp
  rw [← sum_power_eq_norm_power hp']
  change (∑ i, |averageCell u i| ^ p) ≤ _
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [← integral_iUnion_fintype cell_measurable cell_disjoint (fun _ => hi.integrableOn),
    interval_norm_pow hp']
  exact setIntegral_le_integral hi
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)

private noncomputable def averaging (hp : 1 ≤ p) :
    IntervalSpace p →L[ℝ] Space p D :=
  averagingLinear.mkContinuous 1 (fun u => by simpa using averaging_le (D := D) hp u)

/-- A finite real coordinate space is an isometric retract of real Lp on the unit interval. -/
theorem exists_retract (hp : 1 ≤ p) :
    ∃ e : Space p D →ₗᵢ[ℝ] IntervalSpace p,
      ∃ P : IntervalSpace p →L[ℝ] Space p D, Function.LeftInverse P e ∧ ∀ u, ‖P u‖ ≤ ‖u‖ := by
  have hp' : 0 < p := by linarith
  refine ⟨embedding hp', averaging hp, ?_, averaging_le hp⟩
  intro x
  apply PiLp.ext
  intro i
  change averageCell (step p x) i = x i
  rw [averageCell, setAverage_eq, cell_real,
    setIntegral_congr_ae (cell_measurable i) (step_value x i), setIntegral_const, cell_real,
    smul_eq_mul, smul_eq_mul, ← mul_assoc (mass D)⁻¹, inv_mul_cancel₀ mass_pos.ne', one_mul,
    stepScale, ← mul_assoc, ← Real.rpow_add mass_pos]
  simp

end Step
end SimpleGraph.PinnedLp
