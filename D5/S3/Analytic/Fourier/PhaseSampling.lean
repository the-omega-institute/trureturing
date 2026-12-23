/- GID: D5/S3/Analytic/Fourier/PhaseSampling
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/PhaseSampling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Fourier.RiemannLebesgueLemma]
   utility: none
   digest: Fourier phase convergence along unbounded sampling times has Lebesgue measure zero. -/

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.Fourier.PhaseSampling

/-- Convergence of divergent-frequency phases to one on a finite-measure set
forces the set to be Lebesgue null. -/
private theorem volume_eq_zero_of_tendsto_fourierChar_one
    {E : Set ℝ} (hE : MeasurableSet E) (hfinite : volume E ≠ ∞)
    {frequency : ℕ → ℝ} (hfrequency : Tendsto frequency atTop (cocompact ℝ))
    (hpoint : ∀ᵐ x ∂(volume.restrict E),
      Tendsto (fun n => (𝐞 (-(x * frequency n)) : ℂ)) atTop (𝓝 1)) :
    volume E = 0 := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hfinite
  let phase (w x : ℝ) : ℂ := 𝐞 (-(x * w))
  have hmeas (w : ℝ) : Continuous (phase w) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp ((continuous_id.mul continuous_const).neg))
  have hDCT : Tendsto (fun n => ∫ x in E, phase (frequency n) x) atTop
      (𝓝 (∫ _x in E, (1 : ℂ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun n => (hmeas _).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ (fun x => by simp [phase])
    · exact hpoint
  have hRL : Tendsto (fun n => ∫ x in E, phase (frequency n) x) atTop (𝓝 0) := by
    have h (w : ℝ) (x : ℝ) :
        (𝐞 (-(x * w))) • E.indicator (fun _ => (1 : ℂ)) x =
          E.indicator (phase w) x := by
      by_cases hx : x ∈ E <;> simp [hx, phase, Circle.smul_def, smul_eq_mul]
    have hfourier := Real.tendsto_integral_exp_smul_cocompact
      (E.indicator (fun _ => (1 : ℂ)))
    simp only [h, integral_indicator hE] at hfourier
    exact hfourier.comp hfrequency
  have hmass : (∫ _x in E, (1 : ℂ)) = 0 := tendsto_nhds_unique hDCT hRL
  have hreal := congrArg Complex.re hmass
  simp [integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ] at hreal
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right hfinite

/-- The complex Fourier characters observed at one frequency over a sample sequence. -/
def phaseSamples (time : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℂ :=
  𝐞 (x * time n)

/-- The convergence set of real Fourier-character phases at unbounded times is Lebesgue null. -/
theorem volume_phase_convergence_eq_zero {time : ℕ → ℝ}
    (hunbounded : ¬ BddAbove (Set.range fun n => |time n|)) :
    volume {x : ℝ | ∃ c : ℂ, Tendsto (phaseSamples time x) atTop (𝓝 c)} = 0 := by
  let E := {x : ℝ | ∃ c : ℂ, Tendsto (phaseSamples time x) atTop (𝓝 c)}
  have hphase (s : ℝ) : Continuous fun x : ℝ => (𝐞 (x * s) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const))
  have hE : MeasurableSet E := measurableSet_exists_tendsto (fun n => (hphase (time n)).measurable)
  have hchoice (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ (n : ℝ) ≤ |time n - time m| := by
    let B : ℝ := ∑ k ∈ Finset.range n, |time k|
    obtain ⟨value, ⟨m, rfl⟩, hm⟩ := not_bddAbove_iff.mp hunbounded (B + |time n| + n)
    have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => abs_nonneg (time k))
    have hnm : n ≤ m := by
      by_contra! hmn
      have habs : |time m| ≤ B :=
        Finset.single_le_sum (fun k _ => abs_nonneg (time k)) (Finset.mem_range.mpr hmn)
      linarith [abs_nonneg (time n), Nat.cast_nonneg (α := ℝ) n]
    refine ⟨m, hnm, ?_⟩
    have htri : |time m| ≤ |time n - time m| + |time n| := by
      simpa [abs_sub_comm, add_comm] using (abs_sub_abs_le_abs_sub (time m) (time n))
    linarith
  choose other hother hgap using hchoice
  let frequency (n : ℕ) := time n - time (other n)
  have hfrequency : Tendsto frequency atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun n => by simpa [Real.norm_eq_abs, frequency] using hgap n)
      tendsto_natCast_atTop_atTop
  have hother' : Tendsto other atTop atTop := tendsto_atTop_mono hother tendsto_id
  have hz (x : ℝ) (hx : x ∈ E) :
      Tendsto (fun n => (𝐞 (-(x * frequency n)) : ℂ)) atTop (𝓝 1) := by
    obtain ⟨c, hc⟩ := hx
    have hcnorm : ‖c‖ = 1 := tendsto_nhds_unique hc.norm (by simp [phaseSamples])
    have hcne : c ≠ 0 := by
      intro h
      simp [h] at hcnorm
    have ha : Tendsto (fun n => (𝐞 (x * time (other n)) : ℂ)) atTop (𝓝 c) := hc.comp hother'
    have hr := ha.div hc hcne
    have heq (n : ℕ) : (𝐞 (-(x * frequency n)) : ℂ) =
        (𝐞 (x * time (other n)) : ℂ) / (𝐞 (x * time n) : ℂ) := by
      have harg : -(x * frequency n) = x * time (other n) + -(x * time n) := by
        unfold frequency
        ring
      rw [harg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
      simp [div_eq_mul_inv]
    change Tendsto (fun n => (𝐞 (x * time (other n)) : ℂ) / (𝐞 (x * time n) : ℂ))
      atTop (𝓝 (c / c)) at hr
    simpa only [heq, div_self hcne] using hr
  have hparts (n : ℕ) : volume (E ∩ Icc (-(n : ℝ)) n) = 0 := by
    refine volume_eq_zero_of_tendsto_fourierChar_one (hE.inter measurableSet_Icc) ?_ hfrequency ?_
    · exact ne_of_lt ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
    · rw [ae_restrict_iff' (hE.inter measurableSet_Icc)]
      exact ae_of_all _ (fun x hx => hz x hx.1)
  have hunion : E = ⋃ n : ℕ, E ∩ Icc (-(n : ℝ)) n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.mpr ⟨n, hx, abs_le.mp hn⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
  change volume E = 0
  rw [hunion]
  exact measure_iUnion_null hparts

end D5.S3.Analytic.Fourier.PhaseSampling
