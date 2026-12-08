/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockBranchLaw
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockBranchLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The labelled three-branch law of two signed clock ordinates. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Complex
open scoped NNReal ENNReal

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockBranchLaw

/-- The relative phase of two signed clock ordinates at the two delays. -/
noncomputable def phase (u v : ℝ) (p : ℝ × ℝ) : ℂ :=
  exp ((↑(u*p.1 - v*p.2) : ℂ) * I)

private theorem phase_integrable (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (u v : ℝ) :
    Integrable (phase u v) ν := by
  apply Integrable.of_bound (f := phase u v) (by unfold phase; fun_prop) 1
  filter_upwards with p
  simp [phase, Complex.norm_exp]

noncomputable def shared (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.map (fun t => (t,t))

noncomputable def reversed (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.map (fun t => (t,-t))

/-- The chosen preparation remains recorded even when the pairs coincide. -/
inductive ClockBranch
  | direct
  | conjugate
  | redraw
  deriving DecidableEq

instance : MeasurableSpace ClockBranch := ⊤

instance : MeasurableSingletonClass ClockBranch :=
  ⟨fun _ => trivial⟩

private def attachBranch (branch : ClockBranch) (pair : ℝ × ℝ) : ClockBranch × (ℝ × ℝ) :=
  (branch, pair)

private theorem measurable_attachBranch (branch : ClockBranch) :
    Measurable (attachBranch branch) :=
  measurable_const.prodMk measurable_id

/-- A joint law on the chosen preparation and its two signed ordinates. -/
noncomputable def labelledClockLaw (μ : Measure ℝ) (d c r : ℝ≥0) :
    Measure (ClockBranch × (ℝ × ℝ)) :=
  ((d : ℝ≥0∞) • (shared μ).map (attachBranch .direct) +
    (c : ℝ≥0∞) • (reversed μ).map (attachBranch .conjugate)) +
      (r : ℝ≥0∞) • (μ.prod μ).map (attachBranch .redraw)

private theorem attachBranch_event (ν : Measure (ℝ × ℝ)) (chosen observed : ClockBranch)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    (ν.map (attachBranch chosen)) ({observed} ×ˢ A) =
      if chosen = observed then ν A else 0 := by
  rw [Measure.map_apply (measurable_attachBranch chosen)
    ((measurableSet_singleton observed).prod hA)]
  have preimage : attachBranch chosen ⁻¹' ({observed} ×ˢ A) =
      if chosen = observed then A else ∅ := by
    ext pair
    change (chosen = observed ∧ pair ∈ A) ↔ pair ∈ (if chosen = observed then A else ∅)
    by_cases same : chosen = observed <;> simp [same]
  rw [preimage]
  split <;> simp

/-- Each labelled slice is its branch probability times the specified law of the pair. -/
theorem labelled_branch_laws (μ : Measure ℝ) (d c r : ℝ≥0)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    labelledClockLaw μ d c r ({ClockBranch.direct} ×ˢ A) = (d : ℝ≥0∞) * shared μ A ∧
    labelledClockLaw μ d c r ({ClockBranch.conjugate} ×ˢ A) = (c : ℝ≥0∞) * reversed μ A ∧
    labelledClockLaw μ d c r ({ClockBranch.redraw} ×ˢ A) = (r : ℝ≥0∞) * μ.prod μ A := by
  simp [labelledClockLaw, Measure.add_apply, Measure.smul_apply, attachBranch_event, hA]

/-- Discarding the label gives the probability measure used by the detector. -/
noncomputable def branchLaw (μ : Measure ℝ) (d c r : ℝ≥0) : Measure (ℝ × ℝ) :=
  (labelledClockLaw μ d c r).map Prod.snd

private theorem branchLaw_components (μ : Measure ℝ) (d c r : ℝ≥0) :
    branchLaw μ d c r =
      ((d : ℝ≥0∞) • shared μ + (c : ℝ≥0∞) • reversed μ) + (r : ℝ≥0∞) • μ.prod μ := by
  unfold branchLaw labelledClockLaw
  simp only [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd (measurable_attachBranch _)]
  simp [Function.comp_def, attachBranch]

theorem labelled_first_draw (μ : Measure ℝ) [IsProbabilityMeasure μ] (d c r : ℝ≥0)
    (A : Set ℝ) (hA : MeasurableSet A) :
    labelledClockLaw μ d c r ({ClockBranch.direct} ×ˢ (A ×ˢ Set.univ)) = (d : ℝ≥0∞) * μ A ∧
    labelledClockLaw μ d c r ({ClockBranch.conjugate} ×ˢ (A ×ˢ Set.univ)) = (c : ℝ≥0∞) * μ A ∧
    labelledClockLaw μ d c r ({ClockBranch.redraw} ×ˢ (A ×ˢ Set.univ)) = (r : ℝ≥0∞) * μ A := by
  have direct : shared μ (A ×ˢ Set.univ) = μ A := by
    rw [shared, Measure.map_apply (by fun_prop) (hA.prod MeasurableSet.univ)]
    congr 1
    ext t
    change (t ∈ A ∧ t ∈ (Set.univ : Set ℝ)) ↔ t ∈ A
    simp
  have reversal : reversed μ (A ×ˢ Set.univ) = μ A := by
    rw [reversed, Measure.map_apply (by fun_prop) (hA.prod MeasurableSet.univ)]
    congr 1
    ext t
    change (t ∈ A ∧ -t ∈ (Set.univ : Set ℝ)) ↔ t ∈ A
    simp
  have redraw : μ.prod μ (A ×ˢ Set.univ) = μ A := by
    simp [Measure.prod_prod]
  simpa [direct, reversal, redraw] using
    labelled_branch_laws μ d c r (A ×ˢ Set.univ) (hA.prod MeasurableSet.univ)

/-- For normalized branch weights the joint law has total probability one. -/
theorem labelled_law_normalized (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d c r : ℝ≥0) (total : d + c + r = 1) :
    IsProbabilityMeasure (labelledClockLaw μ d c r) := by
  have direct : IsProbabilityMeasure (shared μ) := by
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have reversal : IsProbabilityMeasure (reversed μ) := by
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let := direct
  let := reversal
  constructor
  unfold labelledClockLaw
  simp only [Measure.add_apply, MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.map_apply (measurable_attachBranch _), Set.preimage_univ,
    measure_univ, mul_one]
  exact_mod_cast total

theorem branch_characteristic (μ : Measure ℝ) [IsFiniteMeasure μ]
    (d c r : ℝ≥0) (u v : ℝ) :
    ∫ p, phase u v p ∂branchLaw μ d c r =
      (d : ℝ) * charFun μ (u-v) + (c : ℝ) * charFun μ (u+v) +
         (r : ℝ) * (charFun μ u * charFun μ (-v)) := by
  have sharedMap : Measurable (fun t : ℝ => (t,t)) := by fun_prop
  have reversedMap : Measurable (fun t : ℝ => (t,-t)) := by fun_prop
  let : IsFiniteMeasure (shared μ) := Measure.isFiniteMeasure_map μ (fun t => (t,t))
  let : IsFiniteMeasure (reversed μ) := Measure.isFiniteMeasure_map μ (fun t => (t,-t))
  have h₁ : (∫ p, phase u v p ∂shared μ) = charFun μ (u-v) := by
    unfold shared
    rw [integral_map sharedMap.aemeasurable (by unfold phase; fun_prop), charFun_apply_real]
    congr 1
    funext t
    unfold phase
    rw [show u*t - v*t = (u-v)*t by ring, Complex.ofReal_mul]
  have h₂ : (∫ p, phase u v p ∂reversed μ) = charFun μ (u+v) := by
    unfold reversed
    rw [integral_map reversedMap.aemeasurable (by unfold phase; fun_prop), charFun_apply_real]
    congr 1
    funext t
    unfold phase
    rw [show u*t - v*(-t) = (u+v)*t by ring, Complex.ofReal_mul]
  have h₃ : (∫ p, phase u v p ∂μ.prod μ) = charFun μ u * charFun μ (-v) := by
    rw [charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
    congr 1
    funext p
    unfold phase
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hd : Integrable (phase u v) (((d : ℝ≥0∞)) • shared μ) :=
    (phase_integrable _ u v).smul_measure ENNReal.coe_ne_top
  have hc : Integrable (phase u v) (((c : ℝ≥0∞)) • reversed μ) :=
    (phase_integrable _ u v).smul_measure ENNReal.coe_ne_top
  have hr : Integrable (phase u v) (((r : ℝ≥0∞)) • μ.prod μ) :=
    (phase_integrable _ u v).smul_measure ENNReal.coe_ne_top
  rw [branchLaw_components, integral_add_measure (hd.add_measure hc) hr, integral_add_measure hd hc]
  simp [h₁, h₂, h₃, NNReal.smul_def, Complex.real_smul]

theorem branch_quadrature (μ : Measure ℝ) [IsFiniteMeasure μ]
    (d c r : ℝ≥0) (u v contrast : ℝ) (F : ℝ → ℝ)
    (realChar : ∀ t, charFun μ t = (F t : ℂ)) :
    ((contrast : ℂ) * I * ∫ p, phase u v p ∂branchLaw μ d c r).im =
      contrast * ((d : ℝ)*F (u-v) + (c : ℝ)*F (u+v) + (r : ℝ)*F u*F v) := by
  have even (t : ℝ) : F (-t) = F t := by
    have h := charFun_neg (μ := μ) t
    simp only [realChar, Complex.conj_ofReal, Complex.ofReal_inj] at h
    exact h
  rw [branch_characteristic]
  simp only [realChar, even, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  simp [Complex.mul_im, mul_assoc]

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.ClockBranchLaw

