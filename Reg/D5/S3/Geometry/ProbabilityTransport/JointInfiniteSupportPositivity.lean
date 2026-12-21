import D5.S3.Geometry.ProbabilityTransport.JointInfiniteSupportPositivity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic.NormNum

/-! A negative comparison budget cannot admit a positivity-violating perturbation. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointInfiniteSupportPositivity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory ProbabilityTheory Set
open _root_.CostTransport.JointInfiniteSupportPositivity

noncomputable section

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ ρ => ρ) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (Q : Measure ℝ) [IsFiniteMeasure Q] (h : ℝ → ℝ)
    (_hh : Integrable h Q) (_hNonneg : ∀ᵐ w ∂Q, 0 ≤ h w)
    (_hInfinite : Q.support.Infinite) {ρ : ℝ} (_hρ : 0 < ρ),
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
      (∫ w, |u w| ∂Q) ≤ O.readout () () ρ ∧ ¬ (∀ᵐ w ∂Q, 0 ≤ h w+u w)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let p : unitInterval := ⟨1/2, by norm_num⟩
  let f (n : ℕ) : ℝ := (n : ℝ) + 1
  let Q := (geometricMeasure p).map f
  let : IsFiniteMeasure Q := (geometricMeasure p).isFiniteMeasure_map f
  have hp₀ : p ≠ 0 := by
    intro e
    have he := congrArg Subtype.val e
    norm_num [p] at he
  have hp₁ : p ≠ 1 := by
    intro e
    have he := congrArg Subtype.val e
    norm_num [p] at he
  have hf : Measurable f := measurable_of_countable f
  have hfInj : Function.Injective f := by
    intro i j hij
    exact_mod_cast add_right_cancel (show (i : ℝ) + 1 = (j : ℝ) + 1 from hij)
  have hAtom (n : ℕ) : 0 < Q {f n} := by
    change 0 < ((geometricMeasure p).map f) {f n}
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    have hpre : f ⁻¹' {f n} = {n} := by
      ext k
      simp [hfInj.eq_iff]
    rw [hpre, geometricMeasure_singleton hp₀, ENNReal.ofReal_pos]
    exact geometricMeasure_pos hp₀ hp₁ n
  have hSub : range f ⊆ Q.support := by
    rintro _ ⟨n, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact (hAtom n).trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  obtain ⟨u, _, _, _, _, cost, _⟩ :=
    law Q (fun _ => 1) (integrable_const _) (ae_of_all _ fun _ => zero_le_one)
      ((infinite_range_of_injective hfInj).mono hSub) (ρ := 1) zero_lt_one
  have nonneg : 0 ≤ ∫ w, |u w| ∂Q := integral_nonneg (fun w => abs_nonneg (u w))
  have bad : (0 : ℝ) ≤ -1 := nonneg.trans cost
  norm_num at bad

def family : Registration arena (type_of% @exists_negativity_of_infinite_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_negativity_of_infinite_support, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_negativity_of_infinite_support) (Realization RadiusSignature) Unit Unit where
  unitName :=
    `CostTransport.JointInfiniteSupportPositivity.exists_negativity_of_infinite_support.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointInfiniteSupportPositivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RadiusSignature (fun _ _ ρ => ρ) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointInfiniteSupportPositivity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointInfiniteSupportPositivity
