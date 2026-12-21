import D5.S3.Geometry.ProbabilityTransport.JointAtomlessPositivity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-! A negative comparison budget cannot admit a positivity-violating perturbation. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointAtomlessPositivity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open _root_.CostTransport.JointAtomlessPositivity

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
    {x y z ρ : ℝ} (_hx : x ∈ Q.support) (_hy : y ∈ Q.support) (_hz : z ∈ Q.support)
    (_hxy : x < y) (_hyz : y < z) (_hNull : Q {y} = 0) (_hρ : 0 < ρ),
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
      (∫ w, |u w| ∂Q) ≤ O.readout () () ρ ∧ ¬ (∀ᵐ w ∂Q, 0 ≤ h w+u w)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := volume.restrict (Icc 1 3)
  let : IsFiniteMeasure Q := by unfold Q; infer_instance
  let : NullSingletonClass Q := by unfold Q; infer_instance
  have hSite (w : ℝ) (hw : w ∈ Ioo (1 : ℝ) 3) : w ∈ Q.support := by
    apply (volume : Measure ℝ).interior_inter_support
    exact ⟨by rwa [interior_Icc], by rw [Measure.support_eq_univ]; trivial⟩
  obtain ⟨u, _, _, _, _, cost, _⟩ :=
    law Q (fun _ => 1) (integrable_const _) (ae_of_all _ fun _ => zero_le_one)
      (hSite (5 / 4) (by norm_num [mem_Ioo])) (hSite 2 (by norm_num [mem_Ioo]))
      (hSite (11 / 4) (by norm_num [mem_Ioo])) (by norm_num) (by norm_num)
      (measure_singleton 2) (ρ := 1) zero_lt_one
  have nonneg : 0 ≤ ∫ w, |u w| ∂Q := integral_nonneg (fun w => abs_nonneg (u w))
  have bad : (0 : ℝ) ≤ -1 := nonneg.trans cost
  norm_num at bad

def family : Registration arena (type_of% @exists_negativity_of_null_middle) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_negativity_of_null_middle, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_negativity_of_null_middle) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointAtomlessPositivity.exists_negativity_of_null_middle.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointAtomlessPositivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointAtomlessPositivity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointAtomlessPositivity
