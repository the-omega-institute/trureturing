import D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryDynamics
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryDynamics

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open Filter Topology Finset MeasureTheory
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.UniformGateLaw (GateStream coMovingRows gateLaw)
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory

noncomputable section

private def pole : Row → ℝ := fun i => if i = 0 then 1 else 0

private theorem pole_ne_zero : pole ≠ 0 := by
  intro h
  have e := congrFun h 0
  norm_num [pole] at e

private theorem pole_ball : radiusSq (populations pole) ≤ 1 := by
  norm_num [radiusSq, populations, pole, Fin.sum_univ_three]

namespace Purity

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.trace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (v : Row → ℝ) (_ : v ≠ 0) (_ : radiusSq (populations v) ≤ 1),
    ∀ᵐ gates ∂gateLaw, ∀ f : QubitFamily,
      let ρ := fixedFrameOrbit gates (density f v)
      let P := fun t => r.readout () () (ρ t * ρ t)
      (∀ t, (ρ t).trace = 1) ∧ liminf P atTop = 1/4 ∧ limsup P atTop = 1/2 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, P k) / n) atTop (𝓝 (1/4))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨gates, hg⟩ := (h pole pole_ne_zero pole_ball).exists
  have e := (hg (.row 0)).2.2.1
  norm_num [erased, realize, Filter.limsup_const] at e

def family : Registration arena (type_of% @critical_fixedFrame_trace_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@critical_fixedFrame_trace_purity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize, Matrix.trace_one]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@critical_fixedFrame_trace_purity) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory.critical_fixedFrame_trace_purity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryDynamics.Purity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryDynamics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "body", "value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Purity

namespace Orbit

private abbrev signature : Signature :=
  SingleDependentReadout.signature ((Σ _ : GateStream, ℕ)) (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ p M => transport p.1 p.2 M) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (gates : GateStream) (M : Mat) (t : ℕ), fixedFrameOrbit gates M t =
    r.readout () ⟨gates,t⟩ (matrixOrbit (coMovingRows (Equiv.refl Row) gates) M t)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := h (fun _ => 0) 1 0
  exact one_ne_zero (α := Mat) he

def family : Registration arena (type_of% @fixedFrameOrbit_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixedFrameOrbit_eq, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨⟨fun _ => 0, 0⟩, 0, 1, zero_ne_one⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@fixedFrameOrbit_eq) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory.fixedFrameOrbit_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryDynamics.Orbit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p M => transport p.1 p.2 M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryDynamics
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orbit

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryDynamics
