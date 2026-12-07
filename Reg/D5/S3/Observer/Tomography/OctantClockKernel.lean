import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Tomography.OctantClockKernel

namespace Reg.D5.S3.Observer.Tomography.OctantClockKernel

open LeanInformationAudit
open _root_.D5.S3.Observer.Tomography.OctantClockKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (signature sensitivity)

abbrev sig := signature ℝ (fun _ => Coefficients) (fun _ => ℝ)

/-- The first additional axis clock reports its squared-rate difference. -/
noncomputable def actual : Realization sig :=
  realize sig (fun _ s c => rate c s 0 0) (fun e => nomatch e)

/-- A failed first-axis clock always reports agreement. -/
noncomputable def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law r := ∀ (c : Coefficients) (s : ℝ) (_ : s ≠ 0),
    (octantDark c s ↔ traceFreeDiagonal c) ∧
    (octantDark c s ∧ r.readout () s c = 0 ∧ rate c 0 s 0 = 0 ↔
      traceFreeDiagonal c ∧ c.xx = 0 ∧ c.yy = 0 ∧ c.zz = 0)

private noncomputable def hidden : Coefficients := ⟨0, 0, 0, 0, 1, 0, -1, 0, 0, 0⟩
private noncomputable def zero : Coefficients := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem erased_law : ¬ arena.Law erased := by
  intro law
  have ht : traceFreeDiagonal hidden := by norm_num [traceFreeDiagonal, hidden]
  have hd := (octant_clock_kernel_and_two_axis_recovery hidden 1 one_ne_zero).1.mpr ht
  have hx := ((law hidden 1 one_ne_zero).2.mp
    ⟨hd, by rfl, by norm_num [hidden, rate]⟩).2.1
  exact one_ne_zero hx

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨1, hidden, zero, ?_⟩
  change rate hidden 1 0 0 ≠ rate zero 1 0 0
  norm_num [rate, hidden, zero]

noncomputable def source_registration :
    Registration arena (type_of% @octant_clock_kernel_and_two_axis_recovery) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨octant_clock_kernel_and_two_axis_recovery, erased, erased_law⟩
  sensitivity := sensitivity _ actual erased erased_law
  dependence := dependence

noncomputable def octant_clock_kernel_and_two_axis_recovery_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@octant_clock_kernel_and_two_axis_recovery) (Realization sig) Type Unit where
  unitName := `D5.S3.Observer.Tomography.OctantClockKernel.octant_clock_kernel_and_two_axis_recovery.__information_unit
  realizationName := `Reg.D5.S3.Observer.Tomography.OctantClockKernel.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Tomography.OctantClockKernel
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Tomography.OctantClockKernel
