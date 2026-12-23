import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : Slot, Slot) (fun _ => Frame) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨c, i, j⟩ frame => retain c frame i j) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (c : ℝ) (i j : Slot) (frame : Frame),
    r.readout () ⟨c, i, j⟩ frame = if i=j then frame i i else c*frame i j

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have impossible := h 0 (0,0) (0,0) 1
  simp only [ite_true] at impossible
  change (0 : ℝ) = (1 : Frame) (0,0) (0,0) at impossible
  norm_num at impossible

private theorem zero_one_readouts_differ :
    retain 0 (0 : Frame) (0,0) (0,0) ≠ retain 0 (1 : Frame) (0,0) (0,0) := by
  rw [retain_entries, retain_entries]
  norm_num

noncomputable def source : Registration arena (type_of% @retain_entries) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨retain_entries, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨0, (0,0), (0,0)⟩, 0, 1, zero_one_readouts_differ⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retain_entries) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant.retain_entries.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨c, i, j⟩ frame => retain c frame i j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
