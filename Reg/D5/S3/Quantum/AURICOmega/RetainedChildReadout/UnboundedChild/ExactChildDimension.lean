import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ExactChildDimension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ExactChildDimension

open _root_.D5.S3.Quantum.AURICOmega.RetainedChildReadout
open _root_.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ → Prop)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ h k =>
    DensityAttainable (H := Fin h) (fun a b => (rationalTable k a b : ℝ))) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ¬ ∃ h : ℕ, ∀ k : ℕ, r.readout () () h k

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro claim
  exact claim ⟨0, fun _ => True.intro⟩

private theorem budgets_change_reading : actual.readout () () 0 ≠ actual.readout () () 1 := by
  intro eq
  have same := congrFun eq 0
  have h : DensityAttainable (H := Fin 1) (fun a b => (rationalTable 0 a b : ℝ)) :=
    (exact_child_dimension 0 1).2 (by decide)
  have impossible : actual.readout () () 0 0 := Eq.mpr same h
  exact (by decide : ¬ 0+1 ≤ 0) ((exact_child_dimension 0 0).1 impossible)

noncomputable def source : Registration arena (type_of% (@no_uniform_child_dimension)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨no_uniform_child_dimension, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, budgets_change_reading⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@no_uniform_child_dimension) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.no_uniform_child_dimension.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ExactChildDimension.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h k =>
    DensityAttainable (H := Fin h) (fun a b => (rationalTable k a b : ℝ))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ExactChildDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ExactChildDimension
