import D5.S3.Quantum.AURICOmega.RetainedChildReadout.FourLabelWitness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.FourLabelWitness

open _root_.D5.S3.Quantum.AURICOmega.RetainedChildReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev State := Matrix (Fin 4) (Fin 4) ℝ
private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => State) (fun _ => Fin 4 → Fin 4 → ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ Y i j => Y i j ^ 2 / trace (Y*Y)) (fun e => nomatch e)
private noncomputable def erased : Realization signature :=
  realize signature (fun _ _ _ => fourTable) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ Y : State, Y.PosSemidef →
    (∀ i j, r.readout () () Y i j = fourTable i j) → False

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro claim
  exact claim 0 Matrix.PosSemidef.zero (fun _ _ => rfl)

private theorem distinguishes_states : actual.readout () () 0 ≠ actual.readout () () 1 := by
  intro eq
  have h := congrFun (congrFun eq 0) 0
  change (0:ℝ)^2 / trace ((0:State)*0) =
    (1:State) 0 0 ^ 2 / trace ((1:State)*1) at h
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at h

noncomputable def source : Registration arena (type_of% (@real_four_label_obstruction)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨real_four_label_obstruction, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := by
    rintro ⟨⟩
    exact ⟨(),0,1,distinguishes_states⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_four_label_obstruction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.FourLabelWitness.real_four_label_obstruction.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.FourLabelWitness.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ Y i j => Y i j^2 / trace (Y*Y)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.FourLabelWitness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.FourLabelWitness
