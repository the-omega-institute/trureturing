import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
import Reg.Support.SingleDependentReadout

/-! The phase-averaged trace norm depends on the cell width. -/

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.Reg.Support Filter Set LeanInformationAudit
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev profileSignature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actualProfile : Realization profileSignature :=
  realize profileSignature (fun _ _ b => profile b) (fun e => nomatch e)

private def constantProfile (c : ℝ) : Realization profileSignature :=
  realize profileSignature (fun _ _ _ => c) (fun e => nomatch e)

private theorem profile_dependence : ObservationalDependence profileSignature actualProfile := by
  intro role
  cases role
  have h := profile_tendsto_two.eventually (lt_mem_nhds (profile_lt_two (b := 1) zero_lt_one))
  obtain ⟨b, hb⟩ := h.exists
  exact ⟨(), 1, b, ne_of_lt hb⟩

private abbrev positiveArena : Arena where
  signature := profileSignature
  Law R := ∀ {b : ℝ}, 0 < b → 0 < R.readout () () b

private theorem constant_zero_rejected_positive : ¬ positiveArena.Law (constantProfile 0) := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (h (b := 1) zero_lt_one)

def positiveFamily : Registration positiveArena (type_of% @profile_pos) where
  actual := actualProfile
  bridge := Iff.rfl
  variation := ⟨@profile_pos, constantProfile 0, constant_zero_rejected_positive⟩
  sensitivity := SingleDependentReadout.sensitivity positiveArena.Law
    actualProfile (constantProfile 0) constant_zero_rejected_positive
  dependence := profile_dependence

def positiveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@profile_pos) (Realization profileSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.profile_pos.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase.positiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨positiveArena⟩
  objectArena := .source ⟨positiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source positiveArena ⟨positiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature (fun _ _ b => profile b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev upperArena : Arena where
  signature := profileSignature
  Law R := ∀ {b : ℝ}, 0 < b → R.readout () () b < 2

private theorem constant_two_rejected_upper : ¬ upperArena.Law (constantProfile 2) := by
  intro h
  exact (lt_irrefl (2 : ℝ)) (h (b := 1) zero_lt_one)

def upperFamily : Registration upperArena (type_of% @profile_lt_two) where
  actual := actualProfile
  bridge := Iff.rfl
  variation := ⟨@profile_lt_two, constantProfile 2, constant_two_rejected_upper⟩
  sensitivity := SingleDependentReadout.sensitivity upperArena.Law
    actualProfile (constantProfile 2) constant_two_rejected_upper
  dependence := profile_dependence

def upperAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@profile_lt_two) (Realization profileSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.profile_lt_two.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase.upperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upperArena⟩
  objectArena := .source ⟨upperArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source upperArena ⟨upperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature (fun _ _ b => profile b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev limitArena : Arena where
  signature := profileSignature
  Law R := Tendsto (R.readout () ()) (𝓝[>] (0 : ℝ)) (𝓝 (2 : ℝ))

private theorem constant_zero_rejected_limit : ¬ limitArena.Law (constantProfile 0) := by
  intro h
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  exact (by norm_num : (0 : ℝ) ≠ 2) (tendsto_nhds_unique hz h)

def limitFamily : Registration limitArena (type_of% @profile_tendsto_two) where
  actual := actualProfile
  bridge := Iff.rfl
  variation := ⟨@profile_tendsto_two, constantProfile 0, constant_zero_rejected_limit⟩
  sensitivity := SingleDependentReadout.sensitivity limitArena.Law
    actualProfile (constantProfile 0) constant_zero_rejected_limit
  dependence := profile_dependence

def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@profile_tendsto_two) (Realization profileSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.profile_tendsto_two.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize profileSignature (fun _ _ b => profile b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
