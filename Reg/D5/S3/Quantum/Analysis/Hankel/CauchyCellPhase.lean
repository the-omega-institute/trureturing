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


private abbrev logSignature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def logProfile : Realization logSignature :=
  realize logSignature (fun _ _ b => profile b) (fun e => nomatch e)

private abbrev logArena : Arena where
  signature := logSignature
  Law R := ∀ {a b : ℝ}, 0 < a → a ≤ b →
    |R.readout false () b - R.readout true () a| ≤ 4 * Real.exp (-1) * Real.log (b / a)

private def alteredLogProfile (i : Bool) : Realization logSignature :=
  realize logSignature (fun j _ b => if j = i then 3 else profile b) (fun e => nomatch e)

private theorem alteredLogProfile_rejected (i : Bool) : ¬ logArena.Law (alteredLogProfile i) := by
  intro h
  have htest := h (a := 1) (b := 1) zero_lt_one le_rfl
  have hlt := profile_lt_two (b := 1) zero_lt_one
  cases i <;> norm_num [alteredLogProfile, realize] at htest <;> linarith

def logProfileFamily : Registration logArena (type_of% @profile_log_dist_le) where
  actual := logProfile
  bridge := Iff.rfl
  variation := ⟨@profile_log_dist_le, alteredLogProfile false, alteredLogProfile_rejected false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨alteredLogProfile i, ?_, rfl, alteredLogProfile_rejected i⟩
      intro j hj
      simp [logProfile, alteredLogProfile, realize, hj]
    · intro e
      exact nomatch e
  dependence := fun _ => profile_dependence ()

private def stepProfile : Realization profileSignature :=
  realize profileSignature (fun _ _ b => if 1 < b then 1 else 0) (fun e => nomatch e)

private abbrev continuityArena : Arena where
  signature := profileSignature
  Law R := ∀ {a : ℝ}, 0 < a → ContinuousAt (R.readout () ()) a

private theorem step_rejected_continuity : ¬ continuityArena.Law stepProfile := by
  intro h
  have h₀ : Tendsto (fun b : ℝ => if 1 < b then (1 : ℝ) else 0) (𝓝[>] 1) (𝓝 0) := by
    have hc : Tendsto (stepProfile.readout () ()) (𝓝[>] (1 : ℝ))
        (𝓝 (stepProfile.readout () () 1)) :=
      (h (a := 1) (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [stepProfile, realize] using hc
  have h₁ : Tendsto (fun b : ℝ => if 1 < b then (1 : ℝ) else 0) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (ite_eq_left (show 1 < b from hb)).symm
  exact zero_ne_one (tendsto_nhds_unique h₀ h₁)

def continuousProfileFamily : Registration continuityArena (type_of% @profile_continuousAt) where
  actual := actualProfile
  bridge := Iff.rfl
  variation := ⟨@profile_continuousAt, stepProfile, step_rejected_continuity⟩
  sensitivity := SingleDependentReadout.sensitivity continuityArena.Law
    actualProfile stepProfile step_rejected_continuity
  dependence := profile_dependence


def logAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@profile_log_dist_le) (Realization logSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.profile_log_dist_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase.logProfileFamily
  realizationSource := none
  generated := false
  arena := .source ⟨logArena⟩
  objectArena := .source ⟨logArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source logArena ⟨logProfileFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize logSignature (fun _ _ b => profile b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def continuityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@profile_continuousAt) (Realization profileSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.profile_continuousAt.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase.continuousProfileFamily
  realizationSource := none
  generated := false
  arena := .source ⟨continuityArena⟩
  objectArena := .source ⟨continuityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source continuityArena ⟨continuousProfileFamily⟩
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
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellPhase
