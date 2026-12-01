import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.DDVV.GaussianDDVV

/-! Dependent Gaussian integral readouts of the ensemble quotient theorems. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.DDVV.HermitianCommutatorCount
open _root_.D5.S3.Geometry.DDVV.GaussianDDVV

namespace Reg.D5.S3.Geometry.DDVV.GaussianDDVV

set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev signature (beta : ℕ) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => EuclideanSpace ℝ (Fin p.2 × UnitIndex (Fin p.1) (Fin beta)) → ℝ)
    (fun _ => ℝ)

def actual (beta : ℕ) : Realization (signature beta) :=
  realize (signature beta) (fun _ p f => integral (gaussianCoordinates _) f) (fun e => nomatch e)

def rejected (beta : ℕ) : Realization (signature beta) :=
  realize (signature beta) (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence (beta : ℕ) : ObservationalDependence (signature beta) (actual beta) := by
  intro i
  refine ⟨⟨1, 1⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (∫ _ : EuclideanSpace ℝ _, (0 : ℝ) ∂gaussianCoordinates _) ≠
    (∫ _ : EuclideanSpace ℝ _, (1 : ℝ) ∂gaussianCoordinates _)
  simp [gaussianCoordinates]

namespace GOE

abbrev arena : Arena where
  signature := signature 1
  Law R := ∀ (n m : ℕ) [NeZero n] [NeZero m] (σ : ℝ) (_hσ : 0 < σ),
    R.readout () ⟨n, m⟩ (fun z => ddvv (sample realBasis (σ • z))) =
      let d : ℝ := n + n.choose 2
      (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2))

private theorem rejected_law : ¬ arena.Law (rejected 1) := by
  intro h
  have h₂ := h 2 2 1 (by norm_num)
  norm_num [rejected, realize, Nat.choose] at h₂

def family : Registration arena (type_of% @goe_expectation) where
  actual := actual 1
  bridge := Iff.rfl
  variation := ⟨@goe_expectation, rejected 1, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    (actual 1) (rejected 1) rejected_law
  dependence := dependence 1

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@goe_expectation) (Realization (signature 1)) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVV.GOE.unit
  realizationName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVV.GOE.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 1) (fun _ p f => integral (gaussianCoordinates _) f)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.DDVV.GaussianDDVV
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GOE

namespace GUE

abbrev arena : Arena where
  signature := signature 2
  Law R := ∀ (n m : ℕ) [NeZero n] [NeZero m] (σ : ℝ) (_hσ : 0 < σ),
    R.readout () ⟨n, m⟩ (fun z => ddvv (sample complexBasis (σ • z))) =
      let d : ℝ := n + 2 * n.choose 2
      2 * (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2))

private theorem rejected_law : ¬ arena.Law (rejected 2) := by
  intro h
  have h₂ := h 2 2 1 (by norm_num)
  norm_num [rejected, realize, Nat.choose] at h₂

def family : Registration arena (type_of% @gue_expectation) where
  actual := actual 2
  bridge := Iff.rfl
  variation := ⟨@gue_expectation, rejected 2, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    (actual 2) (rejected 2) rejected_law
  dependence := dependence 2

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@gue_expectation) (Realization (signature 2)) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVV.GUE.unit
  realizationName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVV.GUE.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 2) (fun _ p f => integral (gaussianCoordinates _) f)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.DDVV.GaussianDDVV
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GUE

namespace GSE

abbrev arena : Arena where
  signature := signature 4
  Law R := ∀ (n m : ℕ) [NeZero n] [NeZero m] (σ : ℝ) (_hσ : 0 < σ),
    R.readout () ⟨n, m⟩ (fun z => ddvv (sample quaternionBasis (σ • z))) =
      let d : ℝ := n + 4 * n.choose 2
      4 * (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2))

private theorem rejected_law : ¬ arena.Law (rejected 4) := by
  intro h
  have h₂ := h 2 2 1 (by norm_num)
  norm_num [rejected, realize, Nat.choose] at h₂

def family : Registration arena (type_of% @gse_expectation) where
  actual := actual 4
  bridge := Iff.rfl
  variation := ⟨@gse_expectation, rejected 4, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    (actual 4) (rejected 4) rejected_law
  dependence := dependence 4

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@gse_expectation) (Realization (signature 4)) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVV.GSE.unit
  realizationName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVV.GSE.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature 4) (fun _ p f => integral (gaussianCoordinates _) f)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.DDVV.GaussianDDVV
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GSE

end Reg.D5.S3.Geometry.DDVV.GaussianDDVV
