import Reg.D5.S3.Geometry.DDVV.GaussianDDVV
import D5.S3.Geometry.DDVV.GaussianDDVVComplexRepresentation

noncomputable section
open MeasureTheory ProbabilityTheory
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.DDVV.HermitianCommutatorCount
open _root_.D5.S3.Geometry.DDVV.GaussianDDVV
open _root_.D5.S3.Geometry.DDVV.GaussianDDVVComplexRepresentation
open _root_.Reg.D5.S3.Geometry.DDVV.GaussianDDVV

namespace Reg.D5.S3.Geometry.DDVV.GaussianDDVVComplexRepresentation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GSEComplex

abbrev arena : Arena where
  signature := signature 4
  Law R := ∀ (n m : ℕ) [NeZero n] [NeZero m] (σ : ℝ) (_hσ : 0 < σ),
    R.readout () ⟨n, m⟩ (fun z => ddvv (fun r => complexRepresentation (sample quaternionBasis (σ • z) r))) =
      let d : ℝ := n + 4 * n.choose 2
      2 * (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2))

private theorem rejected_law : ¬ arena.Law (rejected 4) := by
  intro h
  have h₂ := h 2 2 1 (by norm_num)
  norm_num [rejected, realize, Nat.choose] at h₂

def family : Registration arena (type_of% @gse_complex_expectation) where
  actual := actual 4
  bridge := Iff.rfl
  variation := ⟨@gse_complex_expectation, rejected 4, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    (actual 4) (rejected 4) rejected_law
  dependence := dependence 4

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@gse_complex_expectation) (Realization (signature 4)) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVVComplexRepresentation.GSEComplex.unit
  realizationName := `Reg.D5.S3.Geometry.DDVV.GaussianDDVVComplexRepresentation.GSEComplex.family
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
    owner := `D5.S3.Geometry.DDVV.GaussianDDVVComplexRepresentation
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

end GSEComplex

end Reg.D5.S3.Geometry.DDVV.GaussianDDVVComplexRepresentation
