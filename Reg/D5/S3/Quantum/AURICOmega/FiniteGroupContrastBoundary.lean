import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary

/-! The squared rational contrast is the readout in the boundary equation. -/

namespace Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary
  (finite_group_contrast_boundary_iff)
open Omega.Geometry.FiniteGroupContrast (Realizable)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d ^ 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ d => d ^ 2 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t d : ℚ,
    (R.readout () () d = 1 - t ∧ Realizable t d) ↔
    (t = 0 ∧ (d = -1 ∨ d = 1)) ∨
    (t = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨ (t = 1 ∧ d = 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hboundary := ((h 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))).1
  change (0 : ℚ) ^ 2 + 1 = 1 - 1 at hboundary
  norm_num at hboundary

def family : Registration arena (type_of% @finite_group_contrast_boundary_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_group_contrast_boundary_iff, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change (0 : ℚ) ^ 2 ≠ 1 ^ 2; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_group_contrast_boundary_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.FiniteGroupContrastBoundary
