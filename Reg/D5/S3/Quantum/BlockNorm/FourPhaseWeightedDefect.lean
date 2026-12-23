import D5.S3.Quantum.BlockNorm.FourPhaseWeightedDefect
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source readout for the exact weighted four-phase defect. -/

open Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Reg.D5.S3.Quantum.BlockNorm.FourPhaseWeightedDefect

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.D5.S3.Quantum.BlockNorm.FourPhaseWeightedDefect (weighted_defect_of_four_phases)

set_option autoImplicit false
noncomputable section

universe u

private abbrev Square (n : Type u) := Matrix n n ℂ

private abbrev Params :=
  (n : Type u) × (_ : Fintype n) × (_ : DecidableEq n) ×
  (_ : Square n) × Square n

private abbrev state : Params.{u} → Type u
  | ⟨n, _⟩ => Square n

private abbrev sig := signature Params.{u} state state

private def defect : (p : Params.{u}) → state p → state p
  | ⟨n, finite, decEq, C, W⟩, E =>
    letI : Fintype n := finite
    letI : DecidableEq n := decEq
    let B := Cᴴ * W
    let D := 1 - Cᴴ * C - Wᴴ * W
    D - (B * E⁻¹ * Bᴴ + Bᴴ * E⁻¹ * B)

private def actual : Realization sig.{u} :=
  realize sig (fun _ => defect) (fun e => nomatch e)

private def negative : (p : Params.{u}) → state p → state p
  | ⟨n, _, decEq, _, _⟩, _ =>
    letI : DecidableEq n := decEq
    (-1 : Square n)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ => negative) (fun e => nomatch e)

private def law (R : Realization sig.{u}) : Prop :=
  ∀ {n : Type u} [finite : Fintype n] [decEq : DecidableEq n] (C W E : Square n)
    (_ : E.PosDef) (_ : (E - (1 - Cᴴ * C - Wᴴ * W)).PosSemidef)
    (_ : ‖C + W‖ ≤ 1) (_ : ‖C - W‖ ≤ 1)
    (_ : ‖C + Complex.I • W‖ ≤ 1) (_ : ‖C - Complex.I • W‖ ≤ 1),
    (R.readout () ⟨n, finite, decEq, C, W⟩ E).PosSemidef

private abbrev arena : Arena where
  signature := sig.{u}
  Law := law

private abbrev Site := ULift.{u} Unit

private theorem rejectedFails : ¬ arena.{u}.Law rejected := by
  intro h
  have hbad := h (n := Site.{u}) 0 0 1 PosDef.one (by simp [PosSemidef.zero])
    (by simp) (by simp) (by simp) (by simp)
  change (-1 : Square Site.{u}).PosSemidef at hbad
  have hdiag := hbad.diag_nonneg (i := ⟨()⟩)
  have hre := Complex.nonneg_iff.mp hdiag
  norm_num [Matrix.neg_apply] at hre

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Site.{u}, inferInstance, inferInstance, 1, 1⟩, 0, 1, ?_⟩
  change defect ⟨Site.{u}, inferInstance, inferInstance, 1, 1⟩ 0 ≠
    defect ⟨Site.{u}, inferInstance, inferInstance, 1, 1⟩ 1
  intro h
  have hentry := congrArg (fun M : Square Site.{u} => M ⟨()⟩ ⟨()⟩) h
  have hre := congrArg Complex.re hentry
  norm_num [defect, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.ofNat_apply] at hre

/-- The law is definitionally the original weighted-defect theorem. -/
def typedEvidence : Registration arena.{u}
    (type_of% (@weighted_defect_of_four_phases.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_defect_of_four_phases.{u}, rejected, rejectedFails⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedFails
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_defect_of_four_phases.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``typedEvidence "unit"
  realizationName := ``typedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨typedEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ => defect) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.BlockNorm.FourPhaseWeightedDefect
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.BlockNorm.FourPhaseWeightedDefect
