import D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source registration for the normalized determinant remainder of three emitters. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole
open LeanInformationAudit Filter
open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ y => determinant y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def determinantLaw (R : Realization signature) : Prop :=
  (∀ y : ℝ, y ≠ 0 → |y| ≤ 1 →
      |R.readout () () y / y ^ 4 - 20 / 441| ≤ (5 / 24) * y ^ 2) ∧
    Tendsto (fun y => determinant y / y ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (20 / 441)) ∧
    Tendsto (fun y => minRate y / y ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (20 / 1323))

private abbrev arena : Arena := ⟨signature, determinantLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bound := law.1 (1 / 10) (by norm_num) (by norm_num)
  have erasedValue : erased.readout () () (1 / 10 : ℝ) = 0 := rfl
  rw [erasedValue] at bound
  norm_num at bound

def source : Registration arena (type_of% min_rate_quartic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨min_rate_quartic, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 1 / 100, 1 / 10, ?_⟩
    change determinant (1 / 100) ≠ determinant (1 / 10)
    have small := (abs_le.mp (min_rate_quartic.1 (1 / 100) (by norm_num) (by norm_num))).2
    have large := (abs_le.mp (min_rate_quartic.1 (1 / 10) (by norm_num) (by norm_num))).1
    norm_num at small large
    intro equal
    rw [equal] at small
    linarith only [small, large]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    min_rate_quartic (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole.min_rate_quartic.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => determinant y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.ThreeEmitterQuadrupole
