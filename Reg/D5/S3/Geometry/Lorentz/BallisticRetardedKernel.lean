import D5.S3.Geometry.Lorentz.BallisticRetardedKernel
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.BallisticRetardedKernel
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.BallisticRetardedKernel

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ projection => projection) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def radiusLaw (R : Realization signature) : Prop :=
  ∀ (subluminal projection distanceSq radius : ℝ)
    (_hspeed : 0 < subluminal) (_hdistance : 0 < distanceSq),
    (0 < radius ∧ subluminal * radius ^ 2 - 2 * projection * radius = distanceSq) ↔
    radius = (projection + Real.sqrt (projection ^ 2 + subluminal * distanceSq)) / subluminal ∧
      subluminal * radius - R.readout () () projection =
        Real.sqrt (projection ^ 2 + subluminal * distanceSq)

private abbrev arena : Arena := ⟨signature, radiusLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have result := (law 1 1 3 3 (by norm_num) (by norm_num)).mp (by norm_num)
  have impossible := result.2
  change 1 * (3 : ℝ) - 0 = Real.sqrt (1 ^ 2 + 1 * 3) at impossible
  have root : Real.sqrt ((1 : ℝ) ^ 2 + 1 * 3) = 2 := by
    rw [show (1 : ℝ) ^ 2 + 1 * 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [root] at impossible
  norm_num at impossible

def source : Registration arena (type_of% retarded_radius_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨retarded_radius_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    retarded_radius_iff (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.BallisticRetardedKernel.retarded_radius_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.BallisticRetardedKernel.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ projection => projection) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.BallisticRetardedKernel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.BallisticRetardedKernel
