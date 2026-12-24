import D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch
open Filter LeanInformationAudit
open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ × ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ energy => positiveRestBranch energy) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => (0, 0)) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : ℝ → ℝ → ℝ × ℝ := R.readout () ()
    ∀ energy momentum : ℝ, {z | RadiationPair energy momentum z} =
      if |momentum| < energy then {readout energy momentum} else ∅

private theorem erased_fails : ¬ arena.Law erased := by
  classical
  intro law
  have h := law 1 0
  change {z | RadiationPair 1 0 z} =
    (if |(0 : ℝ)| < 1 then ({(0, 0)} : Set (ℝ × ℝ)) else ∅) at h
  have hc : |(0 : ℝ)| < 1 := by norm_num
  rw [ite_eq_left hc] at h
  have hm : ((1, 0) : ℝ × ℝ) ∈ {z | RadiationPair 1 0 z} := by
    change RadiationPair 1 0 (1, 0)
    norm_num [RadiationPair]
  rw [h] at hm
  norm_num at hm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  intro hs
  have hf : (positiveRestBranch 1 0).1 = (positiveRestBranch 2 0).1 :=
    congrArg (fun g : ℝ → ℝ × ℝ => (g 0).1) hs
  have h1 : Real.sqrt ((1 : ℝ) ^ 2 - 3 * 0 ^ 2 / 4) = 1 := by norm_num
  have h2 : Real.sqrt ((2 : ℝ) ^ 2 - 3 * 0 ^ 2 / 4) = 2 := by
    rw [show (2 : ℝ) ^ 2 - 3 * 0 ^ 2 / 4 = (2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  change ((1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 - 3 * 0 ^ 2 / 4)) / 2 =
    ((2 : ℝ) + Real.sqrt ((2 : ℝ) ^ 2 - 3 * 0 ^ 2 / 4)) / 2 at hf
  rw [h1, h2] at hf
  norm_num at hf

def source : Registration arena (type_of% @radiation_pressure_branch) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radiation_pressure_branch, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radiation_pressure_branch) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch.radiation_pressure_branch.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ energy => positiveRestBranch energy) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch
