import D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => curvatureRatio r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ r₀ t₀ : ℝ, 0 < r₀ → 0 < t₀ →
    let sample : ℝ → ℝ → ℝ := R.readout () ()
    let maximum := max (4 / r₀) (1 / t₀)
    (∀ x y z : ℤ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      let r := horizontal r₀ x y
      let t := vertical t₀ z
      sample r t ≤ maximum ∧ (0 < r → 0 < t → sample r t < maximum)) ∧
    (sample (horizontal r₀ 1 0) (vertical t₀ 0) = maximum ∨
      sample (horizontal r₀ 0 0) (vertical t₀ 1) = maximum)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have attain := (law 1 1 (by norm_num) (by norm_num)).2
  change (0 : ℝ) = max (4 / 1) (1 / 1) ∨ (0 : ℝ) = max (4 / 1) (1 / 1) at attain
  norm_num at attain

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  intro same
  have h : curvatureRatio 1 0 = curvatureRatio 2 0 := congrFun same 0
  norm_num [curvatureRatio, angularWeight] at h

def source : Registration arena (type_of% @sharp_lattice_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_lattice_bound, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_lattice_bound) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity.sharp_lattice_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => curvatureRatio r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.CurvedLatticeCoercivity
