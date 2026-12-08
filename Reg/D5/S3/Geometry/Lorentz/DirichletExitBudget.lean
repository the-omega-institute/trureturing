import D5.S3.Geometry.Lorentz.DirichletExitBudget
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source-intensity registration for the finite Dirichlet profile. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.DirichletExitBudget
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.DirichletExitBudget

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ intensity => intensity) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def profileLaw (R : Realization signature) : Prop :=
  ∀ (N : ℕ) (source : ℝ) (f : ℕ → ℝ),
    (f 0 = 0 ∧ f (N + 1) = 0 ∧
      ∀ k < N, 2 * f (k + 1) - f k - f (k + 2) = 2 * source) ↔
    ∀ k ≤ N + 1, f k = R.readout () () source * (k : ℝ) * ((N : ℝ) + 1 - (k : ℝ))

private abbrev arena : Arena := ⟨signature, profileLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let peak : ℕ → ℝ := fun k => if k = 1 then 1 else 0
  have balance : peak 0 = 0 ∧ peak (1 + 1) = 0 ∧
      ∀ k < 1, 2 * peak (k + 1) - peak k - peak (k + 2) = 2 * 1 := by
    refine ⟨by norm_num [peak], by norm_num [peak], ?_⟩
    intro k hk
    have hk₀ : k = 0 := by omega
    subst k
    norm_num [peak]
  have value := (law 1 1 peak).mp balance 1 (by decide)
  have zeroReadout : erased.readout () () (1 : ℝ) = 0 := rfl
  rw [zeroReadout] at value
  norm_num [peak] at value

def source : Registration arena (type_of% exit_profile_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exit_profile_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exit_profile_iff (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.DirichletExitBudget.exit_profile_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.DirichletExitBudget.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ intensity => intensity) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.DirichletExitBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.DirichletExitBudget
