import D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion (common_density_iff mapsFuture)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open scoped BigOperators
open Matrix

universe u

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ density => density) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ {I : Type u} [Fintype I] (density : ℝ)
      (difference : Matrix I I ℝ) (_hsymm : difference.IsSymm),
      (∃ first second : Matrix I I ℝ,
        first.IsSymm ∧ second.IsSymm ∧ mapsFuture density first ∧
        mapsFuture density second ∧ first - second = difference) ↔
      0 ≤ obs.readout () () density ∧ ∀ velocity : I → ℝ,
        (∑ i, (difference *ᵥ velocity) i ^ 2) ≤ (2 * density) ^ 2 * ∑ i, velocity i ^ 2

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  have symmetric : (0 : Matrix (PUnit.{u + 1}) (PUnit.{u + 1}) ℝ).IsSymm := by
    simp [Matrix.IsSymm]
  have modified := enforce (-1) 0 symmetric
  have erasedFits :
      0 ≤ erased.readout () () (-1) ∧ ∀ velocity : PUnit.{u + 1} → ℝ,
        (∑ i, ((0 : Matrix (PUnit.{u + 1}) (PUnit.{u + 1}) ℝ) *ᵥ velocity) i ^ 2) ≤
          (2 * (-1 : ℝ)) ^ 2 * ∑ i, velocity i ^ 2 := by
    refine ⟨by simp [erased, realize], fun velocity => ?_⟩
    simp only [Matrix.zero_mulVec, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg (velocity i))
  have impossible := ((common_density_iff (-1) 0 symmetric).mp (modified.mpr erasedFits)).1
  norm_num at impossible

def family : Registration arena.{u} (type_of% (@common_density_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@common_density_iff.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    norm_num [actual, realize]

def densityRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@common_density_iff.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion.common_density_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ density => density) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.DominantStressCompletion
