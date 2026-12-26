import D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
import D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the stabiliser theorem and the permutation action of the corner steps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups

private theorem exists_notMem : ∃ g : SL(3, ℤ), g ∉ cornerGroup 3 := by
  by_contra h
  have h1 := (congruenceSubgroup_le_cornerGroup_iff 3 1).1
    fun g _ => not_not.1 fun hg => h ⟨g, hg⟩
  revert h1
  decide

namespace Stabiliser

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => SL(n, ℤ))
    (fun n => Set (Fin n → ZMod (2 * (n - 1))))

private def actual : Realization sig :=
  realize sig (fun _ p x =>
    (fun v => (reduction (2 * (p - 1)) x).1 *ᵥ v) '' Set.range (target p)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (g : SL(n, ℤ)), g ∈ cornerGroup n ↔
      ρ.readout () n g = Set.range (target n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (Set.range_nonempty (target 3)).ne_empty ((h (n := 3) 1).1 (one_mem _)).symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  obtain ⟨g, hg⟩ := exists_notMem
  exact ⟨3, 1, g, fun h => hg ((mem_cornerGroup_iff g).2
    (h.symm.trans ((mem_cornerGroup_iff 1).1 (one_mem _))))⟩

def source : Registration arena (type_of% @mem_cornerGroup_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_cornerGroup_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_cornerGroup_iff) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer.mem_cornerGroup_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer.Stabiliser.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x =>
    (fun v => (reduction (2 * (p - 1)) x).1 *ᵥ v) '' Set.range (target p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Stabiliser

namespace PermutationAction

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => Fin n)
    (fun n => Equiv.Perm (Fin (n + 1)))

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    Equiv.swap 0 x.succ) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (_ : 2 ≤ n), ∃ π : cornerGroup n →* Equiv.Perm (Fin (n + 1)),
      Function.Surjective π ∧
      (∀ k, π ⟨cornerStep k, Subgroup.subset_closure ⟨k, rfl⟩⟩ = ρ.readout () n k) ∧
      (∀ (g : cornerGroup n) i,
        (reduction (2 * (n - 1)) g.1).1 *ᵥ target n i = target n (π g i)) ∧
      π.ker.map (cornerGroup n).subtype = cornerGroup n ⊓ congruenceSubgroup (2 : ℤ) ∧
      ∀ g : SL(n, ℤ), g ∈ cornerGroup n ⊓ congruenceSubgroup (2 : ℤ) ↔
        g ∈ congruenceSubgroup (2 : ℤ) ∧ (reduction (2 * (n - 1)) g).1 *ᵥ 1 = 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨π, -, h1, h2, -⟩ := h (n := 2) le_rfl
  have h3 := h2 ⟨cornerStep 0, Subgroup.subset_closure ⟨0, rfl⟩⟩ 0
  rw [h1] at h3
  have h4 := congrFun h3 0
  revert h4
  decide

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, 0, 1, ?_⟩
  change Equiv.swap (0 : Fin 3) (Fin.succ 0) ≠ Equiv.swap 0 (Fin.succ 1)
  decide

def source : Registration arena (type_of% @exists_permutation_action) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_permutation_action, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_permutation_action) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer.exists_permutation_action.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer.PermutationAction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x =>
    Equiv.swap 0 x.succ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "fn", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PermutationAction

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerStabilizer
