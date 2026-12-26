import D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the representation of the permutations of the labels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups

namespace CentreRelation

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => Fin n)
    (fun n => Matrix (Fin n) (Fin n) ℤ)

private def actual : Realization sig :=
  realize sig (fun _ p x =>
    centreStep p ℤ * (cornerStep x).1) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (k : Fin n),
      ρ.readout () n k = (cornerStep k).1ᵀ * centreStep n ℤ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (centreStep_mul_cornerStep (n := 2) 0).trans (h (n := 2) 0).symm
  change centreStep 2 ℤ * (cornerStep 0).1 = 0 at h1
  revert h1
  decide

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, 0, 1, ?_⟩
  have h : centreStep 2 ℤ * (cornerStep 0).1 ≠ centreStep 2 ℤ * (cornerStep 1).1 := by
    decide
  exact h

def source : Registration arena (type_of% @centreStep_mul_cornerStep) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centreStep_mul_cornerStep, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centreStep_mul_cornerStep) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.centreStep_mul_cornerStep.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.CentreRelation.source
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
    centreStep p ℤ * (cornerStep x).1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CentreRelation

namespace Transpositions

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => Fin n)
    (fun n => SL(n, ZMod 2))

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    reduction 2 (cornerStep x)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (he : Even n),
      (∀ k, labelRep he (Equiv.swap 0 (coordLabel k)) = ρ.readout () n k) ∧
        (∀ k, labelRep he (Equiv.swap (coordLabel k) (inftyLabel n)) =
          reduction 2 (cornerStep k).transpose) ∧
        (labelRep he (Equiv.swap 0 (inftyLabel n))).1 = centreStep n (ZMod 2) ∧
        ∀ i j, (labelRep he (Equiv.swap (coordLabel i) (coordLabel j))).1 =
          (Equiv.swap i j).permMatrix (ZMod 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := ((labelRep_swap (n := 2) even_two).1 0).symm.trans ((h (n := 2) even_two).1 0)
  change reduction 2 (cornerStep (0 : Fin 2)) = 1 at h1
  revert h1
  decide

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, 0, 1, ?_⟩
  change reduction 2 (cornerStep (0 : Fin 2)) ≠ reduction 2 (cornerStep 1)
  decide

def source : Registration arena (type_of% @labelRep_swap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@labelRep_swap, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@labelRep_swap) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.labelRep_swap.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.Transpositions.source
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
    reduction 2 (cornerStep x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transpositions

namespace InvariantForm

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => Matrix (Fin n) (Fin n) (ZMod 2))
    (fun n => Matrix (Fin n) (Fin n) (ZMod 2))

private def actual : Realization sig :=
  realize sig (fun _ p x =>
    xᵀ * centreStep p (ZMod 2)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (he : Even n),
      (∀ x : Fin n → ZMod 2, x ⬝ᵥ centreStep n (ZMod 2) *ᵥ x = 0) ∧
        (centreStep n (ZMod 2)).det = 1 ∧
        ∀ σ, ρ.readout () n (labelRep he σ).1 * (labelRep he σ).1 =
          centreStep n (ZMod 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (h (n := 2) even_two).2.2 1
  change (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * _ = _ at h1
  rw [zero_mul] at h1
  revert h1
  decide

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, 0, 1, ?_⟩
  change (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ * centreStep 2 (ZMod 2) ≠
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ * centreStep 2 (ZMod 2)
  decide

def source : Registration arena (type_of% @labelRep_form) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@labelRep_form, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@labelRep_form) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.labelRep_form.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.InvariantForm.source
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
    xᵀ * centreStep p (ZMod 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InvariantForm

namespace Image

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => Equiv.Perm (Fin (n + 2)) →* SL(n, ZMod 2))
    (fun n => Subgroup SL(n, ZMod 2))

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    x.range) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (he : Even n),
      (Function.Injective (labelRep he) ↔ 4 ≤ n) ∧ (ρ.readout () n (labelRep he) = ⊤ ↔ n ≤ 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact absurd ((h (n := 4) (by decide)).2.1 rfl) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, labelRep even_two, 1, ?_⟩
  change (labelRep even_two).range ≠ (1 : Equiv.Perm (Fin (2 + 2)) →* SL(2, ZMod 2)).range
  rw [(labelRep_injective_iff_and_range_eq_top_iff even_two).2.2 le_rfl]
  intro h
  obtain ⟨_, hσ⟩ := (h ▸ Subgroup.mem_top _ : reduction 2 (cornerStep (0 : Fin 2)) ∈
    (1 : Equiv.Perm (Fin (2 + 2)) →* SL(2, ZMod 2)).range)
  exact absurd hσ.symm (by change reduction 2 (cornerStep (0 : Fin 2)) ≠ 1; decide)

def source : Registration arena (type_of% @labelRep_injective_iff_and_range_eq_top_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@labelRep_injective_iff_and_range_eq_top_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@labelRep_injective_iff_and_range_eq_top_iff) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.labelRep_injective_iff_and_range_eq_top_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation.Image.source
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
    x.range) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Image

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
