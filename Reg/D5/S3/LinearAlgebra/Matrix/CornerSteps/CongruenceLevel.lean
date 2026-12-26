import D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the congruence level and the images of the group of the corner steps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups

private theorem bot_ne_top_two : (⊥ : Subgroup SL(2, ZMod 2)) ≠ ⊤ := by
  intro h
  have h1 := Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top (reduction 2 (cornerStep (0 : Fin 2))))
  revert h1
  decide

namespace Level

private abbrev sig : Signature :=
  signature (ℕ)
    (fun _ => ℤ)
    (fun n => Subgroup SL(n, ℤ))

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    congruenceSubgroup x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ (n : ℕ) (d : ℤ),
      ρ.readout () n d ≤ cornerGroup n ↔ n ≤ 2 ∨ 2 * ((n : ℤ) - 1) ∣ d

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (h 3 1).1 bot_le
  revert h1
  decide

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨3, 0, 1, ?_⟩
  change (congruenceSubgroup 0 : Subgroup SL(3, ℤ)) ≠ congruenceSubgroup 1
  intro h
  have h0 := (congruenceSubgroup_le_cornerGroup_iff 3 0).2 (Or.inr (dvd_zero _))
  rw [h] at h0
  have h1 := (congruenceSubgroup_le_cornerGroup_iff 3 1).1 h0
  revert h1
  decide

def source : Registration arena (type_of% @congruenceSubgroup_le_cornerGroup_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@congruenceSubgroup_le_cornerGroup_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@congruenceSubgroup_le_cornerGroup_iff) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel.congruenceSubgroup_le_cornerGroup_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel.Level.source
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
    congruenceSubgroup x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Level

namespace ReductionImage

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun p => Subgroup SL(p.1, ℤ))
    (fun p => Subgroup SL(p.1, ZMod p.2))

private def actual : Realization sig :=
  realize sig (fun _ p x =>
    x.map (reduction p.2)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ n q : ℕ,
      (ρ.readout () ⟨n, q⟩ (cornerGroup n) = ⊤ ↔ n ≤ 2 ∨ q.Coprime (2 * (n - 1))) ∧
        (q ≠ 0 → (Submonoid.closure (Set.range (cornerStep (n := n)))).map (reduction q) =
          ((cornerGroup n).map (reduction q)).toSubmonoid)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact bot_ne_top_two ((h 2 2).1.2 (Or.inl le_rfl))

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨2, 2⟩, ⊥, cornerGroup 2, ?_⟩
  change (⊥ : Subgroup SL(2, ℤ)).map (reduction 2) ≠ (cornerGroup 2).map (reduction 2)
  rw [Subgroup.map_bot, (map_reduction_cornerGroup 2 2).1.2 (Or.inl le_rfl)]
  exact bot_ne_top_two

def source : Registration arena (type_of% @map_reduction_cornerGroup) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@map_reduction_cornerGroup, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@map_reduction_cornerGroup) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel.map_reduction_cornerGroup.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel.ReductionImage.source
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
    x.map (reduction p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReductionImage

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
