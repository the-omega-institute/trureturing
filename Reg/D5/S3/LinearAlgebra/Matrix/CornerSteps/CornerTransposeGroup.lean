import D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the group of the corner steps and their transposes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.TransvectionGeneration
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.LabelRepresentation
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups

private theorem index_two : (cornerTransposeGroup 2).index = 1 := by
  rw [(cornerTransposeGroup_eq_top_iff 2).2 (Or.inl le_rfl), Subgroup.index_top]

private theorem four_ne_top : cornerTransposeGroup 4 ≠ ⊤ := by
  intro h
  have h1 := (cornerTransposeGroup_eq_top_iff 4).1 h
  revert h1
  decide

private theorem not_odd_zero : ¬ Odd Nat.zero := by decide

private theorem odd_succ (n : ℕ) : ¬ Odd n ↔ Odd n.succ := Nat.odd_add_one.symm

/-- Parity is decided by recursion. -/
private def decOdd (n : ℕ) : Decidable (Odd n) :=
  Nat.rec (.isFalse not_odd_zero)
    (fun n d => @decidable_of_iff _ _ (odd_succ n) (@instDecidableNot _ d)) n

namespace Preimage

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => Equiv.Perm (Fin (n + 2)) →* SL(n, ZMod 2))
    (fun n => Subgroup SL(n, ℤ))

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    x.range.comap (reduction 2)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (he : Even n), cornerTransposeGroup n = ρ.readout () n (labelRep he)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : (⊤ : Subgroup SL(2, ℤ)) = ⊥ := by
    rw [← (cornerTransposeGroup_eq_top_iff 2).2 (Or.inl le_rfl)]
    exact h (n := 2) even_two
  have h2 := Subgroup.mem_bot.1 (show cornerStep (0 : Fin 2) ∈ (⊥ : Subgroup SL(2, ℤ)) from
    h1 ▸ Subgroup.mem_top _)
  exact absurd h2 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, labelRep even_two, 1, ?_⟩
  change (labelRep even_two).range.comap (reduction 2) ≠
    (1 : Equiv.Perm (Fin (2 + 2)) →* SL(2, ZMod 2)).range.comap (reduction 2)
  rw [← cornerTransposeGroup_eq_comap even_two,
    (cornerTransposeGroup_eq_top_iff 2).2 (Or.inl le_rfl)]
  intro h
  obtain ⟨σ, hσ⟩ := (h ▸ Subgroup.mem_top _ : cornerStep (0 : Fin 2) ∈
    (1 : Equiv.Perm (Fin (2 + 2)) →* SL(2, ZMod 2)).range.comap (reduction 2))
  exact absurd hσ.symm (by change reduction 2 (cornerStep (0 : Fin 2)) ≠ 1; decide)

def source : Registration arena (type_of% @cornerTransposeGroup_eq_comap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cornerTransposeGroup_eq_comap, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cornerTransposeGroup_eq_comap) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup.cornerTransposeGroup_eq_comap.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup.Preimage.source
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
    x.range.comap (reduction 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Preimage

namespace WholeGroup

private abbrev sig : Signature :=
  signature (Unit)
    (fun _ => ℕ)
    (fun _ => Bool)

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    @decide (Odd x) (decOdd x)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ n : ℕ, cornerTransposeGroup n = ⊤ ↔ n ≤ 2 ∨ ρ.readout () () n = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact absurd ((h 3).1 ((cornerTransposeGroup_eq_top_iff 3).2 (Or.inr (by decide))))
    (fun h1 => h1.elim (by decide) Bool.false_ne_true)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have h1 : Odd 0 := @of_decide_eq_true _ (decOdd 0)
    (h.trans (@decide_eq_true _ (decOdd 1) odd_one))
  exact absurd h1 (by decide)

private theorem bridge :
    (type_of% @cornerTransposeGroup_eq_top_iff) ↔ arena.Law actual :=
  forall_congr' fun n => iff_congr Iff.rfl
    (or_congr Iff.rfl (@decide_eq_true_iff _ (decOdd n)).symm)

def source : Registration arena (type_of% @cornerTransposeGroup_eq_top_iff) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.1 @cornerTransposeGroup_eq_top_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cornerTransposeGroup_eq_top_iff) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup.cornerTransposeGroup_eq_top_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup.WholeGroup.source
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
    @decide (Odd x) (decOdd x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WholeGroup

namespace Index

private abbrev sig : Signature :=
  signature (Unit)
    (fun _ => ℕ)
    (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    (cornerTransposeGroup x).index) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ =>
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (_ : 4 ≤ n) (_ : Even n),
      ρ.readout () () n * (n + 2).factorial = Nat.card SL(n, ZMod 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := h (n := 4) le_rfl (by decide)
  have h0 : rejected.readout () () 4 = 0 := rfl
  rw [h0, zero_mul] at h1
  exact Nat.card_pos.ne h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 2, 4, ?_⟩
  change (cornerTransposeGroup 2).index ≠ (cornerTransposeGroup 4).index
  rw [index_two]
  exact fun h => four_ne_top (Subgroup.index_eq_one.1 h.symm)

def source : Registration arena (type_of% @index_cornerTransposeGroup) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@index_cornerTransposeGroup, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@index_cornerTransposeGroup) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup.index_cornerTransposeGroup.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup.Index.source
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
    (cornerTransposeGroup x).index) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Index

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerTransposeGroup
