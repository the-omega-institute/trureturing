import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder
import Reg.Support.DependentFamily

/-! Inversion and the powers of the unit rotation give the source readouts. -/

namespace Reg.D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open BarberRuskuc LeanInformationAudit

noncomputable section

namespace RotationPower

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := DihedralGroup 0
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature :=
  realize signature (fun _ _ n => (DihedralGroup.r 1 : DihedralGroup 0) ^ n)
    (fun e => nomatch e)

abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 0 < n → R.readout () () n ≠ 1

private theorem rejected_law : ¬ arena.Law rejected :=
  fun h => h 1 Nat.one_pos rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 0, ?_⟩
  simpa only [actual, realize, pow_zero] using
    infinite_dihedral_rotation_pow_ne_one 1 Nat.one_pos

def evidence : Registration arena (type_of% infinite_dihedral_rotation_pow_ne_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨infinite_dihedral_rotation_pow_ne_one, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@infinite_dihedral_rotation_pow_ne_one) (Realization signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder.Power.__information_unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder.RotationPower.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => (DihedralGroup.r 1 : DihedralGroup 0) ^ n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end RotationPower

namespace ConjugateInverse

universe u

abbrev signature : Signature where
  Params := Σ G : Type u, Group G
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature :=
  realize signature (fun _ p a => @Inv.inv p.1 p.2.toInv a) (fun e => nomatch e)

abbrev rejected : Realization signature :=
  realize signature (fun _ _ a => a) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [group : Group G],
    (∀ a : G, ∃ c : G, c * a * c⁻¹ = R.readout () ⟨G, group⟩ a) → IsDSC G

abbrev Integers := ULift.{u} (Multiplicative ℤ)

private theorem rejected_law : ¬ (arena.{u}).Law rejected := by
  intro h
  have hdsc := h (G := Integers.{u}) (fun a => ⟨1, by simp [rejected, realize]⟩)
  let R : Integers.{u} → Integers.{u} → Prop := fun a b =>
    a.down.toAdd ≤ b.down.toAdd
  have he := hdsc R (fun _ => le_rfl) (fun {_ _ _ _} h₁ h₂ => add_le_add h₁ h₂)
  have h01 : R (ULift.up (Multiplicative.ofAdd 0)) (ULift.up (Multiplicative.ofAdd 1)) :=
    Int.le_of_lt Int.one_pos
  have h10 := he.symm h01
  exact (by decide : ¬ (1 : ℤ) ≤ 0) h10

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Integers.{u}, inferInstance⟩, ULift.up (Multiplicative.ofAdd 0),
    ULift.up (Multiplicative.ofAdd 1), ?_⟩
  intro h
  exact (by decide : (0 : ℤ) ≠ -1) (congrArg (fun x : Integers.{u} => x.down.toAdd) h)

def evidence : Registration arena (type_of% @isDSC_of_conjugate_to_inverse.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨isDSC_of_conjugate_to_inverse, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{u+1,0,1,0,0,0,u+1,u,0,u,0,0}
    (@isDSC_of_conjugate_to_inverse.{u}) (Realization signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder.Inv.__information_unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder.ConjugateInverse.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p a => @Inv.inv p.1 p.2.toInv a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "domain", "body", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end ConjugateInverse

end

end Reg.D5.S3.FiniteGroups.Dihedral.DscInfiniteOrder
