import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source observations for the fiber cardinality formulas and overlap restriction law. -/

namespace Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators
open private smallestPattern from D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev overlapSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

def overlapActual : Realization overlapSignature :=
  realize overlapSignature (fun _ p m => overlapMultiplicity p.1 p.2 m) (fun e => nomatch e)

private def overlapZero : Realization overlapSignature :=
  realize overlapSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev overlapArena : Arena where
  signature := overlapSignature
  Law R := ∀ {n j : ℕ} (hjn : j ≤ n) (ρ : Equiv.Perm (Fin j)),
    Nat.card (CommonPatternFiber hjn ρ) =
      ∑ m ∈ admissibleOverlaps ρ, R.readout () ⟨n, j⟩ m

private theorem overlapZero_fails : ¬ overlapArena.Law overlapZero := by
  intro law
  let ρ := Equiv.refl (Fin 0)
  have hset : admissibleOverlaps ρ = {0} := by
    ext m
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      exact Nat.eq_zero_of_le_zero (mem_admissibleOverlaps.mp hm).choose
    · rintro rfl
      exact self_mem_admissibleOverlaps ρ
  have h := law (n := 0) (j := 0) le_rfl ρ
  rw [card_commonPatternFiber, hset] at h
  simp [overlapZero, realize, overlapMultiplicity] at h

def overlapFamily : Registration overlapArena (type_of% @card_commonPatternFiber) where
  actual := overlapActual
  bridge := Iff.rfl
  variation := ⟨@card_commonPatternFiber, overlapZero, overlapZero_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ overlapZero_fails
  dependence := by
    intro i
    refine ⟨⟨3, 1⟩, 0, 1, ?_⟩
    change overlapMultiplicity 3 1 0 ≠ overlapMultiplicity 3 1 1
    decide

def overlapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@card_commonPatternFiber) (Realization overlapSignature) Unit Unit where
  unitName :=
    Lean.Name.str
      `D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps.card_commonPatternFiber
      "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers.overlapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨overlapArena⟩
  objectArena := .source ⟨overlapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source overlapArena ⟨overlapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize overlapSignature (fun _ p m => overlapMultiplicity p.1 p.2 m)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u v

abbrev fiberSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ α : Type u, Σ β : Type v, α → β)
    (fun p => p.2.1) (fun _ => ℕ)

def fiberActual : Realization fiberSignature.{u,v} :=
  realize fiberSignature (fun _ p b => Nat.card {a : p.1 // p.2.2 a = b}) (fun e => nomatch e)

private def fiberZero : Realization fiberSignature.{u,v} :=
  realize fiberSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev fiberArena : Arena where
  signature := fiberSignature.{u,v}
  Law R := ∀ {α : Type u} {β : Type v} [Finite α] [Fintype β] (f : α → β),
    Nat.card α = ∑ b : β, R.readout () ⟨α, β, f⟩ b

private theorem fiberZero_fails : ¬ fiberArena.{u,v}.Law fiberZero := by
  intro law
  let f : ULift.{u} Unit → ULift.{v} Bool := fun _ => ⟨true⟩
  have h := law f
  simp [fiberZero, realize] at h

private theorem fiberActual_depends : ObservationalDependence fiberSignature.{u,v} fiberActual := by
  intro i
  let f : ULift.{u} Unit → ULift.{v} Bool := fun _ => ⟨true⟩
  refine ⟨⟨_, _, f⟩, ⟨true⟩, ⟨false⟩, ?_⟩
  let a : ULift.{u} Unit := ⟨()⟩
  have : Nonempty {a // f a = ⟨true⟩} := ⟨⟨a, rfl⟩⟩
  have : IsEmpty {a // f a = ⟨false⟩} := ⟨fun x => by
    have h := congrArg ULift.down x.property
    exact Bool.noConfusion h⟩
  change Nat.card {a // f a = ⟨true⟩} ≠ Nat.card {a // f a = ⟨false⟩}
  simp

def fiberFamily : Registration fiberArena.{u,v} (type_of% @card_eq_sum_card_fibers.{u,v}) where
  actual := fiberActual
  bridge := Iff.rfl
  variation := ⟨@card_eq_sum_card_fibers, fiberZero, fiberZero_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fiberZero_fails
  dependence := fiberActual_depends

def fiberRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@card_eq_sum_card_fibers.{u,v}) (Realization fiberSignature.{u,v}) Unit Unit where
  unitName :=
    Lean.Name.str
      `D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps.card_eq_sum_card_fibers
      "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers.fiberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fiberArena.{u,v}⟩
  objectArena := .source ⟨fiberArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fiberArena.{u,v} ⟨fiberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fiberSignature.{u,v} (fun _ p b => Nat.card {a : p.1 // p.2.2 a = b})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev truncationSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ n : ℕ, Equiv.Perm (Fin n))
    (fun _ => ℕ) (fun _ => Finset ℕ)

def truncationActual : Realization truncationSignature :=
  realize truncationSignature (fun _ p j => admissibleOverlaps p.2 ∩ Finset.Iic j)
    (fun e => nomatch e)

private def truncationEmpty : Realization truncationSignature :=
  realize truncationSignature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev truncationArena : Arena where
  signature := truncationSignature
  Law R := ∀ {n j : ℕ} (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin j))
    (hjn : j ≤ n) (_hPrefix : prefixPattern π hjn = ρ)
    (_hSmallest : smallestPattern π hjn = ρ),
      R.readout () ⟨n, π⟩ j = admissibleOverlaps ρ

private theorem truncationEmpty_fails : ¬ truncationArena.Law truncationEmpty := by
  intro law
  let π := Equiv.refl (Fin 0)
  have h := law π π le_rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  change ∅ = admissibleOverlaps π at h
  exact Finset.notMem_empty 0 (h ▸ self_mem_admissibleOverlaps π)

def truncationFamily :
    Registration truncationArena (type_of% @admissibleOverlaps_common_pattern) where
  actual := truncationActual
  bridge := Iff.rfl
  variation := ⟨@admissibleOverlaps_common_pattern, truncationEmpty, truncationEmpty_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ truncationEmpty_fails
  dependence := by
    intro i
    let π := Equiv.refl (Fin 1)
    refine ⟨⟨1, π⟩, 0, 1, ?_⟩
    change admissibleOverlaps π ∩ Finset.Iic 0 ≠ admissibleOverlaps π ∩ Finset.Iic 1
    intro h
    have h₁ : 1 ∈ admissibleOverlaps π ∩ Finset.Iic 1 :=
      Finset.mem_inter.mpr ⟨self_mem_admissibleOverlaps π, Finset.mem_Iic.mpr le_rfl⟩
    have h₀ := Finset.mem_Iic.mp (Finset.mem_inter.mp (h.symm ▸ h₁)).2
    exact Nat.not_succ_le_zero 0 h₀

def truncationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@admissibleOverlaps_common_pattern) (Realization truncationSignature) Unit Unit where
  unitName :=
    Lean.Name.str
      (Lean.Name.str `D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
        "admissibleOverlaps_common_pattern")
      "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers.truncationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨truncationArena⟩
  objectArena := .source ⟨truncationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source truncationArena ⟨truncationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize truncationSignature
    (fun _ p j => admissibleOverlaps p.2 ∩ Finset.Iic j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekOverlapFibers
