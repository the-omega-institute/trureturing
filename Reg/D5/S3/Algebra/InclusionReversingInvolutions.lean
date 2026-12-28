import D5.S3.Algebra.InclusionReversingInvolutions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.FiniteRings.TwoElementRing
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the shape of an operator on subsets and of the operator. The rejected families
are refuted by the complement on the subsets of a type with one point. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Algebra.InclusionReversingInvolutions

open _root_.D5.S3.Algebra.InclusionReversingInvolutions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.DeMorgan (HasShape Involutive NoSingletonToCompl SameSet)
open Omega.FiniteCount (HasNumbering IsTest IsTournament Selects)
open Reg.Support.FiniteRings.TwoElementRing (Point point_numbering)

noncomputable section

universe u

private abbrev complement : (Point.{u} → Bool) → Point.{u} → Bool := Omega.DeMorgan.compl

private theorem complement_antitone : Omega.DeMorgan.Antitone complement.{u} := fun S T h x e => by
  cases hS : S x
  · exact congrArg Bool.not hS
  · exact absurd ((congrArg Bool.not (h x hS)).symm.trans e) (by decide)

private theorem complement_involutive : Involutive complement.{u} := fun S x => by
  show (!(!S x)) = S x
  exact Bool.not_not _

namespace Shape

private abbrev sig : Signature :=
  signature (Type u) (fun X => (X → Bool) → X → Bool) (fun X => (X → X) → Prop)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ k => HasShape k) (fun e => nomatch e)

/-- No map of the points describes an operator. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {X : Type u} {n : Nat} (_ : HasNumbering (@Eq X) n) (k : (X → Bool) → X → Bool),
    Omega.DeMorgan.Antitone k ∧ Involutive k ↔
      ∃ s : X → X, (∀ x, s (s x) = x) ∧ R.readout () X k s ∧
        ∀ t : X → X, HasShape k t → ∀ x, t x = s x

private theorem rejected_law : ¬ arena.{u}.Law rejected := fun h =>
  let ⟨_, _, impossible, _⟩ := (h point_numbering complement).1
    ⟨complement_antitone, complement_involutive⟩
  impossible

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨Point, complement, id, fun h =>
    have shape : HasShape (id : (Point.{u} → Bool) → Point → Bool) id :=
      (congrFun h id).mp (fun _ _ => rfl)
    have e : true = false := shape (fun _ => true) ⟨⟩
    Bool.noConfusion e⟩

def source : Registration arena.{u} (type_of% @shape_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shape_iff.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shape_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``shape_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ _ k => HasShape k)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.InclusionReversingInvolutions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Shape

namespace Fixed

private abbrev sig : Signature :=
  signature (Σ X : Type u, (X → Bool) → X → Bool) (fun p => p.1 → Bool)
    (fun p => p.1 → Bool)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p S => p.2 S) (fun e => nomatch e)

/-- The operator changes no subset. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ S => S) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {X : Type u} {k : (X → Bool) → X → Bool} {n : Nat} (_ : HasNumbering (@Eq X) n)
      (_ : Omega.DeMorgan.Antitone k) (_ : Involutive k),
    (∃ S, SameSet (R.readout () ⟨X, k⟩ S) S) ↔ NoSingletonToCompl k

private theorem rejected_law : ¬ arena.{u}.Law rejected := fun h =>
  (h point_numbering complement_antitone complement_involutive).1
    ⟨fun _ => true, fun _ => rfl⟩ ⟨⟩ (fun _ => true) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    (fun _ => rfl)

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨⟨Point, complement⟩, fun _ => true, fun _ => false, fun h =>
    have e : false = true := congrFun h ⟨⟩
    Bool.noConfusion e⟩

def source : Registration arena.{u} (type_of% @fixed_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_iff.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``fixed_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p S => p.2 S)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.InclusionReversingInvolutions
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "fn",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fixed

namespace SelectedShape

private abbrev sig : Signature :=
  signature (Type u) (fun X => (X → Bool) → X → Bool) (fun X => (X → X) → Prop)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ k => HasShape k) (fun e => nomatch e)

/-- No map of the points describes an operator. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {X : Type u} {test less : X → X → Bool} (_ : IsTest (@Eq X) test)
      (_ : IsTournament less) (_ : Selects X X),
    (∀ k : (X → Bool) → X → Bool, Omega.DeMorgan.Antitone k ∧ Involutive k ↔
        ∃ s : X → X, (∀ x, s (s x) = x) ∧ R.readout () X k s ∧
          ∀ t : X → X, HasShape k t → ∀ x, t x = s x) ∧
      ∀ k : (X → Bool) → X → Bool, Omega.DeMorgan.Antitone k → Involutive k →
        ((∃ S, SameSet (k S) S) ↔ NoSingletonToCompl k)

private theorem rejected_law : ¬ arena.{u}.Law rejected := fun h =>
  let ⟨_, _, impossible, _⟩ := ((h (X := Point) (test := fun _ _ => true)
    (less := fun _ _ => true) (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    (fun _ _ different => (different rfl).elim)
    (fun r entry => ⟨fun _ => ⟨⟩, fun _ => by
      cases e : r ⟨⟩ ⟨⟩
      · exact (entry ⟨⟩ (fun _ => e)).elim
      · rfl⟩)).1 complement).1 ⟨complement_antitone, complement_involutive⟩
  impossible

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨Point, complement, id, fun h =>
    have shape : HasShape (id : (Point.{u} → Bool) → Point → Bool) id :=
      (congrFun h id).mp (fun _ _ => rfl)
    have e : true = false := shape (fun _ => true) ⟨⟩
    Bool.noConfusion e⟩

def source : Registration arena.{u} (type_of% @shape_and_fixed_iff_of_selection.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shape_and_fixed_iff_of_selection.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shape_and_fixed_iff_of_selection.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``shape_and_fixed_iff_of_selection "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ _ k => HasShape k)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.InclusionReversingInvolutions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "arg",
        "body", "arg", "fn", "arg", "fn"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SelectedShape

end

end Reg.D5.S3.Algebra.InclusionReversingInvolutions
