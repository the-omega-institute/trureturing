import D5.S3.FiniteGroups.Cyclic.StrippedExactOrder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of the list of primes in the statement on the exact order. -/

compile_only_with_mathlib

namespace Reg.D5.S3.FiniteGroups.Cyclic.StrippedExactOrder

open _root_.D5.S3.FiniteGroups.Cyclic.StrippedExactOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega (MonoidOps)
open Omega.Arithmetic (IsPrime Dvd)
open Omega.ExactOrder (orderBy)

universe u

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => List Nat) (fun _ => List Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every list is read as the list with the single entry `2`. -/
private def constant : Realization sig :=
  realize sig (fun _ _ _ => [2]) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), [], [2], fun h : ([] : List Nat) = [2] => absurd h (by decide)⟩

/-- The monoid with one element. -/
private abbrev trivialMonoid : MonoidOps PUnit.{u + 1} Eq := ⟨⟨⟩, fun _ _ => ⟨⟩⟩

private theorem trivialLaws : trivialMonoid.{u}.Laws :=
  ⟨fun _ => rfl, fun h => h.symm, fun h g => h.trans g, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

namespace StrippedExponent

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {A : Type u} {relation : A → A → Prop} {G : MonoidOps A relation}
      (_ : G.Laws) {isOne : A → Bool} (_ : ∀ a, isOne a = true ↔ G.eqv a G.one) (x : A)
      (factors : List Nat) {m : Nat} (_ : Nat.lt Nat.zero m) (_ : G.eqv (G.pow x m) G.one)
      (_ : ∀ p, IsPrime p → Dvd p m → List.Mem p (R.readout () () factors)),
      let order := orderBy G isOne x factors m
      Nat.lt Nat.zero order ∧ Dvd order m ∧ G.eqv (G.pow x order) G.one ∧
        ∀ k, G.eqv (G.pow x k) G.one ↔ Dvd order k

private theorem rejected_law : ¬ arena.{u}.Law constant := by
  intro h
  have order := (h (G := trivialMonoid) trivialLaws (isOne := fun _ => true)
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) ⟨⟩ [] (m := 2) Nat.zero_lt_two rfl
    (fun p prime ⟨k, hk⟩ => by
      have le : p ≤ 2 := Nat.le_of_dvd (by decide) ⟨k, hk⟩
      have one : 1 < p := prime.1
      have : p = 2 := by omega
      rw [this]
      exact .head _)).2.2.2 1
  obtain ⟨k, hk⟩ := order.1 rfl
  have : 1 = 2 * k := hk
  omega

def source : Registration arena.{u} (type_of% @stripped_exponent_is_order.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stripped_exponent_is_order, constant, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual constant rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stripped_exponent_is_order.{u}) (Realization sig) Unit Unit where
  unitName := .str ``stripped_exponent_is_order "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.Cyclic.StrippedExactOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "body", "body", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StrippedExponent

end

end Reg.D5.S3.FiniteGroups.Cyclic.StrippedExactOrder
