import D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the machine of a sequence and of the items of a machine. The statement on a
later start and chosen indices is not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts

open _root_.D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.Machine
open Omega.Arithmetic (limbCount limbDigit)

noncomputable section

universe u v w x y

/-- A type with two elements in every universe. -/
private abbrev Bit : Type u := ULift.{u} Bool

private abbrev low : Bit.{u} := ⟨false⟩

private abbrev high : Bit.{u} := ⟨true⟩

/-- The machine with one state that emits `a` at every index. -/
private abbrev steady {O : Type u} (a : O) : Machine O PUnit.{v + 1} :=
  ⟨PUnit.unit, fun s => (a, some s)⟩

private theorem steady_readout {O : Type u} (a : O) (k : Nat) :
    (steady.{u, v} a).readout k = some a :=
  congrArg (Option.map fun _ => a) (show (steady.{u, v} a).state k = some PUnit.unit from
    Nat.rec rfl (fun _ ih => congrArg (steady.{u, v} a).advance ih) k)

/-- The machine that emits one item and stops. -/
private abbrev single {O : Type u} (a : O) : Machine O PUnit.{v + 1} :=
  ⟨PUnit.unit, fun _ => (a, none)⟩

private abbrev sigSequence : Signature :=
  signature (Type u) (fun p => Nat → p) (fun p => Machine p Nat)

private def actualSequence : Realization sigSequence.{u} :=
  realize sigSequence (fun _ _ f => ofStream f) (fun e => nomatch e)

/-- Every sequence is replaced by the constant sequence of its first item. -/
private def rejectedSequence : Realization sigSequence.{u} :=
  realize sigSequence (fun _ _ f => ofStream fun _ => f 0) (fun e => nomatch e)

private theorem dependenceSequence : ObservationalDependence sigSequence.{u} actualSequence := by
  intro ⟨⟩
  exact ⟨Bit, fun _ => low, fun _ => high, fun h =>
    nomatch congrArg (fun M : Machine Bit.{u} Nat => M.output 0) h⟩

private abbrev sigReadout : Signature :=
  signature (Σ O : Type u, Σ S : Type v, Machine O S) (fun _ => Nat) (fun p => Option p.1)

private def actualReadout : Realization sigReadout.{u, v} :=
  realize sigReadout (fun _ q k => q.2.2.readout k) (fun e => nomatch e)

/-- Every item is missing. -/
private def rejectedReadout : Realization sigReadout.{u, v} :=
  realize sigReadout (fun _ _ _ => none) (fun e => nomatch e)

private theorem dependenceReadout : ObservationalDependence sigReadout.{u, v} actualReadout := by
  intro ⟨⟩
  exact ⟨⟨Bit, PUnit, single low⟩, 0, 1, fun h => nomatch h⟩

private abbrev sigStarted : Signature :=
  signature (Σ O : Type u, Σ S : Type v, Σ _ : Machine O S, S) (fun _ => Nat) (fun p => Option p.1)

private def actualStarted : Realization sigStarted.{u, v} :=
  realize sigStarted (fun _ q k => (q.2.2.1.startAt q.2.2.2).readout k) (fun e => nomatch e)

/-- Every item is missing. -/
private def rejectedStarted : Realization sigStarted.{u, v} :=
  realize sigStarted (fun _ _ _ => none) (fun e => nomatch e)

private theorem dependenceStarted : ObservationalDependence sigStarted.{u, v} actualStarted := by
  intro ⟨⟩
  exact ⟨⟨Bit, PUnit, single low, PUnit.unit⟩, 0, 1, fun h => nomatch h⟩

set_option linter.checkUnivs false in
private abbrev sigPair : Signature :=
  signature (Σ O : Type u, Σ P : Type v, Σ Q : Type w, Σ S : Type x, Σ T : Type y, Σ _ : O → P → Q,
    Σ _ : Machine O S, Machine P T)
    (fun _ => Nat) (fun p => Option p.2.2.1)

private def actualPair : Realization sigPair.{u, v, w, x, y} :=
  realize sigPair (fun _ q k => (pair q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2).readout k)
    (fun e => nomatch e)

/-- Every item is missing. -/
private def rejectedPair : Realization sigPair.{u, v, w, x, y} :=
  realize sigPair (fun _ _ _ => none) (fun e => nomatch e)

private theorem dependencePair : ObservationalDependence sigPair.{u, v, w, x, y} actualPair := by
  intro ⟨⟩
  exact ⟨⟨Bit, Bit, Bit, PUnit, PUnit, fun _ _ => low, single low, single low⟩, 0, 1, fun h =>
    nomatch h⟩

private abbrev sigDivision : Signature :=
  signature (Σ _ : Nat, Nat) (fun _ => Nat) (fun _ => Option Nat)

private def actualDivision : Realization sigDivision :=
  realize sigDivision (fun _ q k => (division q.1 q.2).readout k) (fun e => nomatch e)

/-- Every item is missing. -/
private def rejectedDivision : Realization sigDivision :=
  realize sigDivision (fun _ _ _ => none) (fun e => nomatch e)

private theorem dependenceDivision : ObservationalDependence sigDivision actualDivision := by
  intro ⟨⟩
  exact ⟨⟨2, 0⟩, 0, 1, fun h => nomatch h⟩

namespace SequencesAreReadouts

private abbrev arena : Arena where
  signature := sigSequence.{u}
  Law observed := ∀ {O : Type u},
      Omega.And (∀ f : Omega.Nat → O, (observed.readout () O f).Reads f)
        (∀ {S : Type v} (M : Machine O S),
          Omega.And (Omega.Iff M.Productive (Omega.Exists (fun f => M.Reads f)))
            (∀ f g : Omega.Nat → O, M.Reads f → M.Reads g → ∀ k, Omega.Eq (f k) (g k)))

private theorem rejected_law : ¬ arena.{u, v}.Law rejectedSequence.{u} := fun h =>
  nomatch (h (O := Bit)).1 (fun k => Nat.rec low (fun _ _ => high) k) 1

def source : Registration arena.{u, v} (type_of% @sequences_are_readouts.{u, v}) where
  actual := actualSequence
  bridge := Iff.rfl
  variation := ⟨@sequences_are_readouts, rejectedSequence, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actualSequence rejectedSequence rejected_law
  dependence := dependenceSequence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sequences_are_readouts.{u, v}) (Realization sigSequence.{u}) Unit Unit where
  unitName := .str ``sequences_are_readouts "audit"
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
  readout := some (realize sigSequence (fun _ _ f => ofStream f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SequencesAreReadouts

namespace ReadoutIffNoItemAfterMissing

private abbrev arena : Arena where
  signature := sigReadout.{u, v}
  Law observed := ∀ {O : Type u},
      Omega.And
        (∀ r : Omega.Nat → Omega.Option O,
          Omega.Iff (Omega.Exists (fun M : Machine O Omega.Nat => ∀ k, Omega.Eq (M.readout k) (r
            k)))
            (Omega.And (Omega.Not (Omega.Eq (r Omega.Nat.zero) Omega.Option.none))
              (∀ k, Omega.Eq (r k) Omega.Option.none → Omega.Eq (r k.succ) Omega.Option.none)))
        (∀ {S : Type v} (M : Machine O S),
          Omega.Exists (fun N : Machine O Omega.Nat => ∀ k, Omega.Eq (N.readout k)
            (observed.readout () ⟨O, S, M⟩ k)))

private theorem rejected_law : ¬ arena.{u, v}.Law rejectedReadout.{u, v} := fun h => by
  obtain ⟨N, missing⟩ := h.2 (steady.{u, v} low)
  exact ((readout_iff_no_item_after_missing.{u, v} (O := Bit)).1 fun _ => none).mp ⟨N, missing⟩
    |>.1 rfl

def source : Registration arena.{u, v} (type_of% @readout_iff_no_item_after_missing.{u, v}) where
  actual := actualReadout
  bridge := Iff.rfl
  variation := ⟨@readout_iff_no_item_after_missing, rejectedReadout, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actualReadout rejectedReadout rejected_law
  dependence := dependenceReadout

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readout_iff_no_item_after_missing.{u, v}) (Realization sigReadout.{u, v}) Unit Unit where
  unitName := .str ``readout_iff_no_item_after_missing "audit"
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
  readout := some (realize sigReadout (fun _ q k => q.2.2.readout k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "arg", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReadoutIffNoItemAfterMissing

namespace AgreementIffSimulation

private abbrev arena : Arena where
  signature := sigReadout.{u, w}
  Law observed := ∀ {O : Type u} {P : Type v} {S : Type w} {T : Type x},
      Omega.And
        (∀ (E : O → P → Prop) (M : Machine O S) (N : Machine P T),
          Omega.Iff (Agree E M N) (Omega.Exists (fun R => Simulation E M N R)))
        (∀ (M : Machine O S) (N : Machine O T),
          Omega.Iff (Agree (fun a b => Omega.Eq a b) M N)
            (∀ k, Omega.Eq (observed.readout () ⟨O, S, M⟩ k) (N.readout k)))

private theorem rejected_law : ¬ arena.{u, v, w, x}.Law rejectedReadout.{u, w} := fun h =>
  nomatch ((h (O := Bit) (P := Bit.{v})).2 (steady low) (steady low)).mp
    (((agreement_iff_simulation (O := Bit) (P := Bit.{v})).2 (steady.{u, w} low)
      (steady.{u, x} low)).mpr fun k => (steady_readout low k).trans (steady_readout low k).symm) 0

def source : Registration arena.{u, v, w, x} (type_of% @agreement_iff_simulation.{u, v, w, x}) where
  actual := actualReadout
  bridge := Iff.rfl
  variation := ⟨@agreement_iff_simulation, rejectedReadout, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w, x}.Law actualReadout rejectedReadout rejected_law
  dependence := dependenceReadout

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@agreement_iff_simulation.{u, v, w, x}) (Realization sigReadout.{u, w}) Unit Unit where
  unitName := .str ``agreement_iff_simulation "audit"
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
  readout := some (realize sigReadout (fun _ q k => q.2.2.readout k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
    definition := none
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "arg", "body", "fn",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AgreementIffSimulation

namespace ReadoutIsOnlyUnfolding

private abbrev arena : Arena where
  signature := sigStarted.{u, v}
  Law observed := ∀ {O : Type u} {S : Type v} (M : Machine O S),
      Omega.And
        (∀ p : S → Omega.Nat → Omega.Option O,
          Omega.Iff (M.Unfolds p) (∀ s k, Omega.Eq (p s k) (observed.readout () ⟨O, S, M, s⟩ k)))
        (∀ p q : S → Omega.Nat → O, M.UnfoldsForever p → M.UnfoldsForever q →
          ∀ s, (M.startAt s).Productive → ∀ k, Omega.Eq (p s k) (q s k))

private theorem rejected_law : ¬ arena.{u, v}.Law rejectedStarted.{u, v} := fun h =>
  nomatch ((h (steady.{u, v} low)).1 _).mp (((readout_is_only_unfolding (steady.{u, v} low)).1
    fun s k => ((steady low).startAt s).readout k).mpr fun _ _ => rfl) PUnit.unit 0

def source : Registration arena.{u, v} (type_of% @readout_is_only_unfolding.{u, v}) where
  actual := actualStarted
  bridge := Iff.rfl
  variation := ⟨@readout_is_only_unfolding, rejectedStarted, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actualStarted rejectedStarted rejected_law
  dependence := dependenceStarted

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readout_is_only_unfolding.{u, v}) (Realization sigStarted.{u, v}) Unit Unit where
  unitName := .str ``readout_is_only_unfolding "audit"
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
  readout := some (realize sigStarted (fun _ q k => (q.2.2.1.startAt q.2.2.2).readout k) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "arg", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReadoutIsOnlyUnfolding

namespace PairMachineReadout

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sigPair.{u, v, w, x, y}
  Law observed := ∀ {O : Type u} {P : Type v} {Q : Type w} {S : Type x} {T : Type y}
      (op : O → P → Q) (M : Machine O S) (N : Machine P T),
      Omega.And
        (∀ k, Omega.Eq (observed.readout () ⟨O, P, Q, S, T, op, M, N⟩ k) (both op (M.readout k)
          (N.readout k)))
        (Omega.Iff (pair op M N).Productive (Omega.And M.Productive N.Productive))

private theorem rejected_law : ¬ arena.{u, v, w, x, y}.Law rejectedPair.{u, v, w, x, y} := fun h =>
  nomatch (h (fun _ _ => low.{w}) (steady.{u, x} low) (steady.{v, y} low)).1 0

def source : Registration arena.{u, v, w, x, y} (type_of% @pair_machine_readout.{u, v, w, x, y})
  where
  actual := actualPair
  bridge := Iff.rfl
  variation := ⟨@pair_machine_readout, rejectedPair, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w, x, y}.Law actualPair rejectedPair rejected_law
  dependence := dependencePair

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pair_machine_readout.{u, v, w, x, y}) (Realization sigPair.{u, v, w, x, y}) Unit Unit where
  unitName := .str ``pair_machine_readout "audit"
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
  readout := some (realize sigPair (fun _ q k => (pair q.2.2.2.2.2.1 q.2.2.2.2.2.2.1
    q.2.2.2.2.2.2.2).readout k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairMachineReadout

namespace RepeatedDivisionReadout

private abbrev arena : Arena where
  signature := sigDivision
  Law observed := ∀ (B : Omega.Nat),
      Omega.And
        (Omega.Nat.le 2 B → ∀ N k,
          Omega.And
            (Omega.Nat.lt k (Omega.Nat.max 1 (limbCount B N)) →
              Omega.Eq (observed.readout () ⟨B, N⟩ k) (Omega.Option.some (limbDigit B N k)))
            (Omega.Nat.le (Omega.Nat.max 1 (limbCount B N)) k →
              Omega.Eq ((division B N).readout k) Omega.Option.none))
        (Omega.Iff
          (∀ N, Omega.Exists (fun k => Omega.Eq ((division B N).readout k) Omega.Option.none))
          (Omega.Not (Omega.Eq B 1)))

private theorem rejected_law : ¬ arena.Law rejectedDivision := fun h =>
  nomatch ((h 2).1 (Nat.le_refl 2) 0 0).1
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))

def source : Registration arena (type_of% @repeated_division_readout) where
  actual := actualDivision
  bridge := Iff.rfl
  variation := ⟨@repeated_division_readout, rejectedDivision, rejected_law⟩
  sensitivity := sensitivity arena.Law actualDivision rejectedDivision rejected_law
  dependence := dependenceDivision

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@repeated_division_readout) (Realization sigDivision) Unit Unit where
  unitName := .str ``repeated_division_readout "audit"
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
  readout := some (realize sigDivision (fun _ q k => (division q.1 q.2).readout k) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RepeatedDivisionReadout

end

end Reg.D5.S3.Combinatorics.AutomataCircuits.PointedMachineReadouts
