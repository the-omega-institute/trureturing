import D5.S3.Arith.Coding.ResidueWordRedundancy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the distance of two words, of the product of the selected moduli, of the check
of a word and of a remainder. The rejected families are refuted by the empty list of moduli and by
the single modulus two. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Coding.ResidueWordRedundancy

open _root_.D5.S3.Arith.Coding.ResidueWordRedundancy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic

noncomputable section

/-- The list whose only entry is two. -/
private abbrev two : NatList := .cons 2 .nil

private theorem two_coprime : NatList.PairwiseCoprime two := ⟨fun _ m => m.elim, trivial⟩

namespace Distance

private abbrev sig : Signature :=
  signature (Σ _ : NatList, Nat) (fun _ => Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ p y => NatList.distance p.1 p.2 y) (fun e => nomatch e)

/-- Every distance is zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {s : NatList} (_ : NatList.PairwiseCoprime s) (_ : Nat.lt Omega.Nat.one s.prod),
    ((∃ A : Nat → Bool, Nat.lt (NatList.select A s).prod s.prod ∧
          (NatList.length (NatList.select A s)).succ = NatList.length s) ∧
        ∀ A : Nat → Bool, Nat.lt (NatList.select A s).prod s.prod →
          Nat.lt (NatList.length (NatList.select A s)) (NatList.length s)) ∧
      (∀ x y, Nat.lt x y → Nat.lt y s.prod → Nat.le Omega.Nat.one (R.readout () ⟨s, x⟩ y)) ∧
      NatList.Separates s s.prod ∧
      ∃ x, ∃ y, Nat.lt x y ∧ Nat.lt y s.prod ∧ NatList.distance s x y = Omega.Nat.one

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  Nat.not_succ_le_zero 0
    ((h (s := two) two_coprime (Nat.le_refl 2)).2.1 0 1 (Nat.le_refl 1) (Nat.le_refl 2))

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨⟨two, 0⟩, 0, 1, fun h => Nat.zero_ne_one h⟩

def source : Registration arena (type_of% @blind_selections_and_distance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@blind_selections_and_distance, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@blind_selections_and_distance) (Realization sig) Unit Unit where
  unitName := .str ``blind_selections_and_distance "audit"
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
  readout := some (realize sig (fun _ p y => NatList.distance p.1 p.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Coding.ResidueWordRedundancy
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distance

namespace SelectedProduct

private abbrev sig : Signature :=
  signature NatList (fun _ => Nat → Bool) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ s A => (NatList.select A s).prod) (fun e => nomatch e)

/-- The product of the selected moduli is always zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {s : NatList} (_ : NatList.PairwiseCoprime s) (A : Nat → Bool),
    ¬ NatList.Separates (NatList.select A s) s.prod ↔ Nat.lt (R.readout () s A) s.prod

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  (h (s := .nil) trivial (fun _ => true)).2 (Nat.le_refl 1)
    (fun _ _ hx hy _ => (Nat.lt_one_iff.1 hx).trans (Nat.lt_one_iff.1 hy).symm)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨two, fun _ => true, fun _ => false,
    fun h =>
    have e : (2 : Nat) = 1 := h
    absurd e (by decide)⟩

def source : Registration arena (type_of% @selection_is_blind_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@selection_is_blind_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@selection_is_blind_iff) (Realization sig) Unit Unit where
  unitName := .str ``selection_is_blind_iff "audit"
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
  readout := some (realize sig (fun _ s A => (NatList.select A s).prod)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Coding.ResidueWordRedundancy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SelectedProduct

namespace Check

private abbrev sig : Signature :=
  signature NatList (fun _ => Nat) (fun _ => (Nat → Nat) → Prop)

private def actual : Realization sig :=
  realize sig (fun _ s N => NatList.PassesCheck s N) (fun e => nomatch e)

/-- Every word passes every check. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {s : NatList} (_ : NatList.PairwiseCoprime s) (N : Nat),
    (∀ r : Nat → Nat, NatList.IsWord s r → R.readout () s N r) ↔ Nat.le s.prod N

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  Nat.not_succ_le_zero 0
    ((h (s := .nil) trivial 0).1 (fun _ _ => trivial))

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨two, 1, 0, fun h =>
    let ⟨x, small, _⟩ := ((congrFun h (fun _ => 0)).mp ⟨0, Nat.le_refl 1, fun _ _ _ => rfl⟩ :
      NatList.PassesCheck two 0 (fun _ => 0))
    Nat.not_succ_le_zero x small⟩

def source : Registration arena (type_of% @every_word_passes_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@every_word_passes_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@every_word_passes_iff) (Realization sig) Unit Unit where
  unitName := .str ``every_word_passes_iff "audit"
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
  readout := some (realize sig (fun _ s N => NatList.PassesCheck s N)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Coding.ResidueWordRedundancy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Check

namespace ChangedRemainder

private abbrev sig : Signature :=
  signature Nat (fun _ => Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ m y => (divMod y m).remainder) (fun e => nomatch e)

/-- Every remainder is zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {s : NatList} (_ : NatList.PairwiseCoprime s) {x i m t : Nat}
      (_ : NatList.At s i m) (_ : Nat.lt t m) (_ : ¬ t = (divMod x m).remainder),
    ∃ y, Nat.lt y s.prod ∧ R.readout () m y = t ∧
      (∀ j n, NatList.At s j n → ¬ j = i → (divMod x n).remainder = (divMod y n).remainder) ∧
      NatList.distance s x y = Omega.Nat.one

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  let ⟨_, _, e, _⟩ := h (s := two) two_coprime (x := 0) (i := 0) (m := 2)
    (t := 1) rfl (Nat.le_refl 2) (fun e => Nat.one_ne_zero e)
  Nat.zero_ne_one e

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨2, 0, 1, fun h => Nat.zero_ne_one h⟩

def source : Registration arena (type_of% @single_change_is_a_word) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@single_change_is_a_word, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@single_change_is_a_word) (Realization sig) Unit Unit where
  unitName := .str ``single_change_is_a_word "audit"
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
  readout := some (realize sig (fun _ m y => (divMod y m).remainder)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Coding.ResidueWordRedundancy
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChangedRemainder

end

end Reg.D5.S3.Arith.Coding.ResidueWordRedundancy
