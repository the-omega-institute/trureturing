import D5.S3.Arith.EuclideanDivision.ResidueWindows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the numbers that finitely many remainders tell apart. The rejected family is
refuted by the empty list of moduli, whose product and least common multiple are one. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.EuclideanDivision.ResidueWindows

open _root_.D5.S3.Arith.EuclideanDivision.ResidueWindows
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic

noncomputable section

namespace LeastCommonMultiple

private abbrev sig : Signature :=
  signature Unit (fun _ => NatList) (fun _ => Nat → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ s => NatList.Separates s) (fun e => nomatch e)

/-- Every list of moduli tells all numbers apart. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s : NatList) (N : Nat),
    R.readout () () s N ↔ s.lcm = Nat.zero ∨ Nat.le N s.lcm

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  ((h .nil 2).1 trivial).elim (fun e => Nat.one_ne_zero e) (Nat.not_succ_le_self 1)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), .cons 2 .nil, .nil, fun h =>
    have apart : NatList.Separates (.cons 2 .nil) 2 :=
      (separates_iff_lcm (.cons 2 .nil) 2).2 (.inr (Nat.le_refl 2))
    have two_apart : NatList.Separates .nil 2 := (congrFun h 2).mp apart
    absurd (two_apart 0 1 Nat.zero_lt_two Nat.one_lt_two (fun _ m => m.elim)) Nat.zero_ne_one⟩

def source : Registration arena (type_of% @separates_iff_lcm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@separates_iff_lcm, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@separates_iff_lcm) (Realization sig) Unit Unit where
  unitName := .str ``separates_iff_lcm "audit"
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
  readout := some (realize sig (fun _ _ s => NatList.Separates s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.EuclideanDivision.ResidueWindows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeastCommonMultiple

namespace Product

private abbrev sig : Signature :=
  signature Unit (fun _ => NatList) (fun _ => Nat → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ s => NatList.Separates s) (fun e => nomatch e)

/-- Every list of moduli tells all numbers apart. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {s : NatList} (_ : ∀ m, NatList.Mem m s → Nat.lt Nat.zero m),
    NatList.PairwiseCoprime s ↔ ∀ N : Nat, R.readout () () s N ↔ Nat.le N s.prod

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  Nat.not_succ_le_self 1 (((h (s := .nil) (fun _ m => m.elim)).1 trivial 2).1 trivial)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), .cons 2 .nil, .nil, fun h =>
    have apart : NatList.Separates (.cons 2 .nil) 2 :=
      (separates_iff_lcm (.cons 2 .nil) 2).2 (.inr (Nat.le_refl 2))
    have two_apart : NatList.Separates .nil 2 := (congrFun h 2).mp apart
    absurd (two_apart 0 1 Nat.zero_lt_two Nat.one_lt_two (fun _ m => m.elim)) Nat.zero_ne_one⟩

def source : Registration arena (type_of% @coprime_iff_window_is_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coprime_iff_window_is_product, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coprime_iff_window_is_product) (Realization sig) Unit Unit where
  unitName := .str ``coprime_iff_window_is_product "audit"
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
  readout := some (realize sig (fun _ _ s => NatList.Separates s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.EuclideanDivision.ResidueWindows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Product

end

end Reg.D5.S3.Arith.EuclideanDivision.ResidueWindows
