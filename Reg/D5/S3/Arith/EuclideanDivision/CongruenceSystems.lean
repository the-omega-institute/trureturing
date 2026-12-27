import D5.S3.Arith.EuclideanDivision.CongruenceSystems
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the solutions of a system of congruences in the statement on systems that can
be solved for every choice of residues. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.EuclideanDivision.CongruenceSystems

open _root_.D5.S3.Arith.EuclideanDivision.CongruenceSystems
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic

noncomputable section

namespace EveryChoice

private abbrev sig : Signature :=
  signature NatList (fun _ => Nat → Int) (fun _ => Int → Prop)

private def actual : Realization sig :=
  realize sig (fun _ s a => NatList.Solves s a) (fun e => nomatch e)

/-- No integer solves any system. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ s : NatList,
    (∀ a : Nat → Int, ∃ x : Int, R.readout () s a x) ↔ NatList.PairwiseCoprime s

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  let ⟨_, impossible⟩ := (h .nil).2 trivial (fun _ => 0)
  impossible

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨.cons 0 .nil, fun _ => 1, fun _ => 0, fun h =>
    have one_solves : NatList.Solves (.cons 0 .nil) (fun _ => 1) 1 :=
      fun _ m _ => ⟨0, (Int.mul_zero (Int.ofNat m)).symm⟩
    let ⟨k, e⟩ := ((congrFun h 1).mp one_solves : NatList.Solves (.cons 0 .nil) (fun _ => 0) 1)
      0 0 rfl
    absurd (e.trans (Int.zero_mul k)) (by decide)⟩

def source : Registration arena (type_of% @every_choice_solvable_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@every_choice_solvable_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@every_choice_solvable_iff) (Realization sig) Unit Unit where
  unitName := .str ``every_choice_solvable_iff "audit"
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
  readout := some (realize sig (fun _ s a => NatList.Solves s a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.EuclideanDivision.CongruenceSystems
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "arg", "body", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EveryChoice

end

end Reg.D5.S3.Arith.EuclideanDivision.CongruenceSystems
