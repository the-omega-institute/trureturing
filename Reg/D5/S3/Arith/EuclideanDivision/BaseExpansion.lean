import D5.S3.Arith.EuclideanDivision.BaseExpansion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of the expanded number in the statement on unique digit expansions. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Arith.EuclideanDivision.BaseExpansion

open _root_.D5.S3.Arith.EuclideanDivision.BaseExpansion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic (NatList LimbsBelow TopLimbNonzero limbValue limbExpansion limbs
  limbLength limbCount limbEntry limbDigit)

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization sig :=
  realize sig (fun _ _ n => n) (fun e => nomatch e)

/-- Every number is read as `0`. -/
private def constant : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), 0, 1, fun h : (0 : Nat) = 1 => absurd h (by decide)⟩

namespace UniqueExpansion

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {B : Nat} (_ : Nat.le (Nat.succ (Nat.succ Nat.zero)) B) (N : Nat),
      (∀ digits : NatList,
        (LimbsBelow B digits ∧
          (digits = .cons Nat.zero .nil ∨ (¬ digits = .nil ∧ TopLimbNonzero digits)) ∧
          limbValue B digits = R.readout () () N) ↔ digits = limbExpansion B N) ∧
      (Nat.lt Nat.zero N →
        limbExpansion B N = limbs B N ∧ limbLength (limbs B N) = limbCount B N ∧
          ∀ i, Nat.lt i (limbCount B N) → limbEntry (limbs B N) i = limbDigit B N i) ∧
      limbExpansion B Nat.zero = .cons Nat.zero .nil

private theorem rejected_law : ¬ arena.Law constant := by
  intro h
  have two : Nat.le 2 2 := Nat.le_refl 2
  have one := (((expansion_unique two 1).1 (limbExpansion 2 1)).2 rfl).2.2
  have zero := (((h two 1).1 (limbExpansion 2 1)).2 rfl).2.2
  exact absurd (one.symm.trans zero : (1 : Nat) = 0) (by decide)

def source : Registration arena (type_of% @expansion_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@expansion_unique, constant, rejected_law⟩
  sensitivity := sensitivity arena.Law actual constant rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@expansion_unique) (Realization sig) Unit Unit where
  unitName := .str ``expansion_unique "audit"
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
    owner := `D5.S3.Arith.EuclideanDivision.BaseExpansion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniqueExpansion

end

end Reg.D5.S3.Arith.EuclideanDivision.BaseExpansion
