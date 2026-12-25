import D5.S3.LinearAlgebra.Matrix.SmallCutSign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.ULift
import Mathlib.Order.Lattice

/-! Source-bound audit of the cardinality threshold in the small-cut test. -/

open _root_.D5.S3.LinearAlgebra.Matrix.SmallCutSign
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.SmallCutSign

universe u v

noncomputable section

private abbrev sig := signature (Type u) Finset (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ S => S.card) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} {K : Type v} [Fintype I] [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (A : Matrix I I K) (_hA : ∀ i, ∑ j, A i j = 0),
    ((∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → passes A S) ↔ commonStrictSign A) ∧
    ((∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → R.readout () I S ≤ 2 → passes A S) ↔
      commonStrictSign A)

private instance liftedIntOrder : IsStrictOrderedRing (ULift.{v} ℤ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

private abbrev Test := ULift.{u} (Fin 2)

private theorem bad : ¬ arena.{u, v}.Law rejected.{u} := by
  intro h
  have hs := (h (0 : Matrix Test.{u} Test.{u} (ULift.{v} ℤ))
    (by intro i; simp)).2.mp fun _ _ _ le => (by
      change 3 ≤ 2 at le
      exact (Nat.not_succ_le_self 2 le).elim)
  have hne : (⟨0⟩ : Test.{u}) ≠ ⟨1⟩ := by decide
  rcases hs with h | h
  · exact (lt_irrefl 0) (h ⟨0⟩ ⟨1⟩ hne)
  · exact (lt_irrefl 0) (h ⟨0⟩ ⟨1⟩ hne)

def source : Registration arena.{u, v} (type_of% @cut_sign_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cut_sign_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro ⟨⟩
    exact ⟨Test.{u}, ∅, {⟨0⟩}, by change (∅ : Finset Test.{u}).card ≠ ({⟨0⟩} : Finset Test.{u}).card; simp⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cut_sign_iff.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``cut_sign_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.SmallCutSign
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.LinearAlgebra.Matrix.SmallCutSign
