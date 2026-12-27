import D5.S3.Algebra.AxisAffineMaps.IdempotentCounts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.FiniteRings.TwoElementRing
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the map that keeps some axes and pins the others. The rejected family is refuted
on one axis over the ring with two elements. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Algebra.AxisAffineMaps.IdempotentCounts

open _root_.D5.S3.Algebra.AxisAffineMaps.IdempotentCounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (AxisAffine AxisChoice RingOps)
open Omega.FiniteCount (HasCount)
open Reg.Support.FiniteRings.TwoElementRing

noncomputable section

universe u v

set_option linter.checkUnivs false in
/-- A type of axes, a ring and a set of axes. -/
private abbrev Kept :=
  Σ ι : Type v, Σ A : Type u, Σ relation : A → A → Prop, Σ _ : RingOps A relation, ι → Bool

namespace KeptAxes

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Kept.{u, v} (fun p => p.1 → p.2.1) (fun p => AxisAffine p.1 p.2.1)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p b => AxisAffine.keepOrPin p.2.2.2.1 p.2.2.2.2 b) (fun e => nomatch e)

/-- Every map adds one on every axis. -/
private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ p _ => ⟨fun _ => p.2.2.2.1.one, fun _ => p.2.2.2.1.one⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law R := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {r : RingOps A relation}
      (_ : r.Laws) (_ : AxisChoice ι Bool) (_ : ¬ r.eqv r.zero r.one)
      (_ : r.OnlyTrivialIdempotents),
    (∀ (S : ι → Bool) (b : ι → A),
        AxisAffine.Idempotent r (R.readout () ⟨ι, A, relation, r, S⟩ b)) ∧
      (∀ P : AxisAffine ι A, AxisAffine.Idempotent r P →
        ∃ S : ι → Bool, AxisAffine.Same r P (AxisAffine.keepOrPin r S P.shift)) ∧
      (∀ (S S' : ι → Bool) (b b' : ι → A),
        AxisAffine.Same r (AxisAffine.keepOrPin r S b) (AxisAffine.keepOrPin r S' b') ↔
          (∀ i, S i = S' i) ∧ ∀ i, S i = false → r.eqv (b i) (b' i)) ∧
      ∀ (S : ι → Bool) (b : ι → A) (m : Nat),
        HasCount (@Eq ι) (fun i => r.eqv ((AxisAffine.keepOrPin r S b).mult i) r.one) m ↔
          HasCount (@Eq ι) (fun i => S i = true) m

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := fun h =>
  zero_ne_one.{u} ((h laws point_choice zero_ne_one only_trivial).1 (fun _ => true)
    (fun _ => ⟨false⟩) ⟨⟩).2

private theorem dependence : ObservationalDependence sig.{u, v} actual :=
  fun _ => ⟨⟨Point, Bit, Eq, ring, fun _ => false⟩, fun _ => ⟨false⟩, fun _ => ⟨true⟩, fun h =>
    zero_ne_one.{u} (congrFun (congrArg AxisAffine.shift h) ⟨⟩)⟩

def source : Registration arena.{u, v} (type_of% @kept_axes_and_pinned_values.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kept_axes_and_pinned_values.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kept_axes_and_pinned_values.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``kept_axes_and_pinned_values "audit"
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
  readout := some (realize sig.{u, v} (fun _ p b => AxisAffine.keepOrPin p.2.2.2.1 p.2.2.2.2 b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxisAffineMaps.IdempotentCounts
    definition := none
    coordinates := #[0, 1, 2, 3, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KeptAxes

end

end Reg.D5.S3.Algebra.AxisAffineMaps.IdempotentCounts
