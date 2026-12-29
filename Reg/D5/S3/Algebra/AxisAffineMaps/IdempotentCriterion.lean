import D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ring in which a product of two maps is computed. The rejected realization has
the product zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion

open _root_.D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (RingOps AxisAffine)
open Omega.AxisAffine (act comp Same SamePoint Idempotent)

noncomputable section

universe u v

private abbrev Bit : Type u := ULift.{u} Bool

private abbrev low : Bit.{u} := ⟨false⟩

private abbrev high : Bit.{u} := ⟨true⟩

/-- The field with two elements. -/
private def bitRing : RingOps Bit.{u} (@Omega.Eq Bit.{u}) :=
  ⟨fun b => ⟨b⟩, fun a b => ⟨a.down ^^ b.down⟩, fun a b => ⟨a.down && b.down⟩, id⟩

private theorem bit_eq {a b : Bit.{u}} (h : a.down = b.down) : a = b := congrArg ULift.up h

private theorem bit_laws : bitRing.{u}.Laws := by
  refine ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩,
    ⟨fun _ _ _ _ h g => congrArg₂ bitRing.add h g, fun _ _ _ _ h g => congrArg₂ bitRing.mul h g⟩,
    ⟨fun a b => bit_eq (Bool.xor_comm a.down b.down),
      fun a b c => bit_eq (Bool.xor_assoc a.down b.down c.down),
      fun a => bit_eq (Bool.xor_false a.down), fun a => bit_eq (Bool.xor_self a.down)⟩,
    ⟨fun a b c => bit_eq (Bool.and_assoc a.down b.down c.down),
      fun a => bit_eq (Bool.true_and a.down), fun a => bit_eq (Bool.and_true a.down)⟩,
    fun a b c => bit_eq (Bool.and_xor_distrib_left a.down b.down c.down),
    fun a b c => bit_eq (Bool.and_xor_distrib_right a.down b.down c.down)⟩

private theorem bit_ne : ¬ low.{u} = high := fun h => Bool.noConfusion (congrArg ULift.down h)

private theorem bit_cases (a : Bit.{u}) : a = low ∨ a = high := by
  obtain ⟨a⟩ := a
  cases a
  · exact .inl rfl
  · exact .inr rfl

private theorem bit_trivial : bitRing.{u}.OnlyTrivialIdempotents := fun a _ => bit_cases a

/-- The identity map on one axis. -/
private def unit : AxisAffine PUnit.{v + 1} Bit.{u} := ⟨fun _ => high, fun _ => low⟩

private abbrev sig : Signature :=
  signature (Σ A : Type u, A → A → Prop) (fun p => RingOps p.1 p.2) (fun p => RingOps p.1 p.2)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by zero. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ R => ⟨R.constant, R.add, fun _ _ => R.zero, R.neg⟩) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit⟩, bitRing, ⟨fun _ => low, bitRing.add, bitRing.mul, bitRing.neg⟩, fun
      h =>
    bit_ne (congrArg (fun R : RingOps Bit (@Omega.Eq Bit) => R.constant true) h).symm⟩

namespace CompositionOfActions

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws),
      Omega.And
        (∀ (P Q : AxisAffine ι A) (x : ι → A),
          SamePoint R (act R (comp (observed.readout () ⟨A, relation⟩ R) P Q) x) (act R P (act R Q
              x)))
        (Omega.And
          (∀ P Q S : AxisAffine ι A,
            Same R (comp R (comp R P Q) S) (comp R P (comp R Q S)))
          (∀ P Q : AxisAffine ι A,
            Omega.Iff (Same R P Q) (∀ x, SamePoint R (act R P x) (act R Q x))))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  bit_ne ((h bit_laws).1 unit.{u, v} unit (fun _ => high) ⟨⟩)

def source : Registration arena.{u, v} (type_of% @composition_of_actions.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@composition_of_actions, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@composition_of_actions.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``composition_of_actions "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CompositionOfActions

namespace IdempotentIff

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) (P : AxisAffine ι A),
      Omega.Iff (Idempotent (observed.readout () ⟨A, relation⟩ R) P)
        (∀ i, Omega.And (R.eqv (R.mul (P.mult i) (P.mult i)) (P.mult i))
          (R.eqv (R.mul (P.mult i) (P.shift i)) R.zero))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  bit_ne ((h bit_laws unit.{u, v}).mpr (fun _ => ⟨rfl, rfl⟩) ⟨⟩).1

def source : Registration arena.{u, v} (type_of% @idempotent_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@idempotent_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_iff.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``idempotent_iff "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IdempotentIff

namespace KeepOrPinIff

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) (_ : Omega.Nonempty ι),
      Omega.Iff
        (∀ P : AxisAffine ι A, Omega.Iff (Idempotent (observed.readout () ⟨A, relation⟩ R) P)
          (∀ i, Omega.Or
            (Omega.And (R.eqv (P.mult i) R.one) (R.eqv (P.shift i) R.zero))
            (R.eqv (P.mult i) R.zero)))
        R.OnlyTrivialIdempotents

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  bit_ne (((h bit_laws ⟨PUnit.unit.{v + 1}⟩).mpr bit_trivial unit).mpr
    (fun _ => .inl ⟨rfl, rfl⟩) ⟨⟩).1

def source : Registration arena.{u, v} (type_of% @keep_or_pin_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@keep_or_pin_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@keep_or_pin_iff.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``keep_or_pin_iff "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg",
        "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KeepOrPinIff

end

end Reg.D5.S3.Algebra.AxisAffineMaps.IdempotentCriterion
