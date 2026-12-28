import D5.S3.Algebra.AxisAffineMaps.CommutingMaps
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ring in which a product or the idempotence of a map is computed. The rejected
realization has the product zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.AxisAffineMaps.CommutingMaps

open _root_.D5.S3.Algebra.AxisAffineMaps.CommutingMaps
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (RingOps AxisAffine)
open Omega.AxisAffine (comp Same Idempotent InRange Meets SameRange scale)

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

private theorem bit_central : bitRing.{u}.CentralIdempotents := fun a _ b =>
  bit_eq (Bool.and_comm a.down b.down)

/-- The identity map on one axis. -/
private def unit : AxisAffine PUnit.{v + 1} Bit.{u} := ⟨fun _ => high, fun _ => low⟩

private theorem unit_idempotent : Idempotent bitRing.{u} unit.{u, v} := fun _ => ⟨rfl, rfl⟩

private theorem unit_meets : Meets bitRing.{u} unit.{u, v} unit :=
  ⟨fun _ => low, ⟨fun _ => low, fun _ => rfl⟩, ⟨fun _ => low, fun _ => rfl⟩⟩

private abbrev Matrix : Type u := ULift.{u} Omega.F2Matrix

/-- The two-by-two matrices over the field with two elements. -/
private def matrixRing : RingOps Matrix.{u} (@Omega.Eq Matrix.{u}) :=
  ⟨fun b => ⟨Omega.F2Matrix.ring.constant b⟩, fun a b => ⟨Omega.F2Matrix.ring.add a.down b.down⟩,
    fun a b => ⟨Omega.F2Matrix.ring.mul a.down b.down⟩, fun a => ⟨Omega.F2Matrix.ring.neg a.down⟩⟩

private theorem matrix_laws : matrixRing.{u}.Laws := by
  obtain ⟨_, _, ⟨comm, assoc, zero, neg⟩, ⟨mulAssoc, oneMul, mulOne⟩, mulAdd, addMul⟩ :=
    Omega.F2Matrix.ringLaws
  exact ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩,
    ⟨fun _ _ _ _ h g => congrArg₂ matrixRing.add h g,
      fun _ _ _ _ h g => congrArg₂ matrixRing.mul h g⟩,
    ⟨fun a b => congrArg ULift.up (comm a.down b.down),
      fun a b c => congrArg ULift.up (assoc a.down b.down c.down),
      fun a => congrArg ULift.up (zero a.down), fun a => congrArg ULift.up (neg a.down)⟩,
    ⟨fun a b c => congrArg ULift.up (mulAssoc a.down b.down c.down),
      fun a => congrArg ULift.up (oneMul a.down), fun a => congrArg ULift.up (mulOne a.down)⟩,
    fun a b c => congrArg ULift.up (mulAdd a.down b.down c.down),
    fun a b c => congrArg ULift.up (addMul a.down b.down c.down)⟩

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

namespace CommuteIffImagesMeet

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) {P Q : AxisAffine ι A} (_ : Idempotent R P) (_ : Idempotent R Q),
      Omega.And
        (Omega.Iff (Same R (comp (observed.readout () ⟨A, relation⟩ R) P Q) (comp R Q P))
          (Omega.And
            (∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i)))
            (Meets R P Q)))
        ((∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i))) →
          Omega.Iff (Meets R P Q)
            (∀ x, Omega.Iff (InRange R (comp R P Q) x)
              (Omega.And (InRange R P x) (InRange R Q x))))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  bit_ne ((h bit_laws unit_idempotent.{u, v} unit_idempotent).1.mpr
    ⟨fun _ => rfl, unit_meets⟩ ⟨⟩).1

def source : Registration arena.{u, v} (type_of% @commute_iff_images_meet.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@commute_iff_images_meet, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@commute_iff_images_meet.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``commute_iff_images_meet "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.CommutingMaps
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommuteIffImagesMeet

namespace CentralIdempotentsEquivalences

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) (_ : Omega.Nonempty ι),
      Omega.And
        (Omega.Iff R.CentralIdempotents
          (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
            SameRange R P Q → Same R P Q))
        (Omega.And
          (Omega.Iff R.CentralIdempotents
            (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
              Meets R P Q → Same R (comp (observed.readout () ⟨A, relation⟩ R) P Q) (comp R Q P)))
          (Omega.And
            (Omega.Iff R.CentralIdempotents
              (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
                Idempotent R (comp R P Q)))
            (Omega.Iff R.CentralIdempotents
              (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
                Same R (comp R (comp R P Q) P) (comp R P Q)))))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  bit_ne ((h bit_laws ⟨PUnit.unit.{v + 1}⟩).2.1.mp bit_central unit unit unit_idempotent
    unit_idempotent unit_meets ⟨⟩).1

def source : Registration arena.{u, v} (type_of% @central_idempotents_equivalences.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@central_idempotents_equivalences, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@central_idempotents_equivalences.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``central_idempotents_equivalences "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.CommutingMaps
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CentralIdempotentsEquivalences

namespace SameImageWithoutCommuting

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) (_ : Omega.Nonempty ι) {e f : A} (_ : R.eqv (R.mul e f) f)
      (_ : R.eqv (R.mul f e) e) (_ : Omega.Not (R.eqv e f)),
      Omega.And
        (Omega.And (Idempotent (observed.readout () ⟨A, relation⟩ R) (scale R ι e)) (Idempotent R
            (scale R ι f)))
        (Omega.And (SameRange R (scale R ι e) (scale R ι f))
          (Omega.And
            (∀ x, Omega.Iff (InRange R (comp R (scale R ι e) (scale R ι f)) x)
              (Omega.And (InRange R (scale R ι e) x) (InRange R (scale R ι f) x)))
            (Omega.Not (Same R (comp R (scale R ι e) (scale R ι f))
              (comp R (scale R ι f) (scale R ι e))))))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h => by
  have zero := ((h matrix_laws ⟨PUnit.unit.{v + 1}⟩ (e := (⟨Omega.F2Matrix.straight⟩ : Matrix))
    (f := (⟨Omega.F2Matrix.oblique⟩ : Matrix)) rfl rfl fun same =>
      Omega.F2Matrix.straight_ne_oblique (congrArg ULift.down same)).1.1 ⟨⟩).1
  exact Omega.F2.zero_ne_one (congrArg (fun M : Matrix.{u} => M.down.a) zero)

def source : Registration arena.{u, v} (type_of% @same_image_without_commuting.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@same_image_without_commuting, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@same_image_without_commuting.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``same_image_without_commuting "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.CommutingMaps
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SameImageWithoutCommuting

end

end Reg.D5.S3.Algebra.AxisAffineMaps.CommutingMaps
