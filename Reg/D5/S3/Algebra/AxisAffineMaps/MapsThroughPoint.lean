import D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ring in which a join of idempotent elements or a product of two maps is
computed. The rejected realization has the product zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint

open _root_.D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (RingOps AxisAffine)
open Omega.AxisAffine (act comp Same SamePoint Idempotent InRange through AxisIdempotent)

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

namespace IdempotentElementsBoolean

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} (_ : R.Laws)
      (_ : R.CentralIdempotents) {e f g : A} (_ : R.IsIdempotent e) (_ : R.IsIdempotent f),
      Omega.And
        (Omega.And
          (Omega.And (R.IsIdempotent R.zero) (R.IsIdempotent R.one))
          (Omega.And (R.eqv (R.mul R.zero e) R.zero) (R.eqv (R.mul e R.one) e)))
        (Omega.And
          (Omega.And (R.IsIdempotent (R.mul e f))
            (Omega.And (R.IsIdempotent (R.join e f)) (R.IsIdempotent (R.sub R.one e))))
          (Omega.And
            (Omega.And (R.eqv (R.mul e e) e)
              (Omega.And (R.eqv (R.mul e f) e → R.eqv (R.mul f e) f → R.eqv e f)
                (R.eqv (R.mul e f) e → R.eqv (R.mul f g) f → R.eqv (R.mul e g) e)))
            (Omega.And
              (Omega.Iff (R.eqv (R.mul g (R.mul e f)) g)
                (Omega.And (R.eqv (R.mul g e) g) (R.eqv (R.mul g f) g)))
              (Omega.And
                (Omega.Iff (R.eqv (R.mul ((observed.readout () ⟨A, relation⟩ R).join e f) g)
                    (R.join e f))
                  (Omega.And (R.eqv (R.mul e g) e) (R.eqv (R.mul f g) f)))
                (Omega.And
                  (R.eqv (R.mul e (R.join f g)) (R.join (R.mul e f) (R.mul e g)))
                  (Omega.And (R.eqv (R.mul e (R.sub R.one e)) R.zero)
                    (R.eqv (R.join e (R.sub R.one e)) R.one)))))))

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := fun h =>
  bit_ne ((h bit_laws bit_central (e := high) (f := high) (g := high) rfl rfl).2.2.2.2.1.mpr
    ⟨rfl, rfl⟩)

def source : Registration arena.{u} (type_of% @idempotent_elements_boolean.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@idempotent_elements_boolean, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_elements_boolean.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``idempotent_elements_boolean "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "fn",
        "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IdempotentElementsBoolean

namespace MapsThroughPointBoolean

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) (_ : R.CentralIdempotents) (c : ι → A),
      Omega.And
        (Omega.And
          (∀ e, AxisIdempotent R e →
            Omega.And (Idempotent R (through R c e)) (SamePoint R (act R (through R c e) c) c))
          (Omega.And
            (∀ e f, Omega.Iff (Same R (through R c e) (through R c f)) (SamePoint R e f))
            (∀ P, Idempotent R P → SamePoint R (act R P c) c →
              Omega.Exists fun e => Omega.And (AxisIdempotent R e) (Same R (through R c e) P))))
        (∀ e f, AxisIdempotent R e → AxisIdempotent R f →
          Omega.And
            (Omega.And (AxisIdempotent R (fun i => R.mul (e i) (f i)))
              (Omega.And (AxisIdempotent R (fun i => R.join (e i) (f i)))
                (AxisIdempotent R (fun i => R.sub R.one (e i)))))
            (Omega.And
              (Same R (through R c (fun i => R.mul (e i) (f i)))
                (comp (observed.readout () ⟨A, relation⟩ R) (through R c e) (through R c f)))
              (Omega.And
                (Same R (through R c (fun i => R.sub R.one (e i)))
                  ⟨fun i => R.sub R.one (e i), fun i => R.mul (e i) (c i)⟩)
                (Omega.And
                  (Omega.Iff (∀ i, R.eqv (R.mul (e i) (f i)) (e i))
                    (∀ x, InRange R (through R c e) x → InRange R (through R c f) x))
                  (Omega.And
                    (∀ x, Omega.Iff (InRange R (through R c (fun i => R.mul (e i) (f i))) x)
                      (Omega.And (InRange R (through R c e) x) (InRange R (through R c f) x)))
                    (∀ z, Omega.Iff (InRange R (through R c (fun i => R.join (e i) (f i))) z)
                      (Omega.Exists fun x : ι → A => Omega.Exists fun y : ι → A =>
                        Omega.And (InRange R (through R c e) x)
                          (Omega.And (InRange R (through R c f) y)
                            (SamePoint R z
                              (fun i => R.sub (R.add (x i) (y i)) (c i)))))))))))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  bit_ne (((h bit_laws bit_central fun _ : PUnit.{v + 1} => low).2 (fun _ => high) (fun _ => high)
    (fun _ => rfl) fun _ => rfl).2.1 ⟨⟩).1.symm

def source : Registration arena.{u, v} (type_of% @maps_through_point_boolean.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maps_through_point_boolean, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maps_through_point_boolean.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``maps_through_point_boolean "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "body",
        "body", "body", "arg", "fn", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MapsThroughPointBoolean

end

end Reg.D5.S3.Algebra.AxisAffineMaps.MapsThroughPoint
