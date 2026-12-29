import D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ring in which a product, an image or the idempotence of a map is computed.
The
rejected realization has the product zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats

open _root_.D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (RingOps AxisAffine AxisChoice)
open Omega.AxisAffine (act comp Same SamePoint Idempotent InRange SameRange Splits
  RangeBijOnFlats)
open Omega.FiniteCount (HasNumbering)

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

private theorem unit_idempotent : Idempotent bitRing.{u} unit.{u, v} := fun _ => ⟨rfl, rfl⟩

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

private theorem low_of {b : Bool} (h : (!b) = true) : b = false := by cases b <;> simp_all

private theorem high_of {b : Bool} (h : (!b) = false) : b = true := by cases b <;> simp_all

/-- With the product zero every idempotent map is constant, so no such map has every point as a
value. -/
private theorem not_onto (P : AxisAffine PUnit.{v + 1} Bit.{u})
    (onto : ∀ x, InRange (rejected.{u}.readout () ⟨Bit, @Omega.Eq Bit⟩ bitRing) P x) : False := by
  obtain ⟨_, h⟩ := onto fun _ => low
  obtain ⟨_, g⟩ := onto fun _ => high
  exact bit_ne ((h ⟨⟩).symm.trans (g ⟨⟩))

private theorem not_bijection : ¬ RangeBijOnFlats
    (rejected.{u}.readout () ⟨Bit, @Omega.Eq Bit⟩ bitRing) PUnit.{v + 1} := fun h => by
  obtain ⟨P, _, range⟩ := h.2.2 (fun _ => false) fun _ => low
  exact not_onto P fun x => (range x).mpr fun _ no => Bool.noConfusion no

namespace ImageOfIdempotent

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) {Q : AxisAffine ι A} (_ : Idempotent R Q),
      Omega.And
        (∀ x : ι → A, Omega.Iff (InRange R Q x) (SamePoint R (act R Q x) x))
        (∀ P : AxisAffine ι A,
          Omega.Iff (∀ x, InRange R P x → InRange R Q x) (Same R (comp (observed.readout () ⟨A,
              relation⟩ R) Q P) P))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  bit_ne (((h bit_laws unit_idempotent.{u, v}).2 unit).mp (fun _ value => value) ⟨⟩).1

def source : Registration arena.{u, v} (type_of% @image_of_idempotent.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@image_of_idempotent, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@image_of_idempotent.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``image_of_idempotent "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ImageOfIdempotent

namespace ImageBijectionIffSplitting

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws),
      Omega.Iff (RangeBijOnFlats (observed.readout () ⟨A, relation⟩ R) ι)
        (∀ a : ι → A, (∀ i, R.IsIdempotent (a i)) → Omega.Exists (Splits R a))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  not_bijection.{u, v} ((h bit_laws).mpr fun a _ =>
    ⟨fun i => !(a i).down, fun _ => ⟨fun yes => bit_eq (low_of yes), fun no => bit_eq (high_of
        no)⟩⟩)

def source : Registration arena.{u, v} (type_of% @image_bijection_iff_splitting.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@image_bijection_iff_splitting, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@image_bijection_iff_splitting.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``image_bijection_iff_splitting "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ImageBijectionIffSplitting

namespace ImageBijectionIff

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) (_ : Omega.Nonempty ι),
      Omega.And
        (∀ test : A → Omega.Bool,
          (∀ a, Omega.Iff (Omega.Eq (test a) Omega.Bool.true) (R.eqv a R.zero)) →
            Omega.Iff (RangeBijOnFlats (observed.readout () ⟨A, relation⟩ R) ι)
                R.OnlyTrivialIdempotents)
        (∀ n : Omega.Nat, HasNumbering (@Omega.Eq ι) n →
          Omega.Iff (RangeBijOnFlats R ι) R.OnlyTrivialIdempotents)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h =>
  not_bijection.{u, v} (((h bit_laws ⟨PUnit.unit⟩).1 (fun a => !a.down) fun _ =>
    ⟨fun yes => bit_eq (low_of yes), fun zero => congrArg (fun a : Bit => !a.down) zero⟩).mpr
        bit_trivial)

def source : Registration arena.{u, v} (type_of% @image_bijection_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@image_bijection_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@image_bijection_iff.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``image_bijection_iff "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ImageBijectionIff

namespace IdempotentWithSameImageIff

private abbrev arena : Arena where
  signature := sig.{u}
  Law observed := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
      (_ : R.Laws) (P : AxisAffine ι A),
      Omega.And
        (Omega.Iff
          (Omega.Exists fun E : AxisAffine ι A => Omega.And (Idempotent (observed.readout () ⟨A,
              relation⟩ R) E) (SameRange R E P))
          (Omega.Exists fun x : ι → A =>
            ∀ i, R.eqv (R.mul (R.mul (P.mult i) (x i)) (P.mult i)) (P.mult i)))
        (Omega.And
          (AxisChoice ι A →
            Omega.Iff
              (Omega.Exists fun E : AxisAffine ι A => Omega.And (Idempotent R E) (SameRange R E P))
              (∀ i, Omega.Exists fun x : A =>
                R.eqv (R.mul (R.mul (P.mult i) x) (P.mult i)) (P.mult i)))
          (∀ n : Omega.Nat, HasNumbering (@Omega.Eq ι) n → AxisChoice ι A))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := fun h => by
  obtain ⟨E, constant, same⟩ := (h bit_laws unit.{u, v}).1.mpr ⟨fun _ => high, fun _ => rfl⟩
  have mult : low = E.mult ⟨⟩ := (constant ⟨⟩).1
  have value (x : Bit.{u}) : E.shift ⟨⟩ = x := by
    obtain ⟨y, hy⟩ := (same fun _ => x).mpr ⟨fun _ => x, fun _ => bit_eq (Bool.xor_false x.down)⟩
    have shifted : (⟨((E.mult ⟨⟩).down && (y ⟨⟩).down) ^^ (E.shift ⟨⟩).down⟩ : Bit.{u}) = x := hy ⟨⟩
    rw [← mult] at shifted
    exact (bit_eq (by simp)).trans shifted
  exact bit_ne ((value low).symm.trans (value high))

def source : Registration arena.{u, v} (type_of% @idempotent_with_same_image_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@idempotent_with_same_image_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_with_same_image_iff.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``idempotent_with_same_image_iff "audit"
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
    owner := `D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IdempotentWithSameImageIff

end

end Reg.D5.S3.Algebra.AxisAffineMaps.ImagesAndFlats
