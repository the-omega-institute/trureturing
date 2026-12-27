import D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic
import OmegaMath.Algebra.QuadraticExt.CayleyCharTwo

/-! Observation of the Cayley map in the descriptions of its kernel and its image. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange

open _root_.D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FieldOps QuadPoly)
open Omega.QuadPoly.CharTwo (field fieldLaws decidableZero)
open Omega.QuadPoly (Equivalent IsUnit norm cayley discriminant ofScalar)

noncomputable section

/-- The two elements `1` and `t` of the field with four elements `x + y t`, `t² = t + 1`. -/
private abbrev one : QuadPoly Bool true true := QuadPoly.one field.ring

private abbrev gen : QuadPoly Bool true true := QuadPoly.alpha field.ring

private abbrev params : Σ A : Type, Σ relation : A → A → Prop, Σ _ : A, Σ _ : A, FieldOps A
    relation :=
  ⟨Bool, @Omega.Eq Bool, true, true, field⟩

private theorem one_unit : IsUnit field.ring one := ⟨one, rfl, rfl⟩

private theorem gen_unit : IsUnit field.ring gen := ⟨QuadPoly.conj field.ring gen, rfl, rfl⟩

private theorem gen_ne : ¬ Equivalent field.ring one gen := fun h => Bool.noConfusion h.2

private abbrev sigCayley : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : A, Σ _ : A, FieldOps A relation)
    (fun p => QuadPoly p.1 p.2.2.1 p.2.2.2.1) (fun p => QuadPoly p.1 p.2.2.1 p.2.2.2.1)

private def actualCayley : Realization sigCayley :=
  realize sigCayley (fun _ p z => cayley p.2.2.2.2 z) (fun e => nomatch e)

/-- Every Cayley value is replaced by one. -/
private def rejectedCayley : Realization sigCayley :=
  realize sigCayley (fun _ p _ => QuadPoly.one p.2.2.2.2.ring) (fun e => nomatch e)

private theorem dependenceCayley : ObservationalDependence sigCayley actualCayley := by
  intro _
  exact ⟨params, one, gen, fun h => Bool.noConfusion (congrArg QuadPoly.linear h)⟩

namespace KernelIff

private abbrev arena : Arena where
  signature := sigCayley
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (_ : f.ring.DecidableZero),
      Omega.And
        (∀ z : QuadPoly A b c, IsUnit f.ring z →
          Omega.Iff (Equivalent f.ring (observed.readout () ⟨A, relation, b, c, f⟩ z) (QuadPoly.one
              f.ring))
            (Omega.Or
              (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
                (Equivalent f.ring z (ofScalar f.ring s)))
              (Omega.And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero))))
        (Omega.Iff
          (∀ z : QuadPoly A b c, IsUnit f.ring z →
            Omega.Iff (Equivalent f.ring (cayley f z) (QuadPoly.one f.ring))
              (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
                (Equivalent f.ring z (ofScalar f.ring s))))
          (Omega.Not
            (Omega.And (f.ring.eqv f.ring.two f.ring.zero) (f.ring.eqv b f.ring.zero))))

private theorem rejected_law : ¬ arena.Law rejectedCayley := fun h => by
  rcases (h fieldLaws decidableZero).1 gen gen_unit |>.mp ⟨rfl, rfl⟩ with ⟨_, _, scalar⟩ | zero
  · exact Bool.noConfusion scalar.2
  · exact Bool.noConfusion zero.2

def source : Registration arena (type_of% @kernel_iff) where
  actual := actualCayley
  bridge := Iff.rfl
  variation := ⟨@kernel_iff, rejectedCayley, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCayley rejectedCayley rejected_law
  dependence := dependenceCayley

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_iff) (Realization sigCayley) Unit Unit where
  unitName := .str ``kernel_iff "audit"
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
  readout := some (realize sigCayley (fun _ p z => cayley p.2.2.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KernelIff

namespace RangeIff

private abbrev arena : Arena where
  signature := sigCayley
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (_ : f.ring.DecidableZero) (w : QuadPoly A b c),
      Omega.Iff
        (Omega.Exists fun z => Omega.And (IsUnit f.ring z) (Equivalent f.ring (observed.readout ()
            ⟨A, relation, b, c, f⟩ z) w))
        (Omega.And (f.ring.eqv (norm f.ring w) f.ring.one)
          (Omega.Or (IsUnit f.ring (QuadPoly.add f.ring (QuadPoly.one f.ring) w))
            (Omega.And
              (Equivalent f.ring w (QuadPoly.neg f.ring (QuadPoly.one f.ring)))
              (Omega.Or
                (Omega.Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero))
                (f.ring.eqv f.ring.two f.ring.zero)))))

private theorem rejected_law : ¬ arena.Law rejectedCayley := fun h => by
  obtain ⟨_, _, value⟩ := (h fieldLaws decidableZero gen).mpr ⟨rfl, .inl ⟨gen, rfl, rfl⟩⟩
  exact gen_ne value

def source : Registration arena (type_of% @range_iff) where
  actual := actualCayley
  bridge := Iff.rfl
  variation := ⟨@range_iff, rejectedCayley, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCayley rejectedCayley rejected_law
  dependence := dependenceCayley

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@range_iff) (Realization sigCayley) Unit Unit where
  unitName := .str ``range_iff "audit"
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
  readout := some (realize sigCayley (fun _ p z => cayley p.2.2.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RangeIff

namespace SurjectiveIff

private abbrev arena : Arena where
  signature := sigCayley
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (_ : f.ring.DecidableZero),
      Omega.Iff
        (∀ w : QuadPoly A b c, f.ring.eqv (norm f.ring w) f.ring.one →
          Omega.Exists fun z => Omega.And (IsUnit f.ring z) (Equivalent f.ring (observed.readout ()
              ⟨A, relation, b, c, f⟩ z) w))
        (Omega.Or (Omega.Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero))
          (Omega.And (f.ring.eqv f.ring.two f.ring.zero)
            (Omega.Not (Omega.Exists fun s => f.ring.eqv (f.ring.square s) c))))

private theorem rejected_law : ¬ arena.Law rejectedCayley := fun h => by
  obtain ⟨_, _, value⟩ := (h (b := true) (c := true) fieldLaws decidableZero).mpr
    (.inl fun zero => Bool.noConfusion zero) gen rfl
  exact gen_ne value

def source : Registration arena (type_of% @surjective_iff) where
  actual := actualCayley
  bridge := Iff.rfl
  variation := ⟨@surjective_iff, rejectedCayley, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCayley rejectedCayley rejected_law
  dependence := dependenceCayley

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@surjective_iff) (Realization sigCayley) Unit Unit where
  unitName := .str ``surjective_iff "audit"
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
  readout := some (realize sigCayley (fun _ p z => cayley p.2.2.2.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SurjectiveIff

end

end Reg.D5.S3.Algebra.QuadraticNormOne.CayleyKernelRange
