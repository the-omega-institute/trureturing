import D5.S3.Algebra.QuadraticNormOne.CayleyQuotient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic
import OmegaMath.Algebra.QuadraticExt.CayleyCharTwo

/-! Observations of the norm and of the Cayley map. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.QuadraticNormOne.CayleyQuotient

open _root_.D5.S3.Algebra.QuadraticNormOne.CayleyQuotient
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FieldOps QuadPoly)
open Omega.QuadPoly.CharTwo (field fieldLaws decidableZero)
open Omega.QuadPoly (Equivalent IsUnit norm conj cayley discriminant generatorGap scale)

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

private abbrev sigNorm : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : A, Σ _ : A, FieldOps A relation)
    (fun p => QuadPoly p.1 p.2.2.1 p.2.2.2.1) (fun p => p.1)

private def actualNorm : Realization sigNorm :=
  realize sigNorm (fun _ p z => norm p.2.2.2.2.ring z) (fun e => nomatch e)

/-- Every norm is replaced by zero. -/
private def rejectedNorm : Realization sigNorm :=
  realize sigNorm (fun _ p _ => p.2.2.2.2.ring.zero) (fun e => nomatch e)

private theorem dependenceNorm : ObservationalDependence sigNorm actualNorm := by
  intro _
  exact ⟨params, QuadPoly.zero field.ring, one, fun h => Bool.noConfusion h⟩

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

namespace UnitsAndNormOne

private abbrev arena : Arena where
  signature := sigNorm
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (z : QuadPoly A b c),
      Omega.And
        (Omega.Iff (IsUnit f.ring z)
          (Omega.Not (f.ring.eqv (observed.readout () ⟨A, relation, b, c, f⟩ z) f.ring.zero)))
        (Omega.Iff (f.ring.eqv (norm f.ring z) f.ring.one)
          (Equivalent f.ring (QuadPoly.mul f.ring z (conj f.ring z)) (QuadPoly.one f.ring)))

private theorem rejected_law : ¬ arena.Law rejectedNorm := fun h =>
  (h fieldLaws one).1.mp one_unit rfl

def source : Registration arena (type_of% @units_and_norm_one) where
  actual := actualNorm
  bridge := Iff.rfl
  variation := ⟨@units_and_norm_one, rejectedNorm, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNorm rejectedNorm rejected_law
  dependence := dependenceNorm

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@units_and_norm_one) (Realization sigNorm) Unit Unit where
  unitName := .str ``units_and_norm_one "audit"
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
  readout := some (realize sigNorm (fun _ p z => norm p.2.2.2.2.ring z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.QuadraticNormOne.CayleyQuotient
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnitsAndNormOne

namespace Quotient

private abbrev arena : Arena where
  signature := sigCayley
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {b c : A} {f : FieldOps A relation}
      (_ : f.Laws) (_ : Omega.Not (f.ring.eqv (discriminant f.ring b c) f.ring.zero)),
      Omega.And
        (∀ z : QuadPoly A b c, IsUnit f.ring z →
          Omega.And (f.ring.eqv (norm f.ring (cayley f z)) f.ring.one)
            (Equivalent f.ring (QuadPoly.mul f.ring (observed.readout () ⟨A, relation, b, c, f⟩ z)
                (conj f.ring z)) z))
        (Omega.And
          (∀ z w : QuadPoly A b c, IsUnit f.ring z → IsUnit f.ring w →
            Equivalent f.ring (cayley f (QuadPoly.mul f.ring z w))
              (QuadPoly.mul f.ring (cayley f z) (cayley f w)))
          (Omega.And
            (∀ z w : QuadPoly A b c, IsUnit f.ring z → IsUnit f.ring w →
              Omega.Iff (Equivalent f.ring (cayley f z) (cayley f w))
                (Omega.Exists fun s => Omega.And (Omega.Not (f.ring.eqv s f.ring.zero))
                  (Equivalent f.ring z (scale f.ring s w))))
            (Omega.And
              (f.ring.DecidableZero → ∀ w : QuadPoly A b c,
                f.ring.eqv (norm f.ring w) f.ring.one →
                  Omega.Exists fun z => Omega.And (IsUnit f.ring z)
                    (Equivalent f.ring (cayley f z) w))
              (Omega.And
                (∀ w : QuadPoly A b c, f.ring.eqv (norm f.ring w) f.ring.one →
                  Omega.Not (Equivalent f.ring w (QuadPoly.neg f.ring (QuadPoly.one f.ring))) →
                    Omega.And (IsUnit f.ring (QuadPoly.add f.ring (QuadPoly.one f.ring) w))
                      (Equivalent f.ring
                        (cayley f (QuadPoly.add f.ring (QuadPoly.one f.ring) w)) w))
                (Omega.And (IsUnit f.ring (generatorGap (b := b) (c := c) f.ring))
                  (Equivalent f.ring (cayley f (generatorGap (b := b) (c := c) f.ring))
                    (QuadPoly.neg f.ring (QuadPoly.one f.ring))))))))

private theorem rejected_law : ¬ arena.Law rejectedCayley := fun h =>
  Bool.noConfusion ((h fieldLaws (b := true) (c := true) fun zero => Bool.noConfusion zero).1
    gen gen_unit).2.1

def source : Registration arena (type_of% @cayley_quotient) where
  actual := actualCayley
  bridge := Iff.rfl
  variation := ⟨@cayley_quotient, rejectedCayley, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCayley rejectedCayley rejected_law
  dependence := dependenceCayley

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cayley_quotient) (Realization sigCayley) Unit Unit where
  unitName := .str ``cayley_quotient "audit"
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
    owner := `D5.S3.Algebra.QuadraticNormOne.CayleyQuotient
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Quotient

end

end Reg.D5.S3.Algebra.QuadraticNormOne.CayleyQuotient
