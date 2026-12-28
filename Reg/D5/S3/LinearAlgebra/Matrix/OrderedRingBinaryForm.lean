import D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ordered ring in which the form or its discriminant is computed. The rejected
realization has the product zero. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm

open _root_.D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio CommRingOps OrderedRingOps intOrdered intOrderedLaws rationalRing)
open Omega.OrderedRingOps (binaryForm discriminant)

noncomputable section

private theorem int_le {a b : Int} (h : intOrdered.le a b) : a ≤ b := h

private abbrev sig : Signature :=
  signature (Σ A : Type, A → A → Prop)
    (fun p => OrderedRingOps p.1 p.2) (fun p => OrderedRingOps p.1 p.2)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig
    (fun _ _ o => ⟨⟨o.ring.constant, o.ring.add, fun _ _ => o.ring.zero, o.ring.neg⟩, o.le,
        o.leTest⟩)
    (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨⟨Int, @Omega.Eq Int⟩, intOrdered, ⟨⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩,
    intOrdered.le, intOrdered.leTest⟩, fun h => absurd (show (1 : Int) = 0 from
    congrArg (fun o : OrderedRingOps Int (@Omega.Eq Int) => o.ring.constant true) h) (by decide)⟩

namespace NonnegativeIffDiscriminant

private abbrev arena : Arena where
  signature := sig
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}
      (_ : o.Laws) {a : A} (_ : o.lt o.ring.zero a) (b c : A),
      Omega.Iff (∀ x y : A, o.le o.ring.zero (binaryForm o.ring a b c x y))
        (o.le (discriminant (observed.readout () ⟨A, relation⟩ o).ring a b c) o.ring.zero)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (int_le ((h intOrderedLaws (a := (1 : Int)) (show ¬ (1 : Int) ≤ 0 by decide) 3 1).mpr
    (show (0 : Int) ≤ 0 from Int.le_refl 0) 1 (-1))) (by decide)

def source : Registration arena (type_of% @nonnegative_iff_discriminant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonnegative_iff_discriminant, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nonnegative_iff_discriminant) (Realization sig) Unit Unit where
  unitName := .str ``nonnegative_iff_discriminant "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn",
        "arg", "fn", "fn", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NonnegativeIffDiscriminant

namespace NonnegativeIffCoefficients

private abbrev arena : Arena where
  signature := sig
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}
      (_ : o.Laws) (a b c : A),
      Omega.Iff (∀ x y : A, o.le o.ring.zero (binaryForm (observed.readout () ⟨A, relation⟩ o).ring
          a b c x y))
        (Omega.And (o.le o.ring.zero a)
          (Omega.And (o.le o.ring.zero c)
            (o.le (o.ring.square b)
              (o.ring.mul (o.ring.mul (o.ring.add o.ring.two o.ring.two) a) c))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (int_le ((h intOrderedLaws (-1 : Int) 0 0).mp fun _ _ =>
    show (0 : Int) ≤ 0 from Int.le_refl 0).1) (by decide)

def source : Registration arena (type_of% @nonnegative_iff_coefficients) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonnegative_iff_coefficients, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nonnegative_iff_coefficients) (Realization sig) Unit Unit where
  unitName := .str ``nonnegative_iff_coefficients "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "arg", "fn", "fn", "fn", "fn", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NonnegativeIffCoefficients

end

end Reg.D5.S3.LinearAlgebra.Matrix.OrderedRingBinaryForm
