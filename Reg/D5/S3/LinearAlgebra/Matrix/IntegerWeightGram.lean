import D5.S3.LinearAlgebra.Matrix.IntegerWeightGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ordered ring in which the form at integer weights is computed. The rejected
realization has the product zero. The criterion for two separate bounds is not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.IntegerWeightGram

open _root_.D5.S3.LinearAlgebra.Matrix.IntegerWeightGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio CommRingOps OrderedRingOps intOrdered intOrderedLaws rationalRing)
open Omega.OrderedRingOps (gramValue)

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

namespace EqualBoundIff

private abbrev arena : Arena where
  signature := sig
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}
      (_ : o.Laws) (B : Omega.Int) (_ : Omega.Int.zero.lt B) (a b : A),
      Omega.Iff
        (∀ p q h : Omega.Int, (intOrdered.abs p).le B → (intOrdered.abs q).le B →
          (intOrdered.abs h).le B → o.le o.ring.zero
            (gramValue (observed.readout () ⟨A, relation⟩ o).ring a b (o.ring.intCast p)
                (o.ring.intCast q) (o.ring.intCast h)))
        (Omega.And
          (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast B))
            (o.abs (o.ring.sub a b))) o.ring.one)
          (Omega.And
            (o.le (o.ring.mul (o.ring.intCast B) (o.abs (o.ring.sub a b)))
              (o.ring.sub o.ring.one (o.min a b)))
            (o.le (o.ring.mul (o.ring.intCast B) (o.abs (o.ring.sub a b)))
              (o.ring.add o.ring.one (o.max a b)))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (int_le ((h intOrderedLaws 1 (show (0 : Int) < 1 by decide) (1 : Int) (-1)).mp
      fun _ _ _ _ _ _ => show (0 : Int) ≤ 0 from Int.le_refl 0).1) (by decide)

def source : Registration arena (type_of% @equal_bound_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equal_bound_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equal_bound_iff) (Realization sig) Unit Unit where
  unitName := .str ``equal_bound_iff "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.IntegerWeightGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "body", "body", "arg", "fn", "fn", "fn", "fn", "fn",
        "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqualBoundIff

namespace EqualBoundDifferenceIff

private abbrev arena : Arena where
  signature := sig
  Law observed := ∀ {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}
      (_ : o.Laws) (B : Omega.Int) (_ : Omega.Int.zero.lt B) (d : A),
      Omega.Iff
        (Omega.Exists fun a : A => Omega.Exists fun b : A =>
          Omega.And (Omega.And (o.le o.ring.zero a) (o.le a o.ring.one))
            (Omega.And (Omega.And (o.le o.ring.zero b) (o.le b o.ring.one))
              (Omega.And (o.ring.eqv (o.abs (o.ring.sub a b)) d)
                (∀ p q h : Omega.Int, (intOrdered.abs p).le B → (intOrdered.abs q).le B →
                  (intOrdered.abs h).le B → o.le o.ring.zero
                    (gramValue (observed.readout () ⟨A, relation⟩ o).ring a b (o.ring.intCast p)
                        (o.ring.intCast q)
                      (o.ring.intCast h))))))
        (Omega.And (o.le o.ring.zero d)
          (o.le (o.ring.mul (o.ring.mul o.ring.two (o.ring.intCast B)) d) o.ring.one))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (int_le ((h intOrderedLaws 1 (show (0 : Int) < 1 by decide) (1 : Int)).mp
      ⟨(1 : Int), (0 : Int), ⟨show (0 : Int) ≤ 1 by decide, show (1 : Int) ≤ 1 by decide⟩,
        ⟨show (0 : Int) ≤ 0 by decide, show (0 : Int) ≤ 1 by decide⟩, rfl,
        fun _ _ _ _ _ _ => show (0 : Int) ≤ 0 from Int.le_refl 0⟩).2) (by decide)

def source : Registration arena (type_of% @equal_bound_difference_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equal_bound_difference_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equal_bound_difference_iff) (Realization sig) Unit Unit where
  unitName := .str ``equal_bound_difference_iff "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.IntegerWeightGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "arg", "body", "arg", "arg", "arg", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "fn", "fn", "fn", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqualBoundDifferenceIff

end

end Reg.D5.S3.LinearAlgebra.Matrix.IntegerWeightGram
