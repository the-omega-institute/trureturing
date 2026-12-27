import D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the trace at the identity. The statements on two operators with equal traces and
on the sums of transpositions are not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces

open _root_.D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega

noncomputable section

private abbrev sigTrace : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Σ _ : A, A)
    (fun p => p.1) (fun p => p.1)

private def actualTrace : Realization sigTrace :=
  realize sigTrace (fun _ q w => ThreeTraces.atOne q.2.2.1 q.2.2.2.1 q.2.2.2.2 w) (fun e => nomatch
    e)

/-- Every trace at the identity is replaced by zero. -/
private def rejectedTrace : Realization sigTrace :=
  realize sigTrace (fun _ q _ => q.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceTrace : ObservationalDependence sigTrace actualTrace := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, (0 : Int), (0 : Int)⟩, (0 : Int), (1 : Int), fun h =>
    absurd (show (0 : Int) = 2 from h) (by decide)⟩

private abbrev sigSumTrace : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Σ _ : A, Σ _ : A,
    A)
    (fun p => p.1) (fun p => p.1)

private def actualSumTrace : Realization sigSumTrace :=
  realize sigSumTrace (fun _ q t =>
    ThreeTraces.atOne q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 (q.2.2.1.add q.2.2.2.2.2 t)) (fun e => nomatch
      e)

/-- Every trace at the identity is replaced by zero. -/
private def rejectedSumTrace : Realization sigSumTrace :=
  realize sigSumTrace (fun _ q _ => q.2.2.1.zero) (fun e => nomatch e)

private theorem dependenceSumTrace : ObservationalDependence sigSumTrace actualSumTrace := by
  intro ⟨⟩
  exact ⟨⟨Int, @Omega.Eq Int, intRing, (0 : Int), (0 : Int), (0 : Int)⟩, (0 : Int), (1 : Int), fun
    h =>
    absurd (show (0 : Int) = 2 from h) (by decide)⟩

namespace BlockMomentsFromThreeTraces

private abbrev arena : Arena where
  signature := sigTrace
  Law observed := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (a b w : A),
      Omega.And
        (r.eqv (r.sub (observed.readout () ⟨A, relation, r, a, b⟩ w) (ThreeTraces.atCycle r a b w))
          (ThreeTraces.thrice r w))
        (Omega.And
          (r.eqv
            (r.add (r.add (ThreeTraces.atOne r a b w)
                (r.add (ThreeTraces.atCycle r a b w) (ThreeTraces.atCycle r a b w)))
              (ThreeTraces.thrice r (ThreeTraces.atSwap r a b)))
            (ThreeTraces.thrice r (r.add a a)))
          (r.eqv
            (r.sub (r.add (ThreeTraces.atOne r a b w)
                (r.add (ThreeTraces.atCycle r a b w) (ThreeTraces.atCycle r a b w)))
              (ThreeTraces.thrice r (ThreeTraces.atSwap r a b)))
            (ThreeTraces.thrice r (r.add b b))))

private theorem rejected_law : ¬ arena.Law rejectedTrace := fun h =>
  absurd (show (1 : Int) = 3 from (h intRing intRingLaws (0 : Int) (0 : Int) (1 : Int)).1) (by
    decide)

def source : Registration arena (type_of% @block_moments_from_three_traces) where
  actual := actualTrace
  bridge := Iff.rfl
  variation := ⟨@block_moments_from_three_traces, rejectedTrace, rejected_law⟩
  sensitivity := sensitivity arena.Law actualTrace rejectedTrace rejected_law
  dependence := dependenceTrace

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@block_moments_from_three_traces) (Realization sigTrace) Unit Unit where
  unitName := .str ``block_moments_from_three_traces "audit"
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
  readout := some (realize sigTrace (fun _ q w => ThreeTraces.atOne q.2.2.1 q.2.2.2.1 q.2.2.2.2 w)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces
    definition := none
    coordinates := #[0, 1, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BlockMomentsFromThreeTraces

namespace BlockDiscriminantFromTraces

private abbrev arena : Arena where
  signature := sigSumTrace
  Law observed := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (a b s t : A),
      r.eqv
        (r.sub
          (ThreeTraces.thrice r (r.add
            (r.sub (ThreeTraces.atOne r (r.square a) (r.square b) (r.add (r.square s) (r.square t)))
              (ThreeTraces.atCycle r (r.square a) (r.square b) (r.add (r.square s) (r.square t))))
            (r.sub (ThreeTraces.atOne r (r.square a) (r.square b) (r.add (r.square s) (r.square t)))
              (ThreeTraces.atCycle r (r.square a) (r.square b) (r.add (r.square s) (r.square t))))))
          (r.square (r.sub (observed.readout () ⟨A, relation, r, a, b, s⟩ t)
            (ThreeTraces.atCycle r a b (r.add s t)))))
        (ThreeTraces.thrice r (ThreeTraces.thrice r (r.square (r.sub s t))))

private theorem rejected_law : ¬ arena.Law rejectedSumTrace := fun h =>
  absurd (show (17 : Int) = 9 from h intRing intRingLaws (0 : Int) (0 : Int) (1 : Int) (0 : Int))
    (by decide)

def source : Registration arena (type_of% @block_discriminant_from_traces) where
  actual := actualSumTrace
  bridge := Iff.rfl
  variation := ⟨@block_discriminant_from_traces, rejectedSumTrace, rejected_law⟩
  sensitivity := sensitivity arena.Law actualSumTrace rejectedSumTrace rejected_law
  dependence := dependenceSumTrace

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@block_discriminant_from_traces) (Realization sigSumTrace) Unit Unit where
  unitName := .str ``block_discriminant_from_traces "audit"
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
  readout := some (realize sigSumTrace (fun _ q t =>
    ThreeTraces.atOne q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 (q.2.2.1.add q.2.2.2.2.2 t)) (fun e => nomatch
      e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces
    definition := none
    coordinates := #[0, 1, 2, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BlockDiscriminantFromTraces

end

end Reg.D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces
