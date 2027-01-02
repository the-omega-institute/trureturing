import D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the functions compared by the two classes, of the evaluation of programs and of
the items of a readout. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines

open _root_.D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Computability
open Omega.Pairing (left right)
open Omega.Computability.Arguments (entry first)

noncomputable section

universe u

/-- The class of all functions is closed under recursion. -/
private theorem every : RecursionClosed (fun _ : Nat → Nat => True) :=
  ⟨trivial, trivial, trivial, trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial⟩

private theorem constant (m : Nat) : PrimitiveRecursive (fun _ => m) :=
  Nat.rec .zero (fun _ ih => .comp .succ ih) m

private abbrev point : Coding PUnit.{u + 1} := ⟨fun _ => 0, fun _ => ⟨⟩, fun _ => rfl⟩

private abbrev sigFunction : Signature :=
  signature (Unit) (fun _ => Nat → Nat)
    (fun _ => Nat → Nat)

private def actualFunction : Realization sigFunction :=
  realize sigFunction (fun _ _ f => f) (fun e => nomatch e)

/-- Every function is replaced by the constant zero. -/
private def rejectedFunction : Realization sigFunction :=
  realize sigFunction (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceFunction : ObservationalDependence sigFunction actualFunction := by
  intro ⟨⟩
  exact ⟨(), fun _ => 0, fun _ => 1, fun h => absurd (congrFun h 0) (by decide)⟩

private abbrev sigOneArgument : Signature :=
  signature (Unit) (fun _ => Nat → Nat)
    (fun _ => (Fin Nat.one → Nat) → Nat)

private def actualOneArgument : Realization sigOneArgument :=
  realize sigOneArgument (fun _ _ f v => f (v first)) (fun e => nomatch e)

/-- Every function of a list of arguments is replaced by the constant zero. -/
private def rejectedOneArgument : Realization sigOneArgument :=
  realize sigOneArgument (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceOneArgument : ObservationalDependence sigOneArgument actualOneArgument :=
  by
  intro ⟨⟩
  exact ⟨(), fun _ => 0, fun _ => 1, fun h => absurd (congrFun h fun _ => 0) (by decide)⟩

private abbrev sigEvaluation : Signature :=
  signature (Unit) (fun _ => Nat)
    (fun _ => Nat)

private def actualEvaluation : Realization sigEvaluation :=
  realize sigEvaluation (fun _ _ n => Program.value (left n) (right n)) (fun e => nomatch e)

/-- Every value is replaced by zero. -/
private def rejectedEvaluation : Realization sigEvaluation :=
  realize sigEvaluation (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceEvaluation : ObservationalDependence sigEvaluation actualEvaluation := by
  intro ⟨⟩
  by_contra same
  exact Program.not_primitiveRecursive_value (.congr (constant (Program.value (left 0) (right 0)))
    fun n => by_contra fun ne => same ⟨(), 0, n, ne⟩)

private abbrev sigItem : Signature :=
  signature (Σ O : Type u, Nat → Option O) (fun _ => Nat)
    (fun p => Option p.1)

private def actualItem : Realization sigItem.{u} :=
  realize sigItem (fun _ q k => q.2 k) (fun e => nomatch e)

/-- Every item is missing. -/
private def rejectedItem : Realization sigItem.{u} :=
  realize sigItem (fun _ _ _ => none) (fun e => nomatch e)

private theorem dependenceItem : ObservationalDependence sigItem.{u} actualItem := by
  intro ⟨⟩
  exact ⟨⟨PUnit, fun k => if k = 0 then some ⟨⟩ else none⟩, 0, 1, fun h => nomatch h⟩

namespace LeastClosedClasses

private abbrev arena : Arena where
  signature := sigFunction
  Law observed := ∀ (f : Omega.Nat → Omega.Nat),
      Omega.And
        (Omega.Iff (PrimitiveRecursive f)
          (∀ C : (Omega.Nat → Omega.Nat) → Prop, RecursionClosed C → C (observed.readout () () f)))
        (Omega.Iff (Recursive f)
          (∀ C : (Omega.Nat → Omega.Nat) → Prop, SearchClosed C → C f))

private theorem rejected_law : ¬ arena.Law rejectedFunction := fun h =>
  Program.not_primitiveRecursive_value ((h _).1.mpr fun _ closed => closed.zero)

def source : Registration arena (type_of% @least_closed_classes) where
  actual := actualFunction
  bridge := Iff.rfl
  variation := ⟨@least_closed_classes, rejectedFunction, rejected_law⟩
  sensitivity := sensitivity arena.Law actualFunction rejectedFunction rejected_law
  dependence := dependenceFunction

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@least_closed_classes) (Realization sigFunction) Unit Unit where
  unitName := .str ``least_closed_classes "audit"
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
  readout := some (realize sigFunction (fun _ _ f => f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeastClosedClasses

namespace UsualDefinitionsAgree

private abbrev arena : Arena where
  signature := sigOneArgument
  Law observed :=
      Omega.And
        (∀ f : Omega.Nat → Omega.Nat, Omega.And
          (Omega.Iff (PrimitiveRecursive f)
            (PrimitiveRecursiveIn Omega.Nat.one (observed.readout () () f)))
          (Omega.Iff (Recursive f) (RecursiveIn Omega.Nat.one (fun v => f (v first)))))
        (∀ (n : Omega.Nat) (f : (Omega.Fin n → Omega.Nat) → Omega.Nat), Omega.And
          (Omega.Iff (PrimitiveRecursiveIn n f)
            (Omega.And (PrimitiveRecursive (fun c => f (fun i => entry c i.val)))
              (∀ v w, (∀ i, Omega.Eq (v i) (w i)) → Omega.Eq (f v) (f w))))
          (Omega.Iff (RecursiveIn n f)
            (Omega.And (Recursive (fun c => f (fun i => entry c i.val)))
              (∀ v w, (∀ i, Omega.Eq (v i) (w i)) → Omega.Eq (f v) (f w)))))

private theorem rejected_law : ¬ arena.Law rejectedOneArgument := fun h =>
  Program.not_primitiveRecursive_value ((h.1 _).1.mpr
    ((usual_definitions_agree.1 fun _ => 0).1.mp .zero))

def source : Registration arena (type_of% @usual_definitions_agree) where
  actual := actualOneArgument
  bridge := Iff.rfl
  variation := ⟨@usual_definitions_agree, rejectedOneArgument, rejected_law⟩
  sensitivity := sensitivity arena.Law actualOneArgument rejectedOneArgument rejected_law
  dependence := dependenceOneArgument

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@usual_definitions_agree) (Realization sigOneArgument) Unit Unit where
  unitName := .str ``usual_definitions_agree "audit"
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
  readout := some (realize sigOneArgument (fun _ _ f v => f (v first)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UsualDefinitionsAgree

namespace EvaluationSeparatesClasses

private abbrev arena : Arena where
  signature := sigEvaluation
  Law observed :=
      Omega.And (∀ f : Omega.Nat → Omega.Nat, PrimitiveRecursive f → Recursive f)
        (Omega.And
          (∀ f : Omega.Nat → Omega.Nat, Omega.Iff (PrimitiveRecursive f)
            (Omega.Exists (fun e => ∀ x, Omega.Eq (Program.value e x) (f x))))
          (Omega.And (Recursive (fun n => Program.value (left n) (right n)))
            (Omega.Not (PrimitiveRecursive (fun n => observed.readout () () n)))))

private theorem rejected_law : ¬ arena.Law rejectedEvaluation := fun h => h.2.2.2 .zero

def source : Registration arena (type_of% @evaluation_separates_classes) where
  actual := actualEvaluation
  bridge := Iff.rfl
  variation := ⟨@evaluation_separates_classes, rejectedEvaluation, rejected_law⟩
  sensitivity := sensitivity arena.Law actualEvaluation rejectedEvaluation rejected_law
  dependence := dependenceEvaluation

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluation_separates_classes) (Realization sigEvaluation) Unit Unit where
  unitName := .str ``evaluation_separates_classes "audit"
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
  readout := some (realize sigEvaluation (fun _ _ n => Program.value (left n) (right n)) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvaluationSeparatesClasses

namespace EffectiveReadoutsIff

private abbrev arena : Arena where
  signature := sigItem.{u}
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : RecursionClosed C) {O : Type u}
      (o : Coding O) (r : Omega.Nat → Omega.Option O),
      Omega.Iff
        (Omega.Exists (fun S : Type => Omega.Exists (fun M : Machine O S =>
          Omega.And (M.Effective C o) (∀ k, Omega.Eq (M.readout k) (observed.readout () ⟨O, r⟩
            k)))))
        (Omega.And (Computable C Coding.nat o.option r)
          (Omega.And (Omega.Not (Omega.Eq (r Omega.Nat.zero) Omega.Option.none))
            (∀ k, Omega.Eq (r k) Omega.Option.none → Omega.Eq (r k.succ) Omega.Option.none)))

private theorem rejected_law : ¬ arena.{u}.Law rejectedItem.{u} := fun h => by
  obtain ⟨S, M, effective, missing⟩ := (h every point.{u} fun _ => some PUnit.unit).mpr
    ⟨⟨fun _ => point.{u}.option.code (some ⟨⟩), trivial, fun _ => rfl⟩, (fun e => nomatch e),
      fun _ e => nomatch e⟩
  exact ((effective_readouts_iff every point.{u} fun _ => none).mp ⟨S, M, effective, missing⟩).2.1
    rfl

def source : Registration arena.{u} (type_of% @effective_readouts_iff.{u}) where
  actual := actualItem
  bridge := Iff.rfl
  variation := ⟨@effective_readouts_iff, rejectedItem, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualItem rejectedItem rejected_law
  dependence := dependenceItem

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@effective_readouts_iff.{u}) (Realization sigItem.{u}) Unit Unit where
  unitName := .str ``effective_readouts_iff "audit"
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
  readout := some (realize sigItem (fun _ q k => q.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
    definition := none
    coordinates := #[2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EffectiveReadoutsIff

end

end Reg.D5.S3.Combinatorics.AutomataCircuits.EffectiveMachines
