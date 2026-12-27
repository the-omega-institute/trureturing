import D5.S3.Observer.Dynamics.AffineSensitiveSupport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

open _root_.D5.S3.Observer.Dynamics.AffineSensitiveSupport
open _root_.D5.S3.Algebra.FiniteRings.AffineOppositeRecovery (Family evaluate)
open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.CoordinateAffineQuery (coordinateAffineMaps)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Separation.CapacitySensitiveSupport (sensitive)
open _root_.D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality (runWord)
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

namespace Reg.D5.S3.Observer.Dynamics.AffineSensitiveSupport

noncomputable section
universe u v w

private abbrev Index := ULift.{u} Bool
private abbrev Scalar := ULift.{v} ℚ
private abbrev Label := ULift.{w} ℚ

private def sample (x : Index.{u} → Scalar.{v}) : Label.{w} :=
  ULift.up (x (ULift.up false)).down

namespace Action

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Σ K : Type v, Σ _ : Type w, Field K
private abbrev State (p : Params.{u,v,w}) := p.1 → p.2.1
set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v,w} State State

private def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig.{u,v,w} :=
  realize sig (fun _ p _ => letI : Field p.2.1 := p.2.2.2; 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law Q := ∀ {I : Type u} {K : Type v} {Y : Type w} [fK : Field K] [Finite I]
    (r : (I → K) → Y) (x y : I → K),
    ((∀ F : Family I K, r (evaluate F (Q.readout () ⟨I, K, Y, fK⟩ x)) = r (evaluate F y)) ↔
      ∀ i ∈ sensitive r, x i = y i) ∧
    ((∀ word : List (Family I K), r (runWord evaluate word x) = r (runWord evaluate word y)) ↔
      ∀ i ∈ sensitive r, x i = y i)

private theorem bad : ¬ arena.{u,v,w}.Law rejected.{u,v,w} := by
  intro h
  have hb := (h sample.{u,v,w} (1 : Index.{u} → Scalar.{v}) 0).1.mp (fun _ => rfl)
  have hs : ULift.up false ∈ sensitive sample.{u,v,w} := by
    refine ⟨0, Function.update 0 (ULift.up false) 1, ?_, ?_⟩
    · intro j hj
      simp [Function.update_of_ne hj]
    · simp [sample]
  exact one_ne_zero (hb (ULift.up false) hs)

def source : Registration arena.{u,v,w} (type_of% @action_word_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨action_word_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨⟨Index.{u}, Scalar.{v}, Label.{w}, inferInstance⟩, 0, 1, zero_ne_one⟩


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@action_word_iff.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``action_word_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Dynamics.AffineSensitiveSupport
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Action

namespace Stability

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Σ _ : Type v, Type w
private abbrev State (p : Params.{u,v,w}) := Submonoid (Function.End (p.1 → p.2.1))
set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v,w} State State

private def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ _ M => M) (fun e => nomatch e)

private def rejected : Realization sig.{u,v,w} :=
  realize sig (fun _ _ _ => ⊥) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law Q := ∀ {I : Type u} {K : Type v} {Y : Type w} [Field K] [Finite I]
    (r : (I → K) → Y) (M : Submonoid (Function.End (I → K)))
    (_hM : coordinateAffineMaps ⊆ (M : Set (Function.End (I → K)))),
    (∀ f ∈ (Q.readout () ⟨I, K, Y⟩ M), Function.FactorsThrough (r ∘ f) r) ↔
      ∃ label : (sensitive r → K) → Y, Function.Injective label ∧
        r = label ∘ (fun x i => x i.val) ∧
        ∀ f ∈ M, Function.FactorsThrough (fun (x : I → K) (i : sensitive r) => f x i.val)
          (fun (x : I → K) (i : sensitive r) => x i.val)

private abbrev All := (⊤ : Submonoid (Function.End (Index.{u} → Scalar.{v})))

private theorem bad : ¬ arena.{u,v,w}.Law rejected.{u,v,w} := by
  intro h
  have compatible : coordinateAffineMaps ⊆ (All.{u,v} : Set (Function.End (Index.{u} → Scalar.{v}))) := Set.subset_univ _
  have hx := (h sample.{u,v,w} All.{u,v} compatible).mp (by
    intro f hf
    have hf' : f = 1 := hf
    subst f
    intro a b hEq
    exact hEq)
  let swap : Function.End (Index.{u} → Scalar.{v}) := fun x i => x ⟨!i.down⟩
  have stable := (stable_iff sample.{u,v,w} All.{u,v} compatible).mpr hx
  have contra := stable
    swap (by simp [All]) (a := (0 : Index.{u} → Scalar.{v}))
    (b := Function.update 0 (ULift.up true) 1) (by simp [sample])
  simp [sample, swap, Function.comp_def] at contra

def source : Registration arena.{u,v,w} (type_of% @stable_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨stable_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨Index.{u}, Scalar.{v}, Label.{w}⟩, ⊥, ⊤, ?_⟩
    intro he
    let reset : Function.End (Index.{u} → Scalar.{v}) := fun _ => 0
    have hm : reset ∈ All.{u,v} := by simp [All]
    change (⊥ : Submonoid (Function.End (Index.{u} → Scalar.{v}))) = All.{u,v} at he
    rw [← he] at hm
    have eq : reset = 1 := hm
    exact zero_ne_one (congrFun (congrFun eq 1) (ULift.up false))


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_iff.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``stable_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Dynamics.AffineSensitiveSupport
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "domain", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Stability
end
end Reg.D5.S3.Observer.Dynamics.AffineSensitiveSupport
