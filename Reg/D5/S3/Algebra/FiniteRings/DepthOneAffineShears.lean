import D5.S3.Algebra.FiniteRings.DepthOneAffineShears
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

open _root_.D5.S3.Algebra.FiniteRings.DepthOneAffineShears
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

namespace Reg.D5.S3.Algebra.FiniteRings.DepthOneAffineShears

noncomputable section
universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ _ : Type u, Σ _ : Type v, Type w
private abbrev Graph (p : Params.{u,v,w}) := p.2.1 → Finset p.1

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v,w} Graph Graph

private def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ _ N => N) (fun e => nomatch e)

private def rejected : Realization sig.{u,v,w} :=
  realize sig (fun _ _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law Q := ∀ {U : Type u} {V : Type v} {K : Type w} [Field K] (N : V → Finset U),
    Function.Injective (evaluate (K := K) N) ∧
      (Finite (Edge N) →
        (generated (K := K) (Q.readout () ⟨U, V, K⟩ N) : Set (Function.End (State U V K))) =
          Set.range (evaluate N))

private abbrev Source := ULift.{u} Unit
private abbrev Target := ULift.{v} Unit
private abbrev Scalar := ULift.{w} ℚ
private abbrev oneEdge : Target.{v} → Finset Source.{u} := fun _ => {ULift.up ()}
private abbrev noEdges : Target.{v} → Finset Source.{u} := fun _ => ∅

private def once : Parameters (K := Scalar.{w}) oneEdge.{u,v} := ⟨1, 1, 1, 0, 0⟩

private theorem bad : ¬ arena.{u,v,w}.Law rejected.{u,v,w} := by
  intro h
  have eq := (@h Source.{u} Target.{v} Scalar.{w} _ oneEdge.{u,v}).2 inferInstance
  change (generated (K := Scalar.{w}) noEdges.{u,v} : Set (Function.End (State Source.{u} Target.{v} Scalar.{w}))) =
    Set.range (evaluate oneEdge.{u,v}) at eq
  have hm : evaluate oneEdge.{u,v} once.{u,v,w} ∈
      (generated (K := Scalar.{w}) noEdges.{u,v} : Set (Function.End (State Source.{u} Target.{v} Scalar.{w}))) := by
    rw [eq]
    exact ⟨once.{u,v,w}, rfl⟩
  rw [(normal_form (K := Scalar.{w}) noEdges.{u,v}).2 inferInstance] at hm
  obtain ⟨q, hq⟩ := hm
  have hz := congrFun (congrArg Prod.snd (congrFun hq (0, 0))) (ULift.up ())
  have ho := congrFun (congrArg Prod.snd (congrFun hq (1, 0))) (ULift.up ())
  simp [evaluate, once] at hz ho
  exact zero_ne_one (hz.symm.trans ho)

def source : Registration arena.{u,v,w} (type_of% @normal_form.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨normal_form, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨Source.{u}, Target.{v}, Scalar.{w}⟩, noEdges.{u,v}, oneEdge.{u,v}, ?_⟩
    intro eq
    have eq' := congrFun eq (ULift.up ())
    change (∅ : Finset Source.{u}) = {ULift.up ()} at eq'
    exact Finset.empty_ne_singleton (ULift.up ()) eq'

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normal_form.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``normal_form "audit"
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
    owner := `D5.S3.Algebra.FiniteRings.DepthOneAffineShears
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Algebra.FiniteRings.DepthOneAffineShears
