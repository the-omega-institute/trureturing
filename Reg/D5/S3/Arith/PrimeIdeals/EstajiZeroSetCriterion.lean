import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion

/-! The readout takes a finite family of continuous functions to the intersection of
its principal ideals. The original law tests the z-closure after intersecting with
the given z-ideal. -/

open scoped Topology
open LeanInformationAudit
open _root_.D5.S3.Arith.PrimeIdeals.EstajiProblem61Refutation (IsZIdeal zeroSet)
open _root_.D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion

noncomputable section

universe u

abbrev Params := Σ X : Type u, Σ _ : TopologicalSpace X, ℕ

abbrev signature : Signature where
  Params := Params.{u}
  State p := Fin p.2.2 → @ContinuousMap p.1 ℝ p.2.1 inferInstance
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Ideal (@ContinuousMap p.1 ℝ p.2.1 inferInstance)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p f =>
    letI := p.2.1
    ⨅ i, Ideal.span ({f i} : Set C(p.1, ℝ))) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ =>
    letI := p.2.1
    (⊤ : Ideal C(p.1, ℝ))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {X : Type u} [t : TopologicalSpace X] {k : ℕ}
      (Q : Ideal C(X, ℝ)) (_hQ : IsZIdeal Q) (f : Fin k → C(X, ℝ)),
    Set.ofPred (fun h : C(X, ℝ) =>
      ∃ g ∈ Q ⊓ r.readout () ⟨X, t, k⟩ f, zeroSet g ⊆ zeroSet h) =
        (Q : Set C(X, ℝ)) ↔
      (⋃ i, zeroSet (f i)) ⊆ {x | ∀ h ∈ Q, x ∈ zeroSet h}

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro law
  let Y := ULift.{u} Unit
  let inst : TopologicalSpace Y := ⊥
  let Q : Ideal C(Y, ℝ) := ⊤
  let f : Fin 1 → C(Y, ℝ) := fun _ => 0
  let x : Y := ⟨()⟩
  have hQ : IsZIdeal Q := by
    intro g h hg hz
    simp [Q]
  have equal : Set.ofPred (fun h : C(Y, ℝ) =>
      ∃ g ∈ Q ⊓ rejected.{u}.readout () ⟨Y, inferInstance, 1⟩ f,
        zeroSet g ⊆ zeroSet h) = (Q : Set C(Y, ℝ)) := by
    ext h
    constructor
    · rintro ⟨g, hg, _⟩
      exact (Ideal.mem_inf.mp hg).1
    · intro hh
      exact ⟨h, Ideal.mem_inf.mpr ⟨hh, show h ∈ (⊤ : Ideal C(Y, ℝ)) from Submodule.mem_top⟩, fun _ hx => hx⟩
  have hx : x ∈ ⋃ i, zeroSet (f i) :=
    Set.mem_iUnion.mpr ⟨0, ContinuousMap.zero_apply x⟩
  have hz := (law Q hQ f).mp equal hx (1 : C(Y, ℝ)) (by simp [Q])
  change (1 : C(Y, ℝ)) x = 0 at hz
  rw [ContinuousMap.one_apply] at hz
  exact one_ne_zero hz

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  let Y := ULift.{u} Unit
  let inst : TopologicalSpace Y := ⊥
  let p : Params.{u} := ⟨Y, inferInstance, 1⟩
  refine ⟨p, (fun _ => 0), (fun _ => 1), ?_⟩
  intro equal
  have hone : (1 : C(Y, ℝ)) ∈ actual.{u}.readout role p (fun _ => 1) := by
    change (1 : C(Y, ℝ)) ∈ ⨅ _ : Fin 1, Ideal.span ({1} : Set C(Y, ℝ))
    exact Ideal.mem_iInf.mpr fun _ => Ideal.mem_span_singleton_self _
  rw [← equal] at hone
  change (1 : C(Y, ℝ)) ∈ ⨅ _ : Fin 1, Ideal.span ({0} : Set C(Y, ℝ)) at hone
  have hmem := Ideal.mem_iInf.mp hone (0 : Fin 1)
  rw [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hmem
  have h := congrArg (fun f : C(Y, ℝ) => f (⟨()⟩ : Y)) hmem
  exact one_ne_zero (by simpa only [ContinuousMap.one_apply, ContinuousMap.zero_apply] using h)

def family : Registration arena.{u}
    (type_of% (@zClosure_inf_iInf_span_singleton_eq_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zClosure_inf_iInf_span_singleton_eq_iff.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other hne
      exact (hne (Subsingleton.elim other role)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zClosure_inf_iInf_span_singleton_eq_iff.{u})
    (Realization signature.{u}) Unit Unit where
  unitName := .str
    `D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion.zClosure_inf_iInf_span_singleton_eq_iff
    "__information_unit"
  realizationName := `Reg.D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion
