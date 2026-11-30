import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion

/-! The readout tests whether a continuous function has a witness in the intersection
whose zero set is contained in its own. -/

open scoped Topology
open LeanInformationAudit
open _root_.D5.S3.Arith.PrimeIdeals.EstajiProblem61Refutation (IsZIdeal zeroSet)
open _root_.D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion

noncomputable section

universe u

abbrev Params :=
  Σ X : Type u, Σ t : TopologicalSpace X, Σ k : ℕ,
    Σ _ : Ideal (@ContinuousMap X ℝ t inferInstance),
      Fin k → @ContinuousMap X ℝ t inferInstance

abbrev signature : Signature where
  Params := Params.{u}
  State p := @ContinuousMap p.1 ℝ p.2.1 inferInstance
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p h =>
    letI := p.2.1
    ∃ g ∈ p.2.2.2.1 ⊓ ⨅ i, Ideal.span ({p.2.2.2.2 i} : Set C(p.1, ℝ)),
      zeroSet g ⊆ zeroSet h) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p h =>
    letI := p.2.1
    h ∈ p.2.2.2.1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {X : Type u} [t : TopologicalSpace X] {k : ℕ}
      (Q : Ideal C(X, ℝ)) (_hQ : IsZIdeal Q) (f : Fin k → C(X, ℝ)),
    Set.ofPred (fun h : C(X, ℝ) => r.readout () ⟨X, t, k, Q, f⟩ h) =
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
  have criterion := law Q hQ f
  have equal : Set.ofPred (fun h => rejected.{u}.readout () ⟨Y, inferInstance, 1, Q, f⟩ h)
      = (Q : Set C(Y, ℝ)) := rfl
  have hx : x ∈ ⋃ i, zeroSet (f i) :=
    Set.mem_iUnion.mpr ⟨0, ContinuousMap.zero_apply x⟩
  have hz := criterion.mp equal hx (1 : C(Y, ℝ)) (by simp [Q])
  change (1 : C(Y, ℝ)) x = 0 at hz
  rw [ContinuousMap.one_apply] at hz
  exact one_ne_zero hz

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  let Y := ULift.{u} Unit
  let inst : TopologicalSpace Y := ⊥
  let Q : Ideal C(Y, ℝ) := ⊤
  let f : Fin 1 → C(Y, ℝ) := fun _ => 0
  let p : Params.{u} := ⟨Y, inferInstance, 1, Q, f⟩
  refine ⟨p, (0 : C(Y, ℝ)), (1 : C(Y, ℝ)), ?_⟩
  intro equal
  have hz : actual.{u}.readout role p 0 :=
    ⟨0, Ideal.zero_mem _, fun _ hx => hx⟩
  have hone : actual.{u}.readout role p 1 := Eq.mp equal hz
  obtain ⟨g, hg, hgz⟩ := hone
  have hmem : g ∈ Ideal.span ({(0 : C(Y, ℝ))} : Set C(Y, ℝ)) :=
    Ideal.mem_iInf.mp (Ideal.mem_inf.mp hg).2 (0 : Fin 1)
  have hbot : Ideal.span ({(0 : C(Y, ℝ))} : Set C(Y, ℝ)) = ⊥ :=
    Ideal.span_singleton_eq_bot.mpr rfl
  rw [hbot, Ideal.mem_bot] at hmem
  let x : Y := ⟨()⟩
  have hx₀ : x ∈ zeroSet (0 : C(Y, ℝ)) := ContinuousMap.zero_apply x
  have hx : x ∈ zeroSet g := hmem.symm ▸ hx₀
  have h := hgz hx
  change (1 : C(Y, ℝ)) x = 0 at h
  rw [ContinuousMap.one_apply] at h
  exact one_ne_zero h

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
  readout := some (realize signature (fun _ p h =>
    letI := p.2.1
    ∃ g ∈ p.2.2.2.1 ⊓ ⨅ i, Ideal.span ({p.2.2.2.2 i} : Set C(p.1, ℝ)),
      zeroSet g ⊆ zeroSet h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion
    definition := none
    coordinates := #[0, 2, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "body"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion
