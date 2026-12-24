import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The support bound in the exact positive-time transfer. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set
open scoped BigOperators

universe u v x

noncomputable section

private abbrev supportParams := Σ J : Type v, Fintype J

private abbrev supportSignature : Signature.{v + 1,0,0,0,0} where
  Params := supportParams.{v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev supportReadout : Unit → supportParams.{v} → ℕ → ℕ := fun _ _ n => n + 1

private def actual : Realization supportSignature.{v} :=
  realize supportSignature.{v} supportReadout.{v} (fun e => nomatch e)

private def rejected : Realization supportSignature.{v} :=
  realize supportSignature.{v} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := supportSignature.{v}
  Law R := ∀ {A : Type u} {J : Type v} [Fintype A] [Fintype J]
    {X : Type x} [TopologicalSpace X] {orbit : ℝ → X} {moment : X → J → ℝ},
    Continuous moment →
    (0 : J → ℝ) ∈ intrinsicInterior ℝ (closure (convexHull ℝ ((moment ∘ orbit) '' Ioi 0))) →
    ∀ (z : A → X) (w : A → ℝ) (u : J → ℝ) (l : ℝ),
    (∀ a, z a ∈ closure (orbit '' Ioi 0)) →
    (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
    1 < l → (∑ a, w a • moment (z a)) = l • u →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ R.readout () ⟨J, inferInstance⟩ (Fintype.card J) ∧
      ∃ (t v : Fin k → ℝ), Function.Injective t ∧ (∀ j, 0 < t j) ∧
        (∀ j, 0 < v j) ∧ (∑ j, v j) = 1 ∧ (∑ j, v j • (moment ∘ orbit) (t j)) = u

private theorem rejected_fails : ¬ arena.{u,v,x}.Law rejected.{v} := by
  intro h
  let orbit : ℝ → ULift.{x} Unit := fun _ => ⟨()⟩
  let moment : ULift.{x} Unit → ULift.{v} Unit → ℝ := fun _ => 0
  have hzero : (0 : ULift.{v} Unit → ℝ) ∈
      intrinsicInterior ℝ (closure (convexHull ℝ ((moment ∘ orbit) '' Ioi 0))) := by
    have himage : (moment ∘ orbit) '' Ioi 0 = {0} := by
      ext y
      simp [moment, Set.nonempty_Ioi]
    rw [himage, convexHull_singleton, closure_singleton, intrinsicInterior_singleton]
    exact Set.mem_singleton 0
  obtain ⟨k, hk, hbound, _⟩ :=
    h (A := ULift.{u} Unit) (orbit := orbit) (moment := moment) (by exact continuous_const)
      hzero (fun _ => orbit 1) (fun _ => 1) 0 2
      (fun _ => subset_closure ⟨1, Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1), rfl⟩)
      (by simp) (by simp) (by norm_num) (by simp [moment])
  change k ≤ 0 at hbound
  omega

def supportFamily :
    Registration arena.{u,v,x} (type_of% @exists_positive_time_law_of_stretch.{u,v,x}) where
  actual := actual.{v}
  bridge := Iff.rfl
  variation := ⟨@exists_positive_time_law_of_stretch.{u,v,x}, rejected.{v}, rejected_fails.{u,v,x}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected.{v}, ?_, ?_, rejected_fails.{u,v,x}⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨ULift.{v} Unit, inferInstance⟩, 1, 2, ?_⟩
    change (2 : ℕ) ≠ 3
    decide

def supportAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_positive_time_law_of_stretch.{u,v,x}) (Realization supportSignature.{v}) Unit Unit where
  unitName := Lean.Name.str ``exists_positive_time_law_of_stretch "__information_unit"
  realizationName := ``supportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,x}⟩
  objectArena := .source ⟨arena.{u,v,x}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,x} ⟨supportFamily.{u,v,x}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize supportSignature.{v} supportReadout.{v} (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity
