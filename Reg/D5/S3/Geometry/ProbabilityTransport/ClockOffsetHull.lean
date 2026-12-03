import D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The endpoint hull depends on the scale of the active response. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open ClockOffsetHull ClockOffsetSeparation
open LeanInformationAudit Real Set

noncomputable section

abbrev signature : Signature where
  Params := ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set (Fin 2 → ℝ)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ d J => endpointHull J d) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (J : ℝ) {d : ℝ}, 0 < d →
    convexHull ℝ (attainable J d) = R.readout () d J ∧
    ∀ l u : Fin 2 → ℝ,
      (∃ w : Fin 2 → ℝ, ∀ a ∈ attainable J d, ∀ r ∈ Icc l u,
        pairing w a < pairing w r) ↔ Disjoint (Icc l u) (R.readout () d J)

private theorem zero_response_mem (J : ℝ) : (0 : Fin 2 → ℝ) ∈ attainable J 1 := by
  exact ⟨1, by norm_num, 0, by norm_num, by simp⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := subset_convexHull ℝ _ (zero_response_mem 0)
  rw [(h 0 (d := 1) one_pos).1] at hz
  exact hz

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1, 0, 1, ?_⟩
  change endpointHull 0 1 ≠ endpointHull 1 1
  have hz : attainable 0 1 = {(0 : Fin 2 → ℝ)} := by
    ext x
    constructor
    · rintro ⟨t, _, p, _, rfl⟩
      have hzero : response 0 1 t = 0 := by
        funext i
        simp [response]
      simp [hzero]
    · intro hx
      rw [mem_singleton_iff.mp hx]
      exact zero_response_mem 0
  rw [← (attainable_hull_and_uniform_separation 0 one_pos).1,
    ← (attainable_hull_and_uniform_separation 1 one_pos).1, hz, convexHull_singleton]
  intro heq
  have hx : response 1 1 1 ∈ attainable 1 1 := ⟨1, by norm_num, 1, by norm_num, by simp⟩
  have hzero := subset_convexHull ℝ _ hx
  rw [← heq] at hzero
  have hcoord := congrFun (mem_singleton_iff.mp hzero) (0 : Fin 2)
  simp [response] at hcoord

def source : Registration arena (type_of% @attainable_hull_and_uniform_separation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨attainable_hull_and_uniform_separation, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@attainable_hull_and_uniform_separation) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "arg", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
