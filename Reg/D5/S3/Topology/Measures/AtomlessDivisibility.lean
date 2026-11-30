import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AtomlessDivisibility

/-! # Source-family audit of exact atomless subdivision

The observation is the equality predicate of the actual subset mass.
Its law retains every original carrier, measurable-space dictionary, measure,
set, finiteness and splitting hypothesis, target mass and measurable subset.
Equality predicates distinguish all ENNReal states. Interventions change this
observation over the complete source family, including the zero-measure case.
-/

namespace Reg.D5.S3.Topology.Measures.AtomlessDivisibility

set_option autoImplicit false

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Topology.Measures.AtomlessDivisibility

universe u

abbrev signature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => ENNReal
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ENNReal → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ x => Eq x) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun r => ∀ {X : Type u} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (_hs : MeasurableSet s) (_hsfin : μ s < ⊤)
    (_hsplit : ∀ U : Set X, MeasurableSet U → U ⊆ s → 0 < μ U →
      ∃ v : Set X, MeasurableSet v ∧ v ⊆ U ∧ 0 < μ v ∧ μ v < μ U)
    {a : ENNReal} (_ha : a ≤ μ s),
    ∃ t : Set X, MeasurableSet t ∧ t ⊆ s ∧ r.readout () () (μ t) a

abbrev sourceScope := type_of% (@exists_measurable_subset_measure_eq.{u})

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual := Iff.rfl

theorem actual_positive : arena.{u}.Law actual := @exists_measurable_subset_measure_eq.{u}

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  letI : MeasurableSpace (ULift.{u} Unit) := ⊤
  have hsplit : ∀ U : Set (ULift.{u} Unit), MeasurableSet U → U ⊆ ∅ →
      0 < (0 : Measure (ULift.{u} Unit)) U →
      ∃ v : Set (ULift.{u} Unit), MeasurableSet v ∧ v ⊆ U ∧
        0 < (0 : Measure (ULift.{u} Unit)) v ∧
        (0 : Measure (ULift.{u} Unit)) v < (0 : Measure (ULift.{u} Unit)) U := by
    intro U _ _ hp
    simpa using hp
  obtain ⟨_, _, _, hf⟩ := h 0 MeasurableSet.empty (by simp) hsplit (a := 0) (by simp)
  exact hf

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have heq : (0 : ENNReal) = 1 := (Eq.mp (congrFun h 0) rfl).symm
  exact zero_ne_one heq

def familyRegistration : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_measurable_subset_measure_eq.{u})
    (DependentFamily.Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Topology.Measures.AtomlessDivisibility.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.AtomlessDivisibility.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ x => Eq x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AtomlessDivisibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.AtomlessDivisibility
