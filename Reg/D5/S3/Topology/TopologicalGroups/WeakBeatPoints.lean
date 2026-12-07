import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.TopologicalGroups.WeakBeatPoints

/-! The observed set is the minimal open neighborhood of the input point. -/

namespace Reg.D5.S3.Topology.TopologicalGroups.WeakBeatPoints

open LeanInformationAudit Set _root_.Topology
open _root_.D5.S3.Topology.TopologicalGroups.WeakBeatPoints
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

private abbrev Params := Σ G : Type u, TopologicalSpace G

private abbrev signature : Signature.{u+1, u, 0, u, 0} where
  Params := Params.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p g => by
    letI := p.2
    exact nhdsKer ({g} : Set p.1)) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {G : Type u} [t : TopologicalSpace G] [Group G] [T0Space G]
    [AlexandrovDiscrete G] [ContinuousMul G],
      ((∃ g : G, WeakBeatPoint g) ↔ ¬ DiscreteTopology G) ∧
      (¬ DiscreteTopology G → ∀ g : G,
        ContractibleSpace ↥(r.readout () ⟨G, t⟩ g \ {g}) ∧ UpWeakBeatPoint g)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun anchor => nomatch anchor)

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro law
  let G := ULift.{u} (Multiplicative ℤ)
  let : TopologicalSpace G := lowerSet G
  let : Topology.IsLowerSet G := inferInstanceAs (@Topology.IsLowerSet G (lowerSet G) _)
  let : T0Space G := (t0Space_iff_inseparable G).2 fun _ _ h =>
    le_antisymm (Topology.IsLowerSet.specializes_iff_le.1 h.specializes)
      (Topology.IsLowerSet.specializes_iff_le.1 h.symm.specializes)
  let : ContinuousMul G := ⟨by
    rw [continuous_def]
    intro U hU
    apply isOpen_iff_forall_specializes.2
    intro x y hxy hy
    obtain ⟨h₁, h₂⟩ := specializes_prod.1 hxy
    have hleft := Topology.IsLowerSet.specializes_iff_le.1 h₁
    have hright := Topology.IsLowerSet.specializes_iff_le.1 h₂
    apply Topology.IsLowerSet.isOpen_iff_isLowerSet.1 hU _ hy
    change x.1.down.toAdd + x.2.down.toAdd ≤ y.1.down.toAdd + y.2.down.toAdd
    exact add_le_add hleft hright⟩
  have hn : ¬ DiscreteTopology G := by
    intro hd
    let := hd
    let x : G := ⟨Multiplicative.ofAdd 1⟩
    have hlt : (1 : G) < x := by decide
    have hopen : IsOpen ({x} : Set G) := isOpen_discrete _
    have mem : (1 : G) ∈ ({x} : Set G) :=
      Topology.IsLowerSet.isOpen_iff_isLowerSet.1 hopen hlt.le rfl
    exact (ne_of_lt hlt) mem
  have h := ((law (G := G)).2 hn 1).1
  obtain ⟨point, _⟩ := (contractible_iff_id_nullhomotopic _).1 h
  exact point.property.1

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  let G := ULift.{u} Bool
  let t : TopologicalSpace G := ⊥
  let : TopologicalSpace G := t
  let : DiscreteTopology G := ⟨rfl⟩
  refine ⟨⟨G, t⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  change nhdsKer ({⟨false⟩} : Set G) ≠ nhdsKer ({⟨true⟩} : Set G)
  rw [(isOpen_discrete _).nhdsKer_eq, (isOpen_discrete _).nhdsKer_eq]
  intro eq
  have mem : (⟨false⟩ : G) ∈ ({⟨false⟩} : Set G) := rfl
  rw [eq] at mem
  cases mem

def evidence : Registration arena.{u} (type_of% (@weakBeatPoint_classification.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weakBeatPoint_classification.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨erased, ?_, ?_, erased_fails⟩
      · intro other hne
        exact (hne (Subsingleton.elim other role)).elim
      · funext anchor
        exact nomatch anchor
    · intro anchor
      exact nomatch anchor
  dependence := dependence

set_option linter.style.longLine false in
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weakBeatPoint_classification.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Topology.TopologicalGroups.WeakBeatPoints.weakBeatPoint_classification.__information_unit
  realizationName := `Reg.D5.S3.Topology.TopologicalGroups.WeakBeatPoints.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p g => by
    letI := p.2
    exact nhdsKer ({g} : Set p.1)) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.TopologicalGroups.WeakBeatPoints
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.TopologicalGroups.WeakBeatPoints
