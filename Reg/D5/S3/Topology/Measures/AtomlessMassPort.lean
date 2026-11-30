import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AtomlessMassPort

/-! The source family preserves the measurable space, actual finite measure,
carrier and target mass. Raw source-selection and binding validation are
separate obligations; this source does not assert a validated registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

namespace Reg.D5.S3.Topology.Measures.AtomlessMassPort

open MeasureTheory Set
open scoped ENNReal
open _root_.Omega.Topology.Measures.AtomlessMassPort
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

structure Inputs where
  X : Type u
  measurable : MeasurableSpace X
  measure : @Measure X measurable
  carrier : Set X
  target : ℝ≥0∞

attribute [instance] Inputs.measurable

abbrev signature : Signature where
  Params := Inputs.{u}
  State P := Set P.X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ P := Set P.X
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => univ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ P : Inputs.{u}, IsFiniteMeasure P.measure →
    IsAtomless P.measure → MeasurableSet P.carrier → P.target ≤ P.measure P.carrier →
    ∃ s : Set P.X, R.readout () P s ⊆ P.carrier ∧
      MeasurableSet (R.readout () P s) ∧ P.measure (R.readout () P s) = P.target

abbrev sourceScope : Prop :=
  type_of% (@_root_.Omega.Topology.Measures.AtomlessMassPort.isAtomless_exists_subset_measure_eq.{u})

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h P finite hat hs ht
    letI := finite
    exact h hat hs ht
  · intro h X measurable μ finite hat s hs t ht
    exact h ⟨X, measurable, μ, s, t⟩ finite hat hs ht

theorem actual_positive : arena.{u}.Law actual.{u} :=
  source_bridge.mp
    (@_root_.Omega.Topology.Measures.AtomlessMassPort.isAtomless_exists_subset_measure_eq.{u})

private def witness : Inputs.{u} where
  X := ULift.{u} Unit
  measurable := ⊤
  measure := 0
  carrier := ∅
  target := 0

private theorem zero_atomless {Y : Type u} [MeasurableSpace Y] :
    IsAtomless (0 : Measure Y) := by
  intro s hs hpos
  simp at hpos

private theorem rejected_negative : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hfinite : IsFiniteMeasure witness.measure := by
    change IsFiniteMeasure (0 : Measure (ULift.{u} Unit))
    infer_instance
  have hat : IsAtomless witness.measure := by
    simpa [witness] using (zero_atomless (Y := ULift.{u} Unit))
  obtain ⟨s, hsub, _⟩ := h witness hfinite hat (by simp [witness]) (by simp [witness])
  change (univ : Set (ULift.{u} Unit)) ⊆ ∅ at hsub
  exact hsub (mem_univ (ULift.up ()))

private theorem actual_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro i
  refine ⟨witness, ∅, univ, ?_⟩
  intro h
  change (∅ : Set (ULift.{u} Unit)) = univ at h
  have hmem : (ULift.up () : ULift.{u} Unit) ∈ (∅ : Set (ULift.{u} Unit)) :=
    h.symm ▸ mem_univ _
  exact hmem

def source_registration : Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive, rejected, rejected_negative⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_negative⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : LeanInformationAudit.Contract.Registration
    (@_root_.Omega.Topology.Measures.AtomlessMassPort.isAtomless_exists_subset_measure_eq.{u})
    (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Topology.Measures.AtomlessMassPort.unit
  realizationName := `Reg.D5.S3.Topology.Measures.AtomlessMassPort.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms source_registration
#print axioms registration

end Reg.D5.S3.Topology.Measures.AtomlessMassPort
