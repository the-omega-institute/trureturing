import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Measures.AtomlessNestedCuts

/-! Source-faithful dependent-family evidence for one nested cut family.
The raw source-selection and binding checks belong to the registration consumer;
this source alone does not assert a validated four-slot registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

namespace Reg.D5.S3.Topology.Measures.AtomlessNestedCuts

open MeasureTheory Set
open scoped symmDiff
open _root_.Omega.Topology.Measures.AtomlessMassPort
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

structure Inputs where
  X : Type u
  measurable : MeasurableSpace X
  measure : @Measure X measurable
  carrier : Set X

attribute [instance] Inputs.measurable

abbrev maps (P : Inputs.{u}) := ℝ → Set P.X

abbrev signature : Signature where
  Params := Inputs.{u}
  State := maps
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ => maps
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ F => F) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ P : Inputs.{u},
    MeasurableSet P.carrier → P.measure P.carrier ≠ ⊤ →
    IsAtomless (P.measure.restrict P.carrier) →
    ∃ F : maps P,
      R.readout () P F 0 = ∅ ∧ R.readout () P F 1 = P.carrier ∧
      (∀ t, MeasurableSet (R.readout () P F t) ∧ R.readout () P F t ⊆ P.carrier) ∧
      (∀ t v, t ≤ v → v ≤ 1 → R.readout () P F t ⊆ R.readout () P F v) ∧
      (∀ t, 0 ≤ t → t ≤ 1 →
        P.measure.real (R.readout () P F t) = t * P.measure.real P.carrier) ∧
      (∀ t v, 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 →
        P.measure.real (R.readout () P F t ∆ R.readout () P F v) =
          |t - v| * P.measure.real P.carrier)

abbrev sourceScope : Prop :=
  type_of% (@_root_.Omega.Topology.Measures.AtomlessNestedCuts.exists_nested_cuts.{u})

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h P hs hfin hat
    exact h P.measure P.carrier hs hfin hat
  · intro h X measurable ν s hs hfin hat
    exact h ⟨X, measurable, ν, s⟩ hs hfin hat

theorem actual_positive : arena.{u}.Law actual.{u} :=
  source_bridge.mp
    (@_root_.Omega.Topology.Measures.AtomlessNestedCuts.exists_nested_cuts.{u})

private def witness : Inputs.{u} where
  X := ULift.{u} Unit
  measurable := ⊤
  measure := 0
  carrier := univ

private theorem zero_atomless {Y : Type u} [MeasurableSpace Y] :
    IsAtomless (0 : Measure Y) := by
  intro s hs hpos
  simp at hpos

private theorem rejected_negative : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hat : IsAtomless (witness.measure.restrict witness.carrier) := by
    simpa [witness] using (zero_atomless (Y := ULift.{u} Unit))
  obtain ⟨F, _, h1, _⟩ := h witness (by simp [witness]) (by simp [witness]) hat
  change (∅ : Set (ULift.{u} Unit)) = univ at h1
  have hmem : (ULift.up () : ULift.{u} Unit) ∈ (∅ : Set (ULift.{u} Unit)) :=
    h1.symm ▸ mem_univ _
  exact hmem

private theorem actual_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro i
  refine ⟨witness, (fun _ => ∅), (fun _ => univ), ?_⟩
  intro h
  have he := congrFun h 0
  change (∅ : Set (ULift.{u} Unit)) = univ at he
  have hmem : (ULift.up () : ULift.{u} Unit) ∈ (∅ : Set (ULift.{u} Unit)) :=
    he.symm ▸ mem_univ _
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
    (@_root_.Omega.Topology.Measures.AtomlessNestedCuts.exists_nested_cuts.{u})
    (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Topology.Measures.AtomlessNestedCuts.unit
  realizationName := `Reg.D5.S3.Topology.Measures.AtomlessNestedCuts.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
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

end Reg.D5.S3.Topology.Measures.AtomlessNestedCuts
