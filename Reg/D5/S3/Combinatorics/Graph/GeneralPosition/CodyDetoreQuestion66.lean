import D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe whether the vertex set of an induced subgraph is nonempty in the
first equivalence of Cody–Detore Question 6.6. -/

namespace Reg.D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66

open _root_.D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66
  (ClusterBicolorable PerfectionEquality result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped Classical

universe u

noncomputable section

private abbrev nonemptySignature :=
  signature (Type u) (fun V => Set V) (fun _ => Bool)

private def actual : Realization nonemptySignature.{u} :=
  realize nonemptySignature (fun _ _ s => decide s.Nonempty) (fun e => nomatch e)

private def replaced : Realization nonemptySignature.{u} :=
  realize nonemptySignature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev law (R : Realization nonemptySignature.{u}) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V),
    ((∀ s : Set V, R.readout () V s = true → PerfectionEquality (G.induce s) false) ↔
      ClusterBicolorable G) ∧
    ((∀ s : Set V, PerfectionEquality (G.induce s) true) ↔ ClusterBicolorable G) ∧
    ¬ (∀ s : Set V, PerfectionEquality (G.induce s) false)

private abbrev arena : Arena := ⟨nonemptySignature, law⟩

private theorem sourceEquivalence : (type_of% (@result.{u})) ↔ law actual.{u} := by
  simp only [law, actual, realize, decide_eq_true_eq]

private theorem rejected : ¬ law replaced.{u} := by
  intro h
  let G : SimpleGraph PUnit.{u + 1} := ⊥
  have clusters : ClusterBicolorable G :=
    ⟨fun _ => 0, fun _ _ _ _ _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩
  obtain ⟨nonemptyConvention, _, noPositivePalettePerfection⟩ := h G
  exact noPositivePalettePerfection (fun s => nonemptyConvention.mpr clusters s rfl)

private theorem dependence : ObservationalDependence nonemptySignature.{u} actual := by
  intro i
  refine ⟨PUnit.{u + 1}, ∅, Set.univ, ?_⟩
  change decide (∅ : Set PUnit.{u + 1}).Nonempty ≠ decide (Set.univ : Set PUnit.{u + 1}).Nonempty
  have positive : (Set.univ : Set PUnit.{u + 1}).Nonempty := ⟨PUnit.unit, trivial⟩
  simp [positive]

def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@result.{u}), replaced, rejected⟩
  sensitivity := sensitivity law actual replaced rejected
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result.{u}) (Realization nonemptySignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize nonemptySignature (fun _ _ s => decide s.Nonempty) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66
