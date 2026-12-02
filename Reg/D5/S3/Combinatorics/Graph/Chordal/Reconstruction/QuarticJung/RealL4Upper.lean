import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ambient quartic radius bound observes the linear image of the diameter cap. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ D => (3 / 20 : ℝ) * D) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 4 → Fin d → ℝ) {D : ℝ},
    (∀ i j, quarticDistance (X i) (X j) ≤ D) →
      ∃ z, ∀ i, quarticDistance (X i) z ≤ R.readout () () D

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let X : Fin 4 → Fin 0 → ℝ := fun _ => 0
  obtain ⟨z, hz⟩ := h X (D := 0) (by simp [quarticDistance])
  have hbad := hz 0
  change quarticDistance (X 0) z ≤ -(1 : ℝ) at hbad
  norm_num [quarticDistance] at hbad

def family : Registration arena (type_of% @real_l4_upper_of_pairwise) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_l4_upper_of_pairwise, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_l4_upper_of_pairwise) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.real_l4_upper_of_pairwise.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ D => (3 / 20 : ℝ) * D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def fiveActual : Realization sig :=
  realize sig (fun _ _ D => (2 / 11 : ℝ) * D) (fun e => nomatch e)

private def fiveRejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev fiveArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 5 → Fin d → ℝ) {D : ℝ},
    (∀ i j, quarticDistance (X i) (X j) ≤ D) →
      ∃ z, ∀ i, quarticDistance (X i) z ≤ R.readout () () D

private theorem fiveRejected_law : ¬ fiveArena.Law fiveRejected := by
  intro h
  let X : Fin 5 → Fin 0 → ℝ := fun _ => 0
  obtain ⟨z, hz⟩ := h X (D := 0) (by simp [quarticDistance])
  have hbad := hz 0
  change quarticDistance (X 0) z ≤ -(1 : ℝ) at hbad
  norm_num [quarticDistance] at hbad

def fiveFamily : Registration fiveArena (type_of% @real_l4_five_upper_of_pairwise) where
  actual := fiveActual
  bridge := Iff.rfl
  variation := ⟨@real_l4_five_upper_of_pairwise, fiveRejected, fiveRejected_law⟩
  sensitivity := sensitivity fiveArena.Law fiveActual fiveRejected fiveRejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [fiveActual, realize]

def fiveRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_l4_five_upper_of_pairwise) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.real_l4_five_upper_of_pairwise.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper.fiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fiveArena⟩
  objectArena := .source ⟨fiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fiveArena ⟨fiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ D => (2 / 11 : ℝ) * D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper
