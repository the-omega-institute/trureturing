import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.PendantTheta.ConnectedSelections
import Reg.Support.SingleDependentReadout

/-! Observe the internal vertex on the false side at each path index. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PendantTheta.ConnectedSelections

open _root_.D5.S3.Combinatorics.Graph.PendantTheta
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ Fin Vertex

def actual : Realization signature :=
  realize signature (fun _ _ i => pathVertex i false) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => terminalS) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (S : Finset (Vertex n)), IsConnectedDominatingSet S ↔
    terminalS ∈ S ∧ terminalT ∈ S ∧
      ∃ i : Fin n, R.readout () n i ∈ S ∧ pathVertex i true ∈ S

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let S : Finset (Vertex 1) := {terminalS, terminalT, pathVertex 0 true}
  have hs : terminalS ∈ S := by simp [S]
  have ht : terminalT ∈ S := by simp [S]
  have hp : pathVertex 0 true ∈ S := by simp [S]
  obtain ⟨_, _, i, hi, _⟩ := (connected_dominating_iff S).mp
    ((h S).mpr ⟨hs, ht, 0, hs, hp⟩)
  have hzero : i = 0 := Subsingleton.elim _ _
  subst i
  exact (by decide : pathVertex 0 false ∉ S) hi

def family : Registration arena (type_of% @connected_dominating_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨connected_dominating_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨2, 0, 1, by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@connected_dominating_iff) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PendantTheta.ConnectedSelections.connected_dominating_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.ConnectedSelections.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => pathVertex i false) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PendantTheta.ConnectedSelections
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.PendantTheta.ConnectedSelections
