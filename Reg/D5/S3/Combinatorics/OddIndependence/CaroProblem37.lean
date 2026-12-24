import D5.S3.Combinatorics.OddIndependence.CaroProblem37
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Cardinality of the vertex set in the odd-independence bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.OddIndependence.CaroProblem37

open _root_.D5.S3.Combinatorics.OddIndependence.CaroProblem37
open _root_.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome (IsOddIndependent)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Set Vertex) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ S => S.ncard) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r :=
    Fintype.card Vertex = 14 ∧ gpGraph.Connected ∧ gpGraph.CliqueFree 3 ∧
    gpGraph.IsRegularOfDegree 3 ∧
    (∀ v, IsOddIndependent gpGraph (gpGraph.neighborSet v) ∧
      (gpGraph.neighborSet v).ncard = 3) ∧
    (∀ S : Set Vertex, IsOddIndependent gpGraph S → r.readout () () S ≤ 3) ∧
    ¬ gpGraph.IsBipartite

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hempty : IsOddIndependent gpGraph ∅ := by
    refine ⟨by simp, fun v _ => ?_⟩
    simp
  have hbound : 4 ≤ 3 := h.2.2.2.2.2.1 ∅ hempty
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ∅, {Sum.inl 0}, ?_⟩
  change (∅ : Set Vertex).ncard ≠ ({Sum.inl 0} : Set Vertex).ncard
  simp

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.OddIndependence.CaroProblem37.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.OddIndependence.CaroProblem37.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.OddIndependence.CaroProblem37
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.OddIndependence.CaroProblem37
