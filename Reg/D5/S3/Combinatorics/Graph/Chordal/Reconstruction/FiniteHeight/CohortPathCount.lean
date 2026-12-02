import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount
import Reg.Support.DependentFamily

/-! Source-bound registrations for the cohort path counts. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount

open SimpleGraph
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := List ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ns => cohortPathCount ns) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev threeHalvesArena : Arena where
  signature := signature
  Law R := ∀ (ns : List ℕ) {h : ℕ}, ns.sum ≤ h →
    (R.readout () () ns : ℝ) ≤ 2 * ((3 / 2 : ℝ) ^ h - 1)

abbrev cubeRootThreeArena : Arena where
  signature := signature
  Law R := ∀ (ns : List ℕ) {h : ℕ}, ns.sum ≤ h →
    (R.readout () () ns : ℝ) ≤ 3 * ((3 : ℝ) ^ ((h : ℝ) / 3) - 1)

private theorem rejected_three_halves : ¬ threeHalvesArena.Law rejected := by
  intro hlaw
  have h := hlaw [] (h := 0) (by simp)
  norm_num [rejected, realize] at h

private theorem rejected_cube_root_three : ¬ cubeRootThreeArena.Law rejected := by
  intro hlaw
  have h := hlaw [] (h := 0) (by simp)
  norm_num [rejected, realize] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), [], [1], ?_⟩
  change (0 : ℕ) ≠ 1
  decide

def threeHalvesFamily :
    Registration threeHalvesArena (type_of% @cohort_path_count_le_three_halves) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cohort_path_count_le_three_halves, rejected, rejected_three_halves⟩
  sensitivity :=
    ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
      rejected_three_halves⟩, fun e => nomatch e⟩
  dependence := dependence

def cubeRootThreeFamily :
    Registration cubeRootThreeArena (type_of% @cohort_path_count_le_cube_root_three) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cohort_path_count_le_cube_root_three, rejected, rejected_cube_root_three⟩
  sensitivity :=
    ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
      rejected_cube_root_three⟩, fun e => nomatch e⟩
  dependence := dependence

def threeHalvesRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cohort_path_count_le_three_halves) (Realization signature) Type Unit where
  unitName := `SimpleGraph.cohort_path_count_le_three_halves.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount.threeHalvesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨threeHalvesArena⟩
  objectArena := .source ⟨threeHalvesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source threeHalvesArena ⟨threeHalvesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ns => cohortPathCount ns) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cubeRootThreeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cohort_path_count_le_cube_root_three) (Realization signature) Type Unit where
  unitName := `SimpleGraph.cohort_path_count_le_cube_root_three.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount.cubeRootThreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cubeRootThreeArena⟩
  objectArena := .source ⟨cubeRootThreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeRootThreeArena ⟨cubeRootThreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ns => cohortPathCount ns) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms threeHalvesRegistration
#print axioms cubeRootThreeRegistration

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount
