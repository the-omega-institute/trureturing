import D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors

open _root_.D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := List ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ[X]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ pieces => edgeCyclePolynomial pieces)
    (fun h => nomatch h)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun h => nomatch h)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (pieces : List ℕ), (∀ a ∈ pieces, 3 ≤ a) →
    ((∀ x : ℝ, 2 ≤ x → 0 ≤ midpointDeficit (R.readout () () pieces) x) ↔
      Odd (oddPieceCount pieces) ∨ ((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2))

private theorem zeroReadout_fails : ¬arena.Law zeroReadout := by
  intro h
  have hf := (h [5] (by simp)).mp (by intro x hx; simp [zeroReadout, realize, midpointDeficit])
  have h5 : ¬ Even (5 : ℕ) := by decide
  norm_num [oddPieceCount, h5] at hf

private theorem actual_depends : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), [], [4], fun h => ?_⟩
  have hl := (edge_cycle_boundaries [] (by simp)).1
  have hr := (edge_cycle_boundaries [4] (by simp)).1
  have h4 : Even (4 : ℕ) := by decide
  simp [oddPieceCount, h4] at hl hr
  have he := congrArg (fun p => midpointDeficit p 2) h
  change midpointDeficit (edgeCyclePolynomial []) 2 = midpointDeficit (edgeCyclePolynomial [4]) 2 at he
  linarith

def family : Registration arena (type_of% @edge_cycle_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨edge_cycle_classification, zeroReadout, zeroReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zeroReadout_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_depends

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@edge_cycle_classification) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors
