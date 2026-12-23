import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourResult
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The observation is the exact excess at a natural budget. The law retains
the feasible-domain and attainment clauses of the source theorem. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourResult

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ∞)

private def actual : Realization signature :=
  realize signature (fun _ _ s => E4 s) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ s : ℕ,
    R.readout () () s = (E4Value s : ℕ∞) ∧
    ((ExcessValues s).Nonempty ↔ 5 ≤ s) ∧
    (5 ≤ s → IsGreatest (ExcessValues s) (E4Value s : ℕ∞) ∧ ExactValue s (E4Value s))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hz := (h 5).1
  change (0 : ℕ∞) = (1 : ℕ∞) at hz
  exact zero_ne_one hz

def family : Registration arena (type_of% @E4_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨E4_exact, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zero_rejected
  dependence := by
    intro i
    refine ⟨(), (4 : ℕ), (5 : ℕ), ?_⟩
    change E4 4 ≠ E4 5
    rw [(E4_exact 4).1, (E4_exact 5).1]
    change (0 : ℕ∞) ≠ (1 : ℕ∞)
    exact zero_ne_one

def registration : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@E4_exact) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour.E4_exact.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourResult.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => E4 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourResult
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourResult
