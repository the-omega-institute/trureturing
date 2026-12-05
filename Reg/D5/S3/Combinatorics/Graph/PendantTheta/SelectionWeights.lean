import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights
import Reg.Support.SingleDependentReadout

/-! The complex weight readout on the actual vertex subsets. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights

open _root_.D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset

noncomputable section

abbrev Params := Σ _ : ℕ, ℂ

abbrev Vertex (n : ℕ) := Fin 4 ⊕ (Fin n × Bool)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun p => Finset (Vertex p.1))
    (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p S => p.2 ^ S.card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (z : ℂ),
    (∑ S ∈ (univ : Finset (Vertex n)).powerset.filter
      (fun S => Sum.inl 0 ∈ S ∧ Sum.inl 1 ∈ S ∧
        ∃ i : Fin n, Sum.inr (i, false) ∈ S ∧ Sum.inr (i, true) ∈ S),
      R.readout () ⟨n, z⟩ S) =
      z ^ 2 * (1 + z) ^ 2 * ((1 + z) ^ (2 * n) - (1 + 2 * z) ^ n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hOne := h 1 1
  change (∑ _S ∈ (univ : Finset (Vertex 1)).powerset.filter
      (fun S => Sum.inl 0 ∈ S ∧ Sum.inl 1 ∈ S ∧
        ∃ i : Fin 1, Sum.inr (i, false) ∈ S ∧ Sum.inr (i, true) ∈ S), (0 : ℂ)) =
      1 ^ 2 * (1 + 1) ^ 2 * ((1 + 1) ^ (2 * 1) - (1 + 2 * 1) ^ (1 : ℕ)) at hOne
  rw [sum_const_zero] at hOne
  norm_num at hOne

private def crossedPath : Finset (Vertex 1) :=
  {Sum.inl 0, Sum.inl 1, Sum.inr (0, false), Sum.inr (0, true)}

def family : Registration arena (type_of% @sum_selected_weights) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sum_selected_weights, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    let withLeaf := insert (Sum.inl 2) crossedPath
    refine ⟨⟨1, 2⟩, crossedPath, withLeaf, ?_⟩
    change (2 : ℂ) ^ crossedPath.card ≠ 2 ^ withLeaf.card
    have hPath : crossedPath.card = 4 := by decide
    have hLeaf : withLeaf.card = 5 := by decide
    rw [hPath, hLeaf]
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
    (@sum_selected_weights) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights.sum_selected_weights.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p S => p.2 ^ S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights
