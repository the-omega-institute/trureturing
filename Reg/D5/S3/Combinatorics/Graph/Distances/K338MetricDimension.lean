import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Distances.K338MetricDimension
import Reg.Support.DependentFamily

/-! The metric dimension readout on graphs on the 72-vertex carrier. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.K338MetricDimension

open _root_.D5.S3.Combinatorics.Graph.Distances.K338MetricDimension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev V := (Fin 3 × Fin 3) × Fin 8

private abbrev signature : Signature where
  Params := Unit
  State _ := SimpleGraph V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ G => metricDimension G) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () (graph 8) = 16

private theorem rejected_law : ¬ arena.Law rejected := by
  change ¬ (0 : ℕ) = 16
  decide

private theorem top_ne_sixteen : metricDimension (⊤ : SimpleGraph V) ≠ 16 := by
  let G : SimpleGraph V := ⊤
  let sizes : Set ℕ := {k | ∃ S : Finset V, S.card = k ∧
    ∀ u v : V, u ≠ v → ∃ w ∈ S, G.dist u w ≠ G.dist v w}
  have hnonempty : sizes.Nonempty := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, fun u v huv => ⟨v, Finset.mem_univ _, ?_⟩⟩
    simp [G, SimpleGraph.dist_top_of_ne huv]
  intro h
  change sInf sizes = 16 at h
  obtain ⟨S, hcard, hresolves⟩ := h ▸ Nat.sInf_mem hnonempty
  have hcompl : 1 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hcard]
    decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcompl
  obtain ⟨w, hw, hdist⟩ := hresolves u v huv
  have huw : u ≠ w := fun e => (Finset.mem_sdiff.mp hu).2 (e ▸ hw)
  have hvw : v ≠ w := fun e => (Finset.mem_sdiff.mp hv).2 (e ▸ hw)
  exact hdist ((SimpleGraph.dist_top_of_ne huw).trans (SimpleGraph.dist_top_of_ne hvw).symm)

def evidence : Registration arena (type_of% (@metric_dimension_eq_sixteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨metric_dimension_eq_sixteen, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), graph 8, ⊤, ?_⟩
    change metricDimension (graph 8) ≠ metricDimension (⊤ : SimpleGraph V)
    rw [metric_dimension_eq_sixteen]
    exact Ne.symm top_ne_sixteen

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@metric_dimension_eq_sixteen) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Distances.K338MetricDimension.metric_dimension_eq_sixteen.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => metricDimension G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.K338MetricDimension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Distances.K338MetricDimension
