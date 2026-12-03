import D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningUpper
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The upper strategy observes winning at a variable horizon. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningUpper

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace UpperHorizon

private abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := State p.1 → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Observe the selected source operation over its full state family. -/
private def actual : Realization signature :=
  realize signature (fun _ p => Wins (n := p.1) p.2) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n k : ℕ), 7 ≤ n → 2 ≤ k → r.readout () ⟨n, k⟩ (n - 1) (initial n)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact h 7 2 (by decide) (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨7, 2⟩, 0, 6, ?_⟩
  change Wins 2 0 ≠ Wins 2 6
  intro h
  have hwin := fixed_k_upper 7 2 (by decide) (by decide)
  have hlose : ¬ Wins 2 0 (initial 7) := by
    change (∅ : Finset (Vertex 7)) ≠ Finset.univ
    exact fun h => Finset.notMem_empty (∅ : Vertex 7) (h.symm ▸ Finset.mem_univ _)
  exact hlose ((congrFun h (initial _)).symm ▸ hwin)

private theorem source_equivalence : (type_of% @fixed_k_upper) ↔ arena.Law actual :=
  Iff.rfl

def evidence : Registration arena (type_of% @fixed_k_upper) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp (by exact @fixed_k_upper), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_k_upper) (Realization signature) Unit Unit where
  unitName := .str ``fixed_k_upper "__information_unit"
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
  readout := some (realize signature
    (fun _ p => Wins (n := p.1) p.2) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningUpper
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UpperHorizon

end

end Reg.D5.S3.Combinatorics.Graph.Hypercube.LiminalBurningUpper
