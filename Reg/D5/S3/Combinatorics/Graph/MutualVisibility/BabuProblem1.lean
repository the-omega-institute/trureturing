import D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The minimum-cost readout on sets of attainable cut-neighborhood costs. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1

open _root_.D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1
open _root_.D5.S3.Combinatorics.Graph.MutualVisibility.DistanceTwoColoring (chi)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

private abbrev Params :=
  Σ V : Type, Σ _ : Fintype V, Σ _ : DecidableEq V, SimpleGraph V

private abbrev signature : Signature where
  Params := Params
  State _ := Set ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ costs => sInf costs) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {V : Type} [f : Fintype V] [d : DecidableEq V] {G : SimpleGraph V}, BlockGraph G →
      chi G = R.readout () ⟨V, f, d, G⟩ (Costs G) ∧
        (chi G = theta G ↔
          ∀ S : Finset V, S ⊆ cutVertices G →
            G.indepNum ≤ S.card + (G.induce (remaining G S : Set V)).indepNum)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let G : SimpleGraph (Fin 0) := ⊥
  have block : BlockGraph G := by
    intro B _
    ext x y
    exact Fin.elim0 x.val
  have hz : chi G = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact ⟨id, fun c => Fin.elim0 c⟩
  have contra := (h block).1
  change chi G = 1 at contra
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Fin 0, inferInstance, inferInstance, ⊥⟩, ({0} : Set ℕ), ({1} : Set ℕ), ?_⟩
  simp [actual, realize]

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

noncomputable def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1.result.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ costs => sInf costs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem1
