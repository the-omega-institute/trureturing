import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.CliqueWeight
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit KLLChordalGap SimpleGraph

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.CliqueWeight

universe u

namespace Weight

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] (G : SimpleGraph I)
    (ν : I → ℝ) (hν : ∀ i, 0 ≤ ν i) {m : ℕ} (hm : 0 < m)
    (hcl : G.cliqueNum ≤ m),
    R.readout () () (orderedAdjWeight G ν) ((1 - 1 / (m : ℝ)) * (∑ i, ν i) ^ 2)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hcl : (⊥ : SimpleGraph (ULift.{u} Unit)).cliqueNum ≤ 1 := by
    rw [SimpleGraph.cliqueNum_bot]
  exact h (⊥ : SimpleGraph (ULift.{u} Unit)) (fun _ => 0) (by simp) (m := 1)
    Nat.one_pos hcl

def family : Registration arena.{u} (type_of% @orderedAdjWeight_le_clique.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orderedAdjWeight_le_clique.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, fun h => ?_⟩
    have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
    exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderedAdjWeight_le_clique.{u}) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.orderedAdjWeight_le_clique.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.CliqueWeight.Weight.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.CliqueWeight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Weight
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.CliqueWeight
