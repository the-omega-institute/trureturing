import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit KLLChordalGap SimpleGraph

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon

namespace Dimension

private abbrev sig : Signature := signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a = b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := R.readout () () (Module.finrank ℝ pathHexagon) 2

private theorem rejected_law : ¬ arena.Law rejected := id

def family : Registration arena (type_of% @finrank_pathHexagon) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finrank_pathHexagon, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, fun h => ?_⟩
    have he : ((0 : ℕ) = 0) = ((1 : ℕ) = 0) := congrFun h 0
    exact Nat.one_ne_zero (Eq.mp he rfl)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_pathHexagon) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.finrank_pathHexagon.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon.Dimension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dimension

namespace Tight

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a < b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {ε : ℝ}, 0 < ε → Module.finrank ℝ pathHexagon = 2 ∧
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (g : Fin n → Fin n → pathHexagon),
      G.IsChordal ∧
      (∀ i j, g j i = -g i j) ∧
      (∀ i j k, G.Adj i j → G.Adj j k → G.Adj i k →
        ‖g i j + g j k + g k i‖ ≤ 1) ∧
      ∀ u : Fin n → pathHexagon, ∃ x y, G.Adj x y ∧
        R.readout () () (4 / 3 - ε) ‖g x y + u x - u y‖

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, n, G, g, _, _, _, hl⟩ := h (ε := 1) zero_lt_one
  obtain ⟨_, _, _, he⟩ := hl (fun _ => 0)
  exact he

def family : Registration arena (type_of% @kll_chordal_dim_two_tight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kll_chordal_dim_two_tight, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, fun h => ?_⟩
    have he : ((0 : ℝ) < 1) = ((1 : ℝ) < 1) := congrFun h 1
    exact (lt_irrefl (1 : ℝ)) (Eq.mp he zero_lt_one)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kll_chordal_dim_two_tight) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.kll_chordal_dim_two_tight.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon.Tight.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a < b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tight
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Hexagon
