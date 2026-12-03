import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open SimpleGraph.CubicQuarticJung

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private abbrev cost4Arena : Arena where
  signature := sig
  Law R := (∀ i, schatten4Pow (schattenFourByFourSite i) = 288) ∧
    (∀ i j, i ≠ j → schatten4Pow (schattenFourByFourSite i - schattenFourByFourSite j) = 1792) ∧
    (∀ Z, R.readout () () 288
      (finiteRadius (fun a b => schatten4Pow (a - b)) schattenFourByFourSite Z))

private theorem cost4_rejected : ¬ cost4Arena.Law rejected := by
  intro h
  exact h.2.2 0

def cost4Family : Registration cost4Arena (type_of% @schatten_four_by_four_cost4) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schatten_four_by_four_cost4, rejected, cost4_rejected⟩
  sensitivity := sensitivity cost4Arena.Law actual rejected cost4_rejected
  dependence := dependence

def cost4 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten_four_by_four_cost4) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.schatten_four_by_four_cost4.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness.cost4Family
  realizationSource := none
  generated := false
  arena := .source ⟨cost4Arena⟩
  objectArena := .source ⟨cost4Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cost4Arena ⟨cost4Family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cost6Arena : Arena where
  signature := sig
  Law R := (∀ i, schatten6Pow (schattenFourByFourSite i) = 3456) ∧
    (∀ i j, i ≠ j → schatten6Pow (schattenFourByFourSite i - schattenFourByFourSite j) = 53248) ∧
    (∀ Z, R.readout () () 3456
      (finiteRadius (fun a b => schatten6Pow (a - b)) schattenFourByFourSite Z))

private theorem cost6_rejected : ¬ cost6Arena.Law rejected := by
  intro h
  exact h.2.2 0

def cost6Family : Registration cost6Arena (type_of% @schatten_four_by_four_cost6) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schatten_four_by_four_cost6, rejected, cost6_rejected⟩
  sensitivity := sensitivity cost6Arena.Law actual rejected cost6_rejected
  dependence := dependence

def cost6 : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten_four_by_four_cost6) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.schatten_four_by_four_cost6.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness.cost6Family
  realizationSource := none
  generated := false
  arena := .source ⟨cost6Arena⟩
  objectArena := .source ⟨cost6Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cost6Arena ⟨cost6Family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.SchattenFourByFourWitness
