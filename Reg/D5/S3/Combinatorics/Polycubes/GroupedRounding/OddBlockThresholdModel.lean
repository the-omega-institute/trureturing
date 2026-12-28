import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def weightReadout : Realization signature :=
  realize signature (fun _ _ size => 43 * size) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ a : ℕ, ∃ model : WeightedCover a,
    (∑ i, model.weights i) = R.readout () () (2*a+1)

private theorem rejects_zero_weight : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨model, weight⟩ := law 0
  have reach := (model.wins univ).mp ⟨0, subset_univ _⟩
  change (∑ i, model.weights i) = 0 at weight
  rw [weight] at reach
  omega

def weightFamily : Registration arena (type_of% @weighted_cover_exists) where
  actual := weightReadout
  bridge := Iff.rfl
  variation := ⟨@weighted_cover_exists, zeroReadout, rejects_zero_weight⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_zero_weight
  dependence := by
    intro _
    refine ⟨(), 1, 3, ?_⟩
    change 43 * (1 : ℕ) ≠ 43 * 3
    decide

def weightAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_cover_exists) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel.weighted_cover_exists
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel.weightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨weightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ size => 43 * size) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel
