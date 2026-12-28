import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def cutoffReadout : Realization signature :=
  realize signature (fun _ _ pairedAxes => pairedAxes - 6) (fun e => nomatch e)

private def successorReadout : Realization signature :=
  realize signature (fun _ _ pairedAxes => pairedAxes - 6 + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, 8 ≤ k → Witness k (R.readout () () (2*(k/2)))

private theorem rejects_successor : ¬ arena.Law successorReadout := by
  intro law
  have bad : Witness 8 3 := law 8 (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, least⟩ := bad
  have impossible : (3 : ℕ) ≤ 2 := by
    apply least.2
    intro h radius
    exact least.1 h (by omega)
  omega

def cutoffFamily : Registration arena (type_of% @physical_lower_bound) where
  actual := cutoffReadout
  bridge := Iff.rfl
  variation := ⟨@physical_lower_bound, successorReadout, rejects_successor⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_successor
  dependence := by
    intro _
    refine ⟨(), 6, 7, ?_⟩
    change (6 : ℕ) - 6 ≠ 7 - 6
    decide

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_lower_bound) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound.physical_lower_bound
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound.cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ pairedAxes => pairedAxes - 6) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
