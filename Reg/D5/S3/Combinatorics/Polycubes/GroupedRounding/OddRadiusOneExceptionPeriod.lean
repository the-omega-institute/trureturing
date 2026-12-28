import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The parity indicator measuring the real-floor error in the fixed five-axis rectangle. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod.RectangleData
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open ConvexFillRate GroupedFillTick IntervalGroupedScore
open LeanInformationAudit

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h % 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ (h : ℕ), 1 ≤ h →
    groupedBest cover (2*h+1) order = some ((h : ℤ) - if h % 2 = 0 then 1 else 2) ∧
    IsGreatest (realScores cover (2*h+1) order) (h : ℝ) ∧
    ∃ n : ℕ, IsLeast {n | AttainableBy L R (2*h+2) 13 n} n ∧
      ⌊(2 * (((2*h+1 : ℕ) : ℝ) + 1) * 13 - (5 : ℝ) * ((2*h+1 : ℕ) : ℝ) + (h : ℝ)) / 2⌋.toNat =
        n + V.readout () () h

private theorem rejects_constant : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, n, hn, hfloor⟩ := law 1 (by decide)
  obtain ⟨_, _, m, hm, mfloor⟩ := actual_period 1 (by decide)
  have eq := hn.unique hm
  change (⌊(2 * (((2*1+1 : ℕ) : ℝ) + 1) * 13 - (5 : ℝ) * ((2*1+1 : ℕ) : ℝ) + (1 : ℕ)) / 2⌋).toNat =
    n + 0 at hfloor
  omega

def discrepancyFamily : Registration arena (type_of% @actual_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_period, rejected, rejects_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_constant
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    decide +revert

def discrepancyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_period) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod.actual_period.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod.discrepancyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨discrepancyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => h % 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod
