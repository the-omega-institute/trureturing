import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The periodic indicator that measures the real-floor error in the fixed rectangle. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CooperativeFillTime ConvexFillRate GroupedFillTick IntervalGroupedScore OddBoundaryCapacity
open LeanInformationAudit

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionRefutation.RectangleData

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => if r % 3 = 0 then 1 else 0) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ (r : ℕ), r % 2 = 1 → 3 ≤ r →
    groupedBest cover r order = some (2 * (2 * (r : ℤ) / 3 - if r % 3 = 0 then 1 else 0)) ∧
    ∃ n : ℕ, IsLeast {n | AttainableBy L R (r + 1) 14 n} n ∧
      IsGreatest (realScores cover r order) (4 * (r : ℝ) / 3) ∧
      (⌊(2 * ((r : ℝ) + 1) * 14 - (6 : ℝ) * r + 4 * (r : ℝ) / 3) / 2⌋).toNat =
        n + V.readout () () r

private theorem rejects_constant : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, n, hn, _, tick⟩ := law 3 (by decide) (by decide)
  have eq : n = 48 := hn.unique rectangle_least_at_three
  rw [eq] at tick
  change (⌊(2 * ((3 : ℝ) + 1) * 14 - (6 : ℝ) * 3 + 4 * (3 : ℝ) / 3) / 2⌋).toNat =
    48 + 0 at tick
  norm_num at tick

def discrepancyFamily : Registration arena (type_of% @actual_and_real_floor_at_odd_radius) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_and_real_floor_at_odd_radius, rejected, rejects_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_constant
  dependence := by
    intro _
    refine ⟨(), 3, 5, ?_⟩
    decide +revert

def discrepancyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_and_real_floor_at_odd_radius) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod.actual_and_real_floor_at_odd_radius
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod.discrepancyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨discrepancyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => if r % 3 = 0 then 1 else 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod
