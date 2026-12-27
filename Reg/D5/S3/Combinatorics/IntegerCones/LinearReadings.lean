import D5.S3.Combinatorics.IntegerCones.LinearReadings
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the recovered vector, of the number of readings and of their total cost. The
three statements on the cyclic readings are not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.IntegerCones.LinearReadings

open _root_.D5.S3.Combinatorics.IntegerCones.LinearReadings
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.SevenInequalities

noncomputable section

/-- The five readings of the least total cost. -/
private abbrev five : List Index := [.i17, .i16, .i15, .i14, .i7]

private abbrev sigInverse : Signature :=
  signature (Unit) (fun _ => Vec5) (fun _ => Vec5)

private def actualInverse : Realization sigInverse :=
  realize sigInverse (fun _ _ w => recover w) (fun e => nomatch e)

/-- Every recovered vector is replaced by zero. -/
private def rejectedInverse : Realization sigInverse :=
  realize sigInverse (fun _ _ _ => Vec5.zero) (fun e => nomatch e)

private theorem dependenceInverse : ObservationalDependence sigInverse actualInverse := by
  intro ⟨⟩
  exact ⟨(), ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, fun h =>
    absurd (congrArg (fun v : Vec5 => v.a) h) (by decide)⟩

private abbrev sigCount : Signature :=
  signature (Unit) (fun _ => List Vec5) (fun _ => Nat)

private def actualCount : Realization sigCount :=
  realize sigCount (fun _ _ rows => rows.length) (fun e => nomatch e)

/-- Every number of readings is replaced by zero. -/
private def rejectedCount : Realization sigCount :=
  realize sigCount (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceCount : ObservationalDependence sigCount actualCount := by
  intro ⟨⟩
  exact ⟨(), [], [Vec5.zero], fun h => nomatch h⟩

private abbrev sigCost : Signature :=
  signature (Unit) (fun _ => List Index) (fun _ => Nat)

private def actualCost : Realization sigCost :=
  realize sigCost (fun _ _ l => totalCost l) (fun e => nomatch e)

/-- Every total cost is replaced by zero. -/
private def rejectedCost : Realization sigCost :=
  realize sigCost (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceCost : ObservationalDependence sigCost actualCost := by
  intro ⟨⟩
  exact ⟨(), [], five, fun h => absurd h (by decide)⟩

namespace FiveReadingsIntegerInverse

private abbrev arena : Arena where
  signature := sigInverse
  Law observed := ∀ (w : Vec5),
      Omega.And (Omega.Eq (fiveReadings (observed.readout () () w)) w)
        (∀ v : Vec5, Omega.Eq (fiveReadings v) w → Omega.Eq v (recover w))

private theorem rejected_law : ¬ arena.Law rejectedInverse := fun h =>
  absurd (congrArg Vec5.a (h ⟨1, 0, 0, 0, 0⟩).1) (by decide)

def source : Registration arena (type_of% @five_readings_integer_inverse) where
  actual := actualInverse
  bridge := Iff.rfl
  variation := ⟨@five_readings_integer_inverse, rejectedInverse, rejected_law⟩
  sensitivity := sensitivity arena.Law actualInverse rejectedInverse rejected_law
  dependence := dependenceInverse

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_readings_integer_inverse) (Realization sigInverse) Unit Unit where
  unitName := .str ``five_readings_integer_inverse "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigInverse (fun _ _ w => recover w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerCones.LinearReadings
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiveReadingsIntegerInverse

namespace FewerThanFiveReadingsFail

private abbrev arena : Arena where
  signature := sigCount
  Law observed :=
      Omega.And
        (∀ rows : Omega.List Vec5, rows.length.lt 5 →
          Omega.Exists (fun v : Vec5 => Omega.Exists (fun w : Vec5 =>
            Omega.And (Admissible v) (Omega.And (Admissible w) (Omega.And (Omega.Not (Omega.Eq v w))
              (∀ r, Omega.List.Mem r rows → Omega.Eq (r.dot v) (r.dot w)))))))
        (∀ rows : Omega.List Vec5, Separates rows → Omega.Nat.le 5 (observed.readout () () rows))

private theorem rejected_law : ¬ arena.Law rejectedCount := fun h =>
  absurd (show 5 ≤ 0 from h.2 (five.map row) least_total_cost_is_twenty_nine.2.1) (by decide)

def source : Registration arena (type_of% @fewer_than_five_readings_fail) where
  actual := actualCount
  bridge := Iff.rfl
  variation := ⟨@fewer_than_five_readings_fail, rejectedCount, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCount rejectedCount rejected_law
  dependence := dependenceCount

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fewer_than_five_readings_fail) (Realization sigCount) Unit Unit where
  unitName := .str ``fewer_than_five_readings_fail "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigCount (fun _ _ rows => rows.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerCones.LinearReadings
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FewerThanFiveReadingsFail

namespace LeastTotalCostIsTwentyNine

private abbrev arena : Arena where
  signature := sigCost
  Law observed :=
      Omega.And
        (∀ l : Omega.List Index, Separates (Omega.List.map row l) → Omega.Nat.le 29
          (observed.readout () () l))
        (Omega.And
          (Separates (Omega.List.map row
            (.cons .i17 (.cons .i16 (.cons .i15 (.cons .i14 (.cons .i7 .nil)))))))
          (Omega.Eq (totalCost
            (.cons .i17 (.cons .i16 (.cons .i15 (.cons .i14 (.cons .i7 .nil)))))) 29))

private theorem rejected_law : ¬ arena.Law rejectedCost := fun h =>
  absurd (show 29 ≤ 0 from h.1 five least_total_cost_is_twenty_nine.2.1) (by decide)

def source : Registration arena (type_of% @least_total_cost_is_twenty_nine) where
  actual := actualCost
  bridge := Iff.rfl
  variation := ⟨@least_total_cost_is_twenty_nine, rejectedCost, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCost rejectedCost rejected_law
  dependence := dependenceCost

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@least_total_cost_is_twenty_nine) (Realization sigCost) Unit Unit where
  unitName := .str ``least_total_cost_is_twenty_nine "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigCost (fun _ _ l => totalCost l) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerCones.LinearReadings
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeastTotalCostIsTwentyNine

end

end Reg.D5.S3.Combinatorics.IntegerCones.LinearReadings
