import D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the readings, of the nonnegative combinations and of the thirteen generators.
The statements on independence, on low order and on a first coordinate zero are not registered here.
-/

compile_only_with_mathlib

namespace Reg.D5.S3.Combinatorics.IntegerCones.ThirteenGenerators

open _root_.D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.SevenInequalities

noncomputable section

private theorem first_admissible : Admissible (atom .e1) :=
  ⟨.mk 1, .mk 0, .mk 1, .mk 0, .mk 0, .mk 0, .mk 0⟩

private abbrev sigReading : Signature :=
  signature (Vec5) (fun _ => Index) (fun _ => Int)

private def actualReading : Realization sigReading :=
  realize sigReading (fun _ v i => (row i).dot v) (fun e => nomatch e)

/-- Every reading is replaced by zero. -/
private def rejectedReading : Realization sigReading :=
  realize sigReading (fun _ _ _ => (0 : Int)) (fun e => nomatch e)

private theorem dependenceReading : ObservationalDependence sigReading actualReading := by
  intro ⟨⟩
  exact ⟨⟨1, 0, 0, 0, 0⟩, .i1, .i3, fun h => absurd h (by decide)⟩

private abbrev sigCombination : Signature :=
  signature (Unit) (fun _ => Atom → Nat) (fun _ => Vec5)

private def actualCombination : Realization sigCombination :=
  realize sigCombination (fun _ _ n => combination n) (fun e => nomatch e)

/-- Every combination is replaced by the zero vector. -/
private def rejectedCombination : Realization sigCombination :=
  realize sigCombination (fun _ _ _ => Vec5.zero) (fun e => nomatch e)

private theorem dependenceCombination : ObservationalDependence sigCombination actualCombination :=
  by
  intro ⟨⟩
  exact ⟨(), (fun _ => 0), (fun _ => 1), fun h =>
    absurd (congrArg (fun v : Vec5 => v.a) h) (by decide)⟩

private abbrev sigGenerator : Signature :=
  signature (Unit) (fun _ => Atom) (fun _ => Vec5)

private def actualGenerator : Realization sigGenerator :=
  realize sigGenerator (fun _ _ i => atom i) (fun e => nomatch e)

/-- Every generator is replaced by the zero vector. -/
private def rejectedGenerator : Realization sigGenerator :=
  realize sigGenerator (fun _ _ _ => Vec5.zero) (fun e => nomatch e)

private theorem dependenceGenerator : ObservationalDependence sigGenerator actualGenerator := by
  intro ⟨⟩
  exact ⟨(), .e1, .e3, fun h =>
    absurd (congrArg (fun v : Vec5 => v.a) h) (by decide)⟩

namespace SeventeenReadingsIffSeven

private abbrev arena : Arena where
  signature := sigReading
  Law observed := ∀ (v : Vec5),
      Omega.Iff (∀ i : Index, Omega.Int.NonNeg (observed.readout () v i)) (Admissible v)

private theorem rejected_law : ¬ arena.Law rejectedReading := fun h =>
  nomatch ((h ⟨-1, 0, 0, 0, 0⟩).mp fun _ => .mk 0).1

def source : Registration arena (type_of% @seventeen_readings_iff_seven) where
  actual := actualReading
  bridge := Iff.rfl
  variation := ⟨@seventeen_readings_iff_seven, rejectedReading, rejected_law⟩
  sensitivity := sensitivity arena.Law actualReading rejectedReading rejected_law
  dependence := dependenceReading

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seventeen_readings_iff_seven) (Realization sigReading) Unit Unit where
  unitName := .str ``seventeen_readings_iff_seven "audit"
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
  readout := some (realize sigReading (fun _ v i => (row i).dot v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SeventeenReadingsIffSeven

namespace AdmissibleIffSumOfThirteen

private abbrev arena : Arena where
  signature := sigCombination
  Law observed :=
      Omega.And
        (∀ v : Vec5, Omega.Iff (Admissible v)
          (Omega.Exists (fun n : Atom → Omega.Nat => Omega.Eq v (observed.readout () () n))))
        (Omega.And
          (∀ v : Vec5, Admissible v → Omega.Eq (combination (multiplicity v)) v)
          (Omega.Exists (fun n : Atom → Omega.Nat => Omega.Exists (fun m : Atom → Omega.Nat =>
            Omega.And (Omega.Eq (combination n) (combination m))
              (Omega.Not (Omega.Eq (n .e4) (m .e4)))))))

private theorem rejected_law : ¬ arena.Law rejectedCombination := fun h => by
  obtain ⟨_, e⟩ := (h.1 (atom .e1)).mp first_admissible
  exact absurd (show (1 : Int) = 0 from congrArg Vec5.a e) (by decide)

def source : Registration arena (type_of% @admissible_iff_sum_of_thirteen) where
  actual := actualCombination
  bridge := Iff.rfl
  variation := ⟨@admissible_iff_sum_of_thirteen, rejectedCombination, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCombination rejectedCombination rejected_law
  dependence := dependenceCombination

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@admissible_iff_sum_of_thirteen) (Realization sigCombination) Unit Unit where
  unitName := .str ``admissible_iff_sum_of_thirteen "audit"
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
  readout := some (realize sigCombination (fun _ _ n => combination n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "arg", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdmissibleIffSumOfThirteen

namespace ThirteenAreTheIndecomposables

private abbrev arena : Arena where
  signature := sigGenerator
  Law observed :=
      Omega.And
        (∀ v : Vec5, Omega.Iff (Indecomposable v)
          (Omega.Exists (fun i : Atom => Omega.Eq v (observed.readout () () i))))
        (∀ S : Vec5 → Prop, (∀ v, S v → Admissible v) →
          (∀ v, Admissible v → Omega.Exists (fun l : Omega.List Vec5 =>
            Omega.And (∀ x, Omega.List.Mem x l → S x) (Omega.Eq v (sumList l)))) →
          ∀ i : Atom, S (atom i))

private theorem rejected_law : ¬ arena.Law rejectedGenerator := fun h =>
  ((h.1 .zero).mpr ⟨.e1, rfl⟩).2.1 rfl

def source : Registration arena (type_of% @thirteen_are_the_indecomposables) where
  actual := actualGenerator
  bridge := Iff.rfl
  variation := ⟨@thirteen_are_the_indecomposables, rejectedGenerator, rejected_law⟩
  sensitivity := sensitivity arena.Law actualGenerator rejectedGenerator rejected_law
  dependence := dependenceGenerator

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@thirteen_are_the_indecomposables) (Realization sigGenerator) Unit Unit where
  unitName := .str ``thirteen_are_the_indecomposables "audit"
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
  readout := some (realize sigGenerator (fun _ _ i => atom i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "arg", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThirteenAreTheIndecomposables

namespace SolutionsWithLastCoordinateZero

private abbrev arena : Arena where
  signature := sigCombination
  Law observed := ∀ (v : Vec5),
      Omega.Iff (Omega.And (Admissible v) (Omega.Eq v.e Omega.Int.zero))
        (Omega.Exists (fun n : Atom → Omega.Nat => Omega.And (Omega.Eq v (observed.readout () () n))
          (Omega.And (Omega.Eq (n .e5) 0) (Omega.And (Omega.Eq (n .v) 0)
            (Omega.And (Omega.Eq (n .vb) 0) (Omega.And (Omega.Eq (n .w) 0)
              (Omega.And (Omega.Eq (n .wb) 0) (Omega.Eq (n .z) 0))))))))

private theorem rejected_law : ¬ arena.Law rejectedCombination := fun h => by
  obtain ⟨_, e, _⟩ := (h (atom .e1)).mp ⟨first_admissible, rfl⟩
  exact absurd (show (1 : Int) = 0 from congrArg Vec5.a e) (by decide)

def source : Registration arena (type_of% @solutions_with_last_coordinate_zero) where
  actual := actualCombination
  bridge := Iff.rfl
  variation := ⟨@solutions_with_last_coordinate_zero, rejectedCombination, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCombination rejectedCombination rejected_law
  dependence := dependenceCombination

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@solutions_with_last_coordinate_zero) (Realization sigCombination) Unit Unit where
  unitName := .str ``solutions_with_last_coordinate_zero "audit"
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
  readout := some (realize sigCombination (fun _ _ n => combination n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SolutionsWithLastCoordinateZero

end

end Reg.D5.S3.Combinatorics.IntegerCones.ThirteenGenerators
