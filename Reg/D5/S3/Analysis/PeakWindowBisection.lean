import D5.S3.Analysis.PeakWindowBisection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a reading and of the result of a run. The statement on the end of the halving is
not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.PeakWindowBisection

open _root_.D5.S3.Analysis.PeakWindowBisection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega
open Omega.WindowBisection

noncomputable section

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Equivalent x y) :=
  Int.decEq (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Lt x y) :=
  inferInstanceAs (Decidable (FiniteRatio.Le x y ∧ ¬ FiniteRatio.Equivalent x y))

private abbrev sigReading : Signature :=
  signature (Σ _ : Int, Σ _ : Nat → Int, Σ _ : Nat, Nat) (fun _ => Nat) (fun _ => FiniteRatio)

private def actualReading : Realization sigReading :=
  realize sigReading (fun _ q k => reading q.1 q.2.1 q.2.2.1 q.2.2.2 k) (fun e => nomatch e)

/-- Every reading is replaced by zero. -/
private def rejectedReading : Realization sigReading :=
  realize sigReading (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependenceReading : ObservationalDependence sigReading actualReading := by
  intro ⟨⟩
  exact ⟨⟨1, fun _ => 0, 1, 0⟩, 0, 1, fun h => absurd (congrArg FiniteRatio.denPred h) (by decide)⟩

private abbrev sigRun : Signature :=
  signature (Nat → Nat → Bool) (fun _ => Nat) (fun _ => Bool)

private def actualRun : Realization sigRun :=
  realize sigRun (fun _ accept levels => certify accept levels 0 0) (fun e => nomatch e)

/-- Every run is replaced by a successful one. -/
private def rejectedRun : Realization sigRun :=
  realize sigRun (fun _ _ _ => true) (fun e => nomatch e)

private theorem dependenceRun : ObservationalDependence sigRun actualRun := by
  intro ⟨⟩
  exact ⟨fun d _ => Nat.rec false (fun _ _ => true) d, 0, 1, fun h => nomatch h⟩

namespace AtMostOneOccurrence

private abbrev arena : Arena where
  signature := sigReading
  Law observed := ∀ (w : Omega.Int) (_ : Omega.Not (Omega.Eq w Omega.Int.zero))
      (y : Omega.Nat → Omega.Int) (n d k : Omega.Nat) (report error : FiniteRatio)
      (_ : FiniteRatio.Le (observed.readout () ⟨w, y, n, d⟩ k) (report.add error))
      (_ : FiniteRatio.Lt (report.add error) (fourFifths.add fourFifths)),
      AtMostOne w y n d k

private theorem rejected_law : ¬ arena.Law rejectedReading := fun h =>
  absurd (h 1 (by decide) (fun _ => 0) 2 0 0 .zero .zero (by decide) (by decide) 0 1
    (Nat.succ_pos _) (Nat.lt_succ_self _) ⟨.mk 0, .mk 1⟩ ⟨.mk 0, .mk 1⟩) (by decide)

def source : Registration arena (type_of% @at_most_one_occurrence) where
  actual := actualReading
  bridge := Iff.rfl
  variation := ⟨@at_most_one_occurrence, rejectedReading, rejected_law⟩
  sensitivity := sensitivity arena.Law actualReading rejectedReading rejected_law
  dependence := dependenceReading

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@at_most_one_occurrence) (Realization sigReading) Unit Unit where
  unitName := .str ``at_most_one_occurrence "audit"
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
  readout := some (realize sigReading (fun _ q k => reading q.1 q.2.1 q.2.2.1 q.2.2.2 k) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PeakWindowBisection
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn",
        "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtMostOneOccurrence

namespace SuccessfulRunExcludesRepetition

private abbrev arena : Arena where
  signature := sigRun
  Law observed := ∀ (w : Omega.Int) (_ : Omega.Not (Omega.Eq w Omega.Int.zero))
      (y : Omega.Nat → Omega.Int) (n : Omega.Nat) (accept : Omega.Nat → Omega.Nat → Omega.Bool)
      (report error : Omega.Nat → Omega.Nat → FiniteRatio)
      (_ : ∀ d k, FiniteRatio.Le (reading w y n d k) ((report d k).add (error d k)))
      (_ : ∀ d k, Omega.Eq (accept d k) Omega.Bool.true →
      FiniteRatio.Lt ((report d k).add (error d k)) (fourFifths.add fourFifths))
      (levels : Omega.Nat) (_ : Omega.Eq (observed.readout () accept levels) Omega.Bool.true)
      (i j : Omega.Nat) (_ : Omega.Nat.lt i n) (_ : Omega.Nat.lt j n) (_ : InWindow w 0 0 (y i))
      (_ : Omega.Eq (y i) (y j)),
      Omega.Eq i j

private theorem rejected_law : ¬ arena.Law rejectedRun := fun h =>
  absurd (h 1 (by decide) (fun _ => 0) 2 (fun _ _ => false) (fun d k => reading 1 (fun _ => 0) 2 d
    k)
    (fun _ _ => .zero) (fun _ _ => FiniteRatio.le_of_equivalent
      (FiniteRatio.equivalent_symm (rationalRingLaws.add_zero _))) (fun _ _ e => nomatch e) 0 rfl 0
        1
        (Nat.succ_pos _) (Nat.lt_succ_self _) ⟨.mk 0, .mk 1⟩ rfl) (by decide)

def source : Registration arena (type_of% @successful_run_excludes_repetition) where
  actual := actualRun
  bridge := Iff.rfl
  variation := ⟨@successful_run_excludes_repetition, rejectedRun, rejected_law⟩
  sensitivity := sensitivity arena.Law actualRun rejectedRun rejected_law
  dependence := dependenceRun

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@successful_run_excludes_repetition) (Realization sigRun) Unit Unit where
  unitName := .str ``successful_run_excludes_repetition "audit"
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
  readout := some (realize sigRun (fun _ accept levels => certify accept levels 0 0) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PeakWindowBisection
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SuccessfulRunExcludesRepetition

end

end Reg.D5.S3.Analysis.PeakWindowBisection
