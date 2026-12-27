import D5.S3.Analysis.IntervalStreams.FiniteStateStreams
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of a sequence of intervals and of an index in the statements on finite machines. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.FiniteStateStreams

open _root_.D5.S3.Analysis.IntervalStreams.FiniteStateStreams
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio RatioInterval)
open Omega.RatioInterval
open Omega.IntervalMachine
open Omega.FiniteRatio (Le Lt Equivalent zero one dyadic)

noncomputable section

private instance (x y : FiniteRatio) : Decidable (Le x y) :=
  inferInstanceAs (Decidable (_ ≤ (_ : Int)))

private abbrev sig : Signature :=
  signature Unit (fun _ => Nat → RatioInterval) (fun _ => Nat → RatioInterval)

private def actual : Realization sig :=
  realize sig (fun _ _ I => I) (fun e => nomatch e)

/-- The sequence with the interval `[0, 0]` at every level. -/
private abbrev Z : Nat → RatioInterval := fun _ => RatioInterval.point zero

/-- The sequence with the interval `[1, 1]` at every level. -/
private abbrev N : Nat → RatioInterval := fun _ => RatioInterval.point one

/-- Every sequence is replaced by `Z`. -/
private def allZero : Realization sig :=
  realize sig (fun _ _ _ => Z) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), Z, N, fun h =>
    absurd (show (0 : Int) = 1 from congrArg (fun I : Nat → RatioInterval => (I 0).lower.num) h)
      (by decide)⟩

private abbrev natSig : Signature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def actualNat : Realization natSig :=
  realize natSig (fun _ _ n => n) (fun e => nomatch e)

/-- Every number is read as `0`. -/
private def numberZero : Realization natSig :=
  realize natSig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem natDependence : ObservationalDependence natSig actualNat := by
  intro _
  exact ⟨(), 0, 1, fun h : (0 : Nat) = 1 => absurd h (by decide)⟩

private theorem settledZero : SettledFrom Z 0 := by
  have o : Le zero zero := by decide
  exact fun _ _ _ _ => ⟨o, o⟩

private theorem stopNested (n : Nat) : Sequence.Nested (shrinkThenStop n) :=
  (state_count_sharp n).1.nested

namespace SettlingLevel

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Nat → RatioInterval} (_ : Sequence.Nested I) (n : Nat),
      GeneratedBy I n.succ ↔ SettledFrom (R.readout () () I) n

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  exact (state_count_sharp 0).2.2 ((h (stopNested 0) 0).2 settledZero)

def source : Registration arena (type_of% @generated_iff_settled) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@generated_iff_settled, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@generated_iff_settled) (Realization sig) Unit Unit where
  unitName := .str ``generated_iff_settled "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.FiniteStateStreams
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SettlingLevel

namespace StateCount

private abbrev arena : Arena where
  signature := natSig
  Law R := ∀ n : Nat, Sequence.IsDyadic (shrinkThenStop n) ∧
      GeneratedBy (shrinkThenStop n) n.succ.succ ∧
      ¬ GeneratedBy (shrinkThenStop (R.readout () () n)) n.succ

private theorem rejected_law : ¬ arena.Law numberZero := by
  intro h
  exact (h 1).2.2 (state_count_sharp 0).2.1

def source : Registration arena (type_of% @state_count_sharp) where
  actual := actualNat
  bridge := Iff.rfl
  variation := ⟨@state_count_sharp, numberZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNat numberZero rejected_law
  dependence := natDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@state_count_sharp) (Realization natSig) Unit Unit where
  unitName := .str ``state_count_sharp "audit"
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
  readout := some (realize natSig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.FiniteStateStreams
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end StateCount

namespace RationalLimits

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ I : Nat → RatioInterval, Sequence.Nested I → ∀ n : Nat,
        (GeneratedBy I n.succ ∧ Shrinks I) ↔
          ∃ r, ∀ k, Nat.le n k →
            RatioInterval.Same (R.readout () () I k) (RatioInterval.point r)) ∧
      ∀ r : FiniteRatio, Sequence.IsDyadic (Sequence.const r) ∧
        GeneratedBy (Sequence.const r) Nat.zero.succ

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  exact (state_count_sharp 0).2.2
    ((h.1 _ (stopNested 0) 0).2 ⟨zero, fun _ _ => ⟨rfl, rfl⟩⟩).1

def source : Registration arena (type_of% @finite_states_iff_rational) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_states_iff_rational, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_states_iff_rational) (Realization sig) Unit Unit where
  unitName := .str ``finite_states_iff_rational "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.FiniteStateStreams
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "arg", "arg", "body", "body", "body", "fn",
        "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RationalLimits

namespace LimitOfMachine

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Nat → RatioInterval} (_ : Sequence.Nested I)
      (_ : Sequence.DyadicRate I) {n : Nat} (_ : GeneratedBy I n.succ),
      ∃ r, (∀ k, Nat.le n k →
          RatioInterval.Same (R.readout () () I k) (RatioInterval.point r)) ∧
        (∀ k, Le (I k).lower r ∧ Le r (I k).upper) ∧
        ∀ x, (∀ k, Le (I k).lower x ∧ Le x (I k).upper) → Equivalent x r

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  have c := finite_states_iff_rational.2 one
  obtain ⟨r, a, b, _⟩ := h c.1.nested c.1.rate c.2
  have l : Le one zero := Omega.FiniteRatio.le_trans (b 0).1
    (show _ ≤ (_ : Int) from Int.le_of_eq (a 0 (Nat.le_refl 0)).1.symm)
  exact absurd l (by decide)

def source : Registration arena (type_of% @finite_state_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_state_limit, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_state_limit) (Realization sig) Unit Unit where
  unitName := .str ``finite_state_limit "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.FiniteStateStreams
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "body",
        "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LimitOfMachine

namespace FinitelyManyValues

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Nat → RatioInterval} (_ : Sequence.Nested I),
      (∃ values, ExactValues I values) ↔ ∃ n, SettledFrom (R.readout () () I) n

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  have nested := Sequence.isDyadic_shrinking.nested
  obtain ⟨n, s⟩ := (settles_iff_finitely_many_values nested).1 ((h nested).2 ⟨0, settledZero⟩)
  exact not_generatedBy_halfPower n.succ ((generated_iff_settled nested n).2 s)

def source : Registration arena (type_of% @settles_iff_finitely_many_values) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@settles_iff_finitely_many_values, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@settles_iff_finitely_many_values) (Realization sig) Unit Unit where
  unitName := .str ``settles_iff_finitely_many_values "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.FiniteStateStreams
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FinitelyManyValues

end

end Reg.D5.S3.Analysis.IntervalStreams.FiniteStateStreams
