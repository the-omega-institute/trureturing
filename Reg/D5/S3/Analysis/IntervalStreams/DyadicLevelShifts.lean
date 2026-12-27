import D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of a sequence of intervals and of an exponent in the statements on level shifts. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.DyadicLevelShifts

open _root_.D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio RatioInterval)
open Omega.RatioInterval
open Omega.FiniteRatio (Le Lt zero one dyadic twoPow)
open Omega.RatioInterval.Sequence (IsDyadic DyadicRate sample shift shrinking below above
  inverseLevel magnitudeLevel gapLevel)

noncomputable section

private instance (x y : FiniteRatio) : Decidable (Le x y) :=
  inferInstanceAs (Decidable (_ ≤ (_ : Int)))

private instance (I J : RatioInterval) : Decidable (I.Inside J) :=
  inferInstanceAs (Decidable (Le _ _ ∧ Le _ _))

private abbrev sig : Signature :=
  signature Unit (fun _ => Nat → RatioInterval) (fun _ => Nat → RatioInterval)

private def actual : Realization sig :=
  realize sig (fun _ _ I => I) (fun e => nomatch e)

/-- The sequence with the interval `[0, 0]` at every level. -/
private abbrev Z : Nat → RatioInterval := fun _ => ⟨zero, zero⟩

/-- The sequence with lower endpoint `1` and upper endpoint `0` at every level. -/
private abbrev N : Nat → RatioInterval := fun _ => ⟨one, zero⟩

/-- Every sequence is replaced by `N`. -/
private def allReversed : Realization sig :=
  realize sig (fun _ _ _ => N) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), Z, N, fun h =>
    absurd (show (0 : Int) = 1 from congrArg (fun I : Nat → RatioInterval => (I 0).lower.num) h)
      (by decide)⟩

private abbrev natSig : Signature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def actualNat : Realization natSig :=
  realize natSig (fun _ _ n => n) (fun e => nomatch e)

/-- Every number is read as `1`. -/
private def allOne : Realization natSig :=
  realize natSig (fun _ _ _ => 1) (fun e => nomatch e)

/-- Every number is read as `0`. -/
private def allZero : Realization natSig :=
  realize natSig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem natDependence : ObservationalDependence natSig actualNat := by
  intro _
  exact ⟨(), 0, 1, fun h : (0 : Nat) = 1 => absurd h (by decide)⟩

private theorem dyadicZero : IsDyadic Z := Sequence.isDyadic_const zero

private theorem dyadicOne : IsDyadic (fun _ => ⟨one, one⟩) := Sequence.isDyadic_const one

namespace Sampling

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Nat → RatioInterval} {f : Nat → Nat} (_ : Sequence.Ordered I)
      (_ : Sequence.Nested I) (_ : ∀ k, Le (I (f k)).width.abs (dyadic k)),
      IsDyadic (sample (Omega.Arithmetic.runningMax f) (R.readout () () I))

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  exact absurd ((h (f := id) dyadicZero.ordered dyadicZero.nested dyadicZero.rate).ordered 0)
    (by decide : ¬ Le one zero)

def source : Registration arena (type_of% @sampling_reaches_dyadic_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sampling_reaches_dyadic_rate, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sampling_reaches_dyadic_rate) (Realization sig) Unit Unit where
  unitName := .str ``sampling_reaches_dyadic_rate "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sampling

namespace OverlapAfterSampling

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I J : Nat → RatioInterval} (_ : Sequence.Nested I) (_ : Sequence.Nested J)
      (_ : Sequence.Overlap I J) (f g : Nat → Nat),
      Sequence.Overlap (sample f (R.readout () () I)) (sample g J)

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  have o : Le zero zero := by decide
  exact absurd (h dyadicZero.nested dyadicZero.nested (fun _ => ⟨o, o⟩) id id 0).1
    (by decide : ¬ Le one zero)

def source : Registration arena (type_of% @overlap_after_sampling) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@overlap_after_sampling, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@overlap_after_sampling) (Realization sig) Unit Unit where
  unitName := .str ``overlap_after_sampling "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OverlapAfterSampling

namespace RateModuli

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ μ : FiniteRatio → Nat,
        (∀ I : Nat → RatioInterval, DyadicRate I → Sequence.Modulus μ I) ↔
          ∀ ε, Lt zero ε → Le (dyadic (μ ε)) ε) ∧
      ∀ I : Nat → RatioInterval, DyadicRate I →
        Sequence.Modulus (fun ε => ε.denPred) (R.readout () () I)

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  exact absurd (h.2 Z dyadicZero.rate one.half ⟨show Le zero one.half by decide,
    fun e : (_ : Int) = _ => absurd e (by decide)⟩ 1 (Nat.le_refl 1)) (by decide)

def source : Registration arena (type_of% @dyadic_rate_moduli) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dyadic_rate_moduli, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dyadic_rate_moduli) (Realization sig) Unit Unit where
  unitName := .str ``dyadic_rate_moduli "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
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

end RateModuli

namespace SumShift

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ c : FiniteRatio, IsDyadic (Sequence.const c)) ∧
      (∀ I : Nat → RatioInterval, IsDyadic I → IsDyadic (Sequence.neg (R.readout () () I))) ∧
      (∀ I J : Nat → RatioInterval, IsDyadic I → IsDyadic J →
        IsDyadic (Sequence.add (sample (shift Nat.zero.succ) I) (sample (shift Nat.zero.succ) J))) ∧
      IsDyadic shrinking ∧
      ∀ k m n : Nat, Nat.le m k →
        Lt (dyadic k) (RatioInterval.add (shrinking m) (shrinking n)).width ∧
          Lt (dyadic k) (RatioInterval.add (shrinking n) (shrinking m)).width

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  exact absurd ((h.2.1 Z dyadicZero).ordered 0) (by decide : ¬ Le zero.neg one.neg)

def source : Registration arena (type_of% @sum_level_shift) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_level_shift, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_level_shift) (Realization sig) Unit Unit where
  unitName := .str ``sum_level_shift "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SumShift

namespace ProductShift

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I J : Nat → RatioInterval} (_ : IsDyadic I) (_ : IsDyadic J),
      (∀ s t : Nat, Le (I t.succ).magnitude (twoPow s) → Le (J s.succ).magnitude (twoPow t) →
        IsDyadic (Sequence.mul (sample (shift t.succ) I) (sample (shift s.succ) J))) ∧
      IsDyadic (Sequence.mul (sample (shift (magnitudeLevel J).succ) (R.readout () () I))
        (sample (shift (magnitudeLevel I).succ) J))

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  exact absurd ((h dyadicZero dyadicOne).2.rate 1) (by decide)

def source : Registration arena (type_of% @product_level_shift) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_level_shift, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_level_shift) (Realization sig) Unit Unit where
  unitName := .str ``product_level_shift "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductShift

namespace ProductSharp

private abbrev arena : Arena where
  signature := natSig
  Law R := ∀ s t : Nat,
      (IsDyadic (below s) ∧ ∀ j, Le (below (R.readout () () s) j).magnitude (twoPow s)) ∧
      ∀ k m n : Nat, Nat.lt Nat.zero (shift t (shift s k)) →
        (Nat.le m (shift t k) → Lt (dyadic k) (RatioInterval.mul (below s m) (below t n)).width) ∧
          (Nat.le m (shift s k) → Lt (dyadic k) (RatioInterval.mul (below s n) (below t m)).width)

private theorem rejected_law : ¬ arena.Law allOne := by
  intro h
  exact absurd ((h 0 0).1.2 0) (by decide)

def source : Registration arena (type_of% @product_shift_sharp) where
  actual := actualNat
  bridge := Iff.rfl
  variation := ⟨@product_shift_sharp, allOne, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNat allOne rejected_law
  dependence := natDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_shift_sharp) (Realization natSig) Unit Unit where
  unitName := .str ``product_shift_sharp "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductSharp

namespace InverseShift

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Nat → RatioInterval} (_ : IsDyadic I) (N : Nat),
      (∀ t : Nat, Le (dyadic t) (I N).lower ∨ Le (I N).upper (dyadic t).neg →
        Sequence.AvoidsZero (Sequence.inv (sample (inverseLevel N t) I)) ∧
          IsDyadic (Sequence.inv (sample (inverseLevel N t) (R.readout () () I)))) ∧
      (RatioInterval.AvoidsZero (I N) →
        Sequence.AvoidsZero (Sequence.inv (sample (inverseLevel N (gapLevel (I N))) I)) ∧
          IsDyadic (Sequence.inv (sample (inverseLevel N (gapLevel (I N))) I)))

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  exact absurd (((h dyadicOne 0).1 0 (.inl (by decide))).2.rate 1) (by decide)

def source : Registration arena (type_of% @inverse_level_shift) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_level_shift, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_level_shift) (Realization sig) Unit Unit where
  unitName := .str ``inverse_level_shift "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseShift

namespace InverseSharp

private abbrev arena : Arena where
  signature := natSig
  Law R := ∀ t : Nat, IsDyadic (above t) ∧
      ∀ k m : Nat, Nat.le (Nat.succ (Nat.succ Nat.zero)) (shift t k) →
        Nat.lt m (inverseLevel Nat.zero t k) →
        Lt (dyadic k) (RatioInterval.inv (above (R.readout () () t) m)).width

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  have l : Le (dyadic 1) (RatioInterval.inv (above 0 2)).width :=
    ((h 1).2 1 2 (Nat.le_refl 2) (Nat.le_refl 3)).1
  exact absurd l (by decide)

def source : Registration arena (type_of% @inverse_shift_sharp) where
  actual := actualNat
  bridge := Iff.rfl
  variation := ⟨@inverse_shift_sharp, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actualNat allZero rejected_law
  dependence := natDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_shift_sharp) (Realization natSig) Unit Unit where
  unitName := .str ``inverse_shift_sharp "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseSharp

end

end Reg.D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
