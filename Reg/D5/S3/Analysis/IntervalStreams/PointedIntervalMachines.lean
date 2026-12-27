import D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the machine of a sequence, of the machines of a sum, a product, an inverse and a
reindexed sequence, and of the number of states. The statements on the quadratic machines and on
overlapping as an equivalence relation are not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.PointedIntervalMachines

open _root_.D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.IntervalMachine
open Omega.FiniteRatio (Le dyadic twoPow)

noncomputable section

universe u v w x

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Equivalent x y) :=
  Int.decEq (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (I J : RatioInterval) : Decidable (RatioInterval.Overlap I J) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _ ∧ FiniteRatio.Le _ _))

/-- The sequence with the interval `[0, 0]` at every level. -/
private abbrev Z : Nat → RatioInterval := fun _ => ⟨.zero, .zero⟩

private theorem dyadicZero : RatioInterval.Sequence.IsDyadic Z :=
  RatioInterval.Sequence.isDyadic_const .zero

/-- The machine with one state that emits the interval `I` at every index. -/
private abbrev steady (I : RatioInterval) : Machine RatioInterval PUnit.{u + 1} :=
  ⟨PUnit.unit, fun s => (I, some s)⟩

private theorem steady_readout (I : RatioInterval) (k : Nat) :
    (steady.{u} I).readout k = some I :=
  congrArg (Option.map fun _ => I) (show (steady.{u} I).state k = some PUnit.unit from
    Nat.rec rfl (fun _ ih => congrArg (steady.{u} I).advance ih) k)

private theorem steady_dyadic (c : FiniteRatio) : IsDyadic (steady.{u} ⟨c, c⟩) :=
  ⟨fun _ => ⟨c, c⟩, steady_readout _, RatioInterval.Sequence.isDyadic_const c⟩

/-- A machine whose first interval has lower endpoint 1 and upper endpoint 0. -/
private theorem reversed {S : Type u} {M : Machine RatioInterval S}
    (first : M.readout 0 = some ⟨.one, .zero⟩) (h : IsDyadic M) : False := by
  obtain ⟨I, reads, dyadic⟩ := h
  have e := dyadic.ordered 0
  rw [← Option.some.inj (first.symm.trans (reads 0))] at e
  exact absurd (show Le .one .zero from e) (by decide)

private abbrev sigSequence : Signature :=
  signature (Unit) (fun _ => Nat → RatioInterval) (fun _ => Machine RatioInterval Nat)

private def actualSequence : Realization sigSequence :=
  realize sigSequence (fun _ _ I => Machine.ofStream I) (fun e => nomatch e)

/-- Every sequence is replaced by the zero sequence. -/
private def rejectedSequence : Realization sigSequence :=
  realize sigSequence (fun _ _ _ => Machine.ofStream Z) (fun e => nomatch e)

private theorem dependenceSequence : ObservationalDependence sigSequence actualSequence := by
  intro ⟨⟩
  exact ⟨(), fun _ => ⟨.zero, .zero⟩, fun _ => ⟨.one, .one⟩, fun h => absurd (congrArg
    (fun M : Machine RatioInterval Nat => (M.output 0).lower.num) h) (by decide)⟩

private abbrev sigSum : Signature :=
  signature (Σ S : Type u, Σ _ : Type v, Machine RatioInterval S)
    (fun p => Machine RatioInterval p.2.1) (fun p => Machine RatioInterval (p.1 × p.2.1))

private def actualSum : Realization sigSum.{u, v} :=
  realize sigSum (fun _ M N => add M.2.2 N) (fun e => nomatch e)

/-- Every emitted interval is replaced by the pair with endpoints 1 and 0. -/
private def rejectedSum : Realization sigSum.{u, v} :=
  realize sigSum
    (fun _ M N => ⟨(M.2.2.start, N.start), fun s => (⟨.one, .zero⟩, some s)⟩)
    (fun e => nomatch e)

private theorem dependenceSum : ObservationalDependence sigSum.{u, v} actualSum := by
  intro ⟨⟩
  exact ⟨⟨PUnit, PUnit, steady ⟨.zero, .zero⟩⟩, steady ⟨.zero, .zero⟩, steady ⟨.one, .one⟩, fun h =>
    absurd (congrArg (fun M : Machine RatioInterval (PUnit × PUnit) => (M.output M.start).lower.num)
      h) (by decide)⟩

set_option linter.checkUnivs false in
private abbrev sigProduct : Signature :=
  signature (Σ S : Type u, Σ T : Type v, Σ _ : Machine RatioInterval S, Σ _ : Machine RatioInterval
    T, Nat)
    (fun _ => Nat) (fun p => Machine RatioInterval (p.1 × p.2.1))

private def actualProduct : Realization sigProduct.{u, v} :=
  realize sigProduct (fun _ q t => mul q.2.2.2.2 t q.2.2.1 q.2.2.2.1) (fun e => nomatch e)

/-- Every emitted interval is replaced by the pair with endpoints 1 and 0. -/
private def rejectedProduct : Realization sigProduct.{u, v} :=
  realize sigProduct
    (fun _ q _ => ⟨(q.2.2.1.start, q.2.2.2.1.start), fun s => (⟨.one, .zero⟩, some s)⟩)
    (fun e => nomatch e)

private theorem dependenceProduct : ObservationalDependence sigProduct.{u, v} actualProduct := by
  intro ⟨⟩
  exact ⟨⟨ULift Nat, PUnit, ⟨⟨0⟩, fun k => (⟨.ofInt k.down, .ofInt k.down⟩, some ⟨k.down + 1⟩)⟩,
    steady ⟨.one, .one⟩, 0⟩, 0, 1, fun h => absurd (congrArg
      (fun M : Machine RatioInterval (ULift Nat × PUnit) => (M.output M.start).lower.num) h)
        (by decide)⟩

private abbrev sigInverse : Signature :=
  signature (Σ S : Type u, Σ _ : Machine RatioInterval S, Nat)
    (fun _ => Nat) (fun p => Machine RatioInterval p.1)

private def actualInverse : Realization sigInverse.{u} :=
  realize sigInverse (fun _ q t => inv q.2.2 t q.2.1) (fun e => nomatch e)

/-- Every emitted interval is replaced by the pair with endpoints 1 and 0. -/
private def rejectedInverse : Realization sigInverse.{u} :=
  realize sigInverse
    (fun _ q _ => ⟨q.2.1.start, fun s => (⟨.one, .zero⟩, some s)⟩)
    (fun e => nomatch e)

private theorem dependenceInverse : ObservationalDependence sigInverse.{u} actualInverse := by
  intro ⟨⟩
  exact ⟨⟨ULift Nat, ⟨⟨0⟩, fun k => (⟨.ofInt k.down, .ofInt k.down⟩, some ⟨k.down + 1⟩)⟩, 0⟩, 0, 1,
    fun h => absurd (congrArg
      (fun M : Machine RatioInterval (ULift Nat) => (M.output M.start).lower.num) h) (by decide)⟩

private abbrev sigCount : Signature :=
  signature (Type) (fun p => List p) (fun _ => Nat)

private def actualCount : Realization sigCount :=
  realize sigCount (fun _ _ states => states.length) (fun e => nomatch e)

/-- Every number of states is replaced by zero. -/
private def rejectedCount : Realization sigCount :=
  realize sigCount (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependenceCount : ObservationalDependence sigCount actualCount := by
  intro ⟨⟩
  exact ⟨Unit, [], [()], fun h => nomatch h⟩

private abbrev sigResampled : Signature :=
  signature (Σ S : Type u, Machine RatioInterval S)
    (fun _ => FiniteRatio → Nat) (fun p => Machine RatioInterval (p.1 × Nat))

private def actualResampled : Realization sigResampled.{u} :=
  realize sigResampled (fun _ q μ => Machine.resample (RatioInterval.Sequence.sampleLevel μ) q.2)
    (fun e => nomatch e)

/-- Every emitted interval is replaced by the pair with endpoints 1 and 0. -/
private def rejectedResampled : Realization sigResampled.{u} :=
  realize sigResampled
    (fun _ q _ => ⟨(q.2.start, 0), fun s => (⟨.one, .zero⟩, some s)⟩)
    (fun e => nomatch e)

private theorem dependenceResampled : ObservationalDependence sigResampled.{u} actualResampled := by
  intro ⟨⟩
  exact ⟨⟨ULift Nat, ⟨⟨0⟩, fun k => (⟨.ofInt k.down, .ofInt k.down⟩, some ⟨k.down + 1⟩)⟩⟩,
    fun _ => 0, fun _ => 1, fun h => absurd (congrArg
      (fun M : Machine RatioInterval (ULift Nat × Nat) => (M.output M.start).lower.num) h)
        (by decide)⟩

namespace ClassDependsOnReachedStates

private abbrev arena : Arena where
  signature := sigSequence
  Law observed :=
      Omega.And
        (∀ I : Omega.Nat → RatioInterval,
          Omega.Iff (IsDyadic (observed.readout () () I)) (RatioInterval.Sequence.IsDyadic I))
        (∀ {S : Type u} (M : Machine RatioInterval S),
          Omega.Iff (IsDyadic M) (∀ k s, Omega.Eq (M.state k) (Omega.Option.some s) →
            Omega.And
              (Omega.And (RatioInterval.Ordered (M.output s)) (Le (M.output s).width.abs (dyadic
                k)))
              (Omega.Exists (fun t => Omega.And (Omega.Eq (M.next s) (Omega.Option.some t))
                (RatioInterval.Inside (M.output t) (M.output s))))))

private theorem rejected_law : ¬ arena.{u}.Law rejectedSequence := fun h =>
  absurd (show Le .one .zero from ((h.1 fun _ => ⟨.one, .zero⟩).mp
    ((class_depends_on_reached_states.{u}.1 Z).mpr dyadicZero)).ordered 0) (by decide)

def source : Registration arena.{u} (type_of% @class_depends_on_reached_states.{u}) where
  actual := actualSequence
  bridge := Iff.rfl
  variation := ⟨@class_depends_on_reached_states, rejectedSequence, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualSequence rejectedSequence rejected_law
  dependence := dependenceSequence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@class_depends_on_reached_states.{u}) (Realization sigSequence) Unit Unit where
  unitName := .str ``class_depends_on_reached_states "audit"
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
  readout := some (realize sigSequence (fun _ _ I => Machine.ofStream I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClassDependsOnReachedStates

namespace SumMachine

private abbrev arena : Arena where
  signature := sigSum.{u, v}
  Law observed := ∀ {S : Type u} {T : Type v} {S' : Type w} {T' : Type x}
      (M : Machine RatioInterval S) (N : Machine RatioInterval T) (M' : Machine RatioInterval S')
      (N' : Machine RatioInterval T'),
      Omega.And (IsDyadic M → IsDyadic N → IsDyadic (observed.readout () ⟨S, T, M⟩ N))
        (Overlap M M' → Overlap N N' → Overlap (add M N) (add M' N'))

private theorem rejected_law : ¬ arena.{u, v, w, x}.Law rejectedSum.{u, v} := fun h =>
  reversed rfl ((h (steady.{u} ⟨.zero, .zero⟩) (steady.{v} ⟨.zero, .zero⟩)
    (steady.{w} ⟨.zero, .zero⟩) (steady.{x} ⟨.zero, .zero⟩)).1 (steady_dyadic .zero)
      (steady_dyadic .zero))

def source : Registration arena.{u, v, w, x} (type_of% @sum_machine.{u, v, w, x}) where
  actual := actualSum
  bridge := Iff.rfl
  variation := ⟨@sum_machine, rejectedSum, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w, x}.Law actualSum rejectedSum rejected_law
  dependence := dependenceSum

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_machine.{u, v, w, x}) (Realization sigSum.{u, v}) Unit Unit where
  unitName := .str ``sum_machine "audit"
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
  readout := some (realize sigSum (fun _ M N => add M.2.2 N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SumMachine

namespace ProductMachine

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sigProduct.{u, v}
  Law observed := ∀ {S : Type u} {T : Type v} {S' : Type w} {T' : Type x}
      (M : Machine RatioInterval S) (N : Machine RatioInterval T) (M' : Machine RatioInterval S')
      (N' : Machine RatioInterval T'),
      Omega.And
        (∀ s t, IsDyadic M → IsDyadic N →
          (∀ I, Omega.Eq (M.readout t.succ) (Omega.Option.some I) → Le I.magnitude (twoPow s)) →
          (∀ J, Omega.Eq (N.readout s.succ) (Omega.Option.some J) → Le J.magnitude (twoPow t)) →
            IsDyadic (observed.readout () ⟨S, T, M, N, s⟩ t))
        (Omega.And
          (IsDyadic M → IsDyadic N → IsDyadic (mul (magnitudeLevel M) (magnitudeLevel N) M N))
          (∀ s t s' t', IsNested M → IsNested M' → IsNested N → IsNested N' → Overlap M M' →
            Overlap N N' → Overlap (mul s t M N) (mul s' t' M' N')))

private theorem rejected_law : ¬ arena.{u, v, w, x}.Law rejectedProduct.{u, v} := fun h =>
  reversed rfl ((h (steady.{u} ⟨.zero, .zero⟩) (steady.{v} ⟨.zero, .zero⟩)
    (steady.{w} ⟨.zero, .zero⟩) (steady.{x} ⟨.zero, .zero⟩)).1 0 0 (steady_dyadic .zero)
      (steady_dyadic .zero) (fun I e => by
        rw [← Option.some.inj (show some _ = some I from e)]
        decide) (fun I e => by
        rw [← Option.some.inj (show some _ = some I from e)]
        decide))

def source : Registration arena.{u, v, w, x} (type_of% @product_machine.{u, v, w, x}) where
  actual := actualProduct
  bridge := Iff.rfl
  variation := ⟨@product_machine, rejectedProduct, rejected_law⟩
  sensitivity := sensitivity arena.{u, v, w, x}.Law actualProduct rejectedProduct rejected_law
  dependence := dependenceProduct

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@product_machine.{u, v, w, x}) (Realization sigProduct.{u, v}) Unit Unit where
  unitName := .str ``product_machine "audit"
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
  readout := some (realize sigProduct (fun _ q t => mul q.2.2.2.2 t q.2.2.1 q.2.2.2.1) (fun e =>
    nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
    definition := none
    coordinates := #[0, 1, 4, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductMachine

namespace InverseMachine

private abbrev arena : Arena where
  signature := sigInverse.{u}
  Law observed := ∀ {S : Type u} {T : Type v} (M : Machine RatioInterval S)
      (N : Machine RatioInterval T) (_ : IsDyadic M) (_ : IsDyadic N),
      Omega.And
        (∀ n t, FarFromZero n t M →
          Omega.And (IsDyadic (observed.readout () ⟨S, M, n⟩ t))
            (Omega.And
              (∀ k I, Omega.Eq ((inv n t M).readout k) (Omega.Option.some I) →
                RatioInterval.AvoidsZero I)
              (∀ a b, Overlap (mul a b M (inv n t M))
                (Machine.ofStream (RatioInterval.Sequence.const FiniteRatio.one)))))
        (Omega.And
          (∀ n, (∀ I, Omega.Eq (M.readout n) (Omega.Option.some I) → RatioInterval.AvoidsZero I) →
            FarFromZero n (gapLevel n M) M)
          (∀ n t n' t', FarFromZero n t M → FarFromZero n' t' N → Overlap M N →
            Overlap (inv n t M) (inv n' t' N)))

private theorem rejected_law : ¬ arena.{u, v}.Law rejectedInverse.{u} := fun h =>
  reversed rfl ((h (steady.{u} ⟨.one, .one⟩) (steady.{v} ⟨.one, .one⟩) (steady_dyadic .one)
    (steady_dyadic .one)).1 0 0 (fun I e => by
      rw [← Option.some.inj (show some _ = some I from e)]
      exact .inl (by decide))).1

def source : Registration arena.{u, v} (type_of% @inverse_machine.{u, v}) where
  actual := actualInverse
  bridge := Iff.rfl
  variation := ⟨@inverse_machine, rejectedInverse, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actualInverse rejectedInverse rejected_law
  dependence := dependenceInverse

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_machine.{u, v}) (Realization sigInverse.{u}) Unit Unit where
  unitName := .str ``inverse_machine "audit"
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
  readout := some (realize sigInverse (fun _ q t => inv q.2.2 t q.2.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
    definition := none
    coordinates := #[0, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body",
        "body", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseMachine

namespace FiniteStateSequencesAreMachineReadouts

private abbrev arena : Arena where
  signature := sigCount
  Law observed := ∀ (I : Omega.Nat → RatioInterval) (n : Omega.Nat),
      Omega.Iff (GeneratedBy I n)
        (Omega.Exists (fun S : Type => Omega.Exists (fun states : Omega.List S =>
          Omega.And (Omega.Nat.le (observed.readout () S states) n) (Omega.And (∀ s, Omega.List.Mem
            s states)
            (Omega.Exists (fun M : Machine RatioInterval S =>
              Omega.Exists (fun J : Omega.Nat → RatioInterval =>
                Omega.And (M.Reads J) (RatioInterval.Sequence.Same I J))))))))

private theorem rejected_law : ¬ arena.Law rejectedCount := fun h => by
  obtain ⟨S, states, few, every, M, _⟩ := (finite_state_sequences_are_machine_readouts Z 0).mp
    ((h Z 0).mpr ⟨PUnit, [PUnit.unit], Nat.le_refl 0, fun _ => .head _, steady ⟨.zero, .zero⟩, Z,
      steady_readout _, fun _ => ⟨FiniteRatio.equivalent_refl _, FiniteRatio.equivalent_refl _⟩⟩)
  cases states with
  | nil => exact nomatch every M.start
  | cons _ _ => exact absurd few (Nat.not_succ_le_zero _)

def source : Registration arena (type_of% @finite_state_sequences_are_machine_readouts) where
  actual := actualCount
  bridge := Iff.rfl
  variation := ⟨@finite_state_sequences_are_machine_readouts, rejectedCount, rejected_law⟩
  sensitivity := sensitivity arena.Law actualCount rejectedCount rejected_law
  dependence := dependenceCount

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_state_sequences_are_machine_readouts) (Realization sigCount) Unit Unit where
  unitName := .str ``finite_state_sequences_are_machine_readouts "audit"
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
  readout := some (realize sigCount (fun _ _ states => states.length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteStateSequencesAreMachineReadouts

namespace ReindexedMachine

private abbrev arena : Arena where
  signature := sigResampled.{u}
  Law observed := ∀ {S : Type u} (M : Machine RatioInterval S) (I : Omega.Nat → RatioInterval)
      (μ : FiniteRatio → Omega.Nat) (_ : M.Reads I) (_ : RatioInterval.Sequence.Ordered I)
      (_ : RatioInterval.Sequence.Nested I) (_ : RatioInterval.Sequence.Modulus μ I),
      IsDyadic (observed.readout () ⟨S, M⟩ μ)

private theorem rejected_law : ¬ arena.{u}.Law rejectedResampled.{u} := fun h =>
  reversed rfl (h (steady.{u} ⟨.zero, .zero⟩) Z (fun _ => 0) (steady_readout _) dyadicZero.ordered
    dyadicZero.nested fun _ positive _ _ => positive.1)

def source : Registration arena.{u} (type_of% @reindexed_machine.{u}) where
  actual := actualResampled
  bridge := Iff.rfl
  variation := ⟨@reindexed_machine, rejectedResampled, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualResampled rejectedResampled rejected_law
  dependence := dependenceResampled

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reindexed_machine.{u}) (Realization sigResampled.{u}) Unit Unit where
  unitName := .str ``reindexed_machine "audit"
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
  readout := some (realize sigResampled (fun _ q μ => Machine.resample
    (RatioInterval.Sequence.sampleLevel μ) q.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReindexedMachine

end

end Reg.D5.S3.Analysis.IntervalStreams.PointedIntervalMachines
