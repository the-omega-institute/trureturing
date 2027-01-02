import D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of a sequence of intervals, of the machine of a rational constant, of the machine
of a polynomial, of the inverse machine and of a machine read at chosen steps. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines

open _root_.D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega Omega.Computability Omega.IntervalMachine
open Omega.FiniteRatio (Le dyadic twoPow)
open Omega.RatioInterval (point)
open Omega.RatioInterval.Sequence (const isDyadic_const sample shift)

noncomputable section

universe u v

/-- The comparisons of finite ratios are decided on their cross products. -/
private instance (x y : FiniteRatio) : Decidable (FiniteRatio.Le x y) :=
  Int.decLe (Int.mul x.num (Omega.IntRatio.denominator y.denPred))
    (Int.mul y.num (Omega.IntRatio.denominator x.denPred))

private instance (I : RatioInterval) : Decidable (RatioInterval.Ordered I) :=
  inferInstanceAs (Decidable (FiniteRatio.Le _ _))

/-- The class of all functions is closed under recursion. -/
private theorem every : RecursionClosed (fun _ : Nat → Nat => True) :=
  ⟨trivial, trivial, trivial, trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial⟩

private theorem computed {X : Type u} {Y : Type v} (c : Coding X) (d : Coding Y) (f : X → Y) :
    Computable (fun _ => True) c d f :=
  ⟨fun n => d.code (f (c.decode n)), trivial, fun x => congrArg (fun y => d.code (f y))
    (c.decode_code x)⟩

/-- An interval whose endpoints are not in order. -/
private abbrev reversed : RatioInterval := ⟨.one, .zero⟩

/-- The machine with one state that always emits this interval. -/
private abbrev broken {S : Type u} (s : S) : Machine RatioInterval S :=
  ⟨s, fun t => (reversed, some t)⟩

private theorem broken_not_dyadic {S : Type u} (s : S) : ¬ IsDyadic (broken s) := by
  rintro ⟨I, reads, dyadic⟩
  have first : reversed = I 0 := Option.some.inj (reads 0)
  exact absurd (first ▸ dyadic.ordered 0 : RatioInterval.Ordered reversed) (by decide)

/-- The machine with one state that always emits the point one. -/
private abbrev steady : Machine RatioInterval PUnit.{u + 1} :=
  ⟨⟨⟩, fun s => (point .one, some s)⟩

private theorem steady_reads : steady.{u}.Reads (const .one) := fun k =>
  congrArg (Option.map fun _ => point .one) (show steady.{u}.state k = some PUnit.unit from
    Nat.rec rfl (fun _ ih => congrArg steady.{u}.advance ih) k)

private theorem steady_computed : steady.{u}.Effective (fun _ => True) Coding.interval :=
  ⟨⟨fun _ => 0, fun _ => ⟨⟩, fun _ => rfl⟩, computed _ _ _⟩

/-- A machine that counts its steps. -/
private abbrev counter : Machine RatioInterval (ULift.{u} Nat) :=
  ⟨⟨0⟩, fun s => (point .one, some ⟨s.down + 1⟩)⟩

private abbrev sigStream : Signature :=
  signature (Unit) (fun _ => Nat → RatioInterval)
    (fun _ => Nat → RatioInterval)

private def actualStream : Realization sigStream :=
  realize sigStream (fun _ _ I => I) (fun e => nomatch e)

/-- Every interval is replaced by one whose endpoints are not in order. -/
private def rejectedStream : Realization sigStream :=
  realize sigStream (fun _ _ _ _ => reversed) (fun e => nomatch e)

private theorem dependenceStream : ObservationalDependence sigStream actualStream := by
  intro ⟨⟩
  exact ⟨(), const .zero, const .one, fun h =>
    absurd (congrArg (fun I : Nat → RatioInterval => (I 0).lower.num) h) (by decide)⟩

private abbrev sigConstant : Signature :=
  signature (Unit) (fun _ => FiniteRatio)
    (fun _ => Machine RatioInterval Nat)

private def actualConstant : Realization sigConstant :=
  realize sigConstant (fun _ _ r => Machine.ofStream (const r)) (fun e => nomatch e)

/-- Every emitted interval is replaced by one whose endpoints are not in order. -/
private def rejectedConstant : Realization sigConstant :=
  realize sigConstant (fun _ _ _ => broken 0) (fun e => nomatch e)

private theorem dependenceConstant : ObservationalDependence sigConstant actualConstant := by
  intro ⟨⟩
  exact ⟨(), .zero, .one, fun h =>
    absurd (congrArg (fun M : Machine RatioInterval Nat => (M.output 0).lower.num) h) (by decide)⟩

private abbrev sigValue : Signature :=
  signature (Σ _ : List FiniteRatio, Type u) (fun q => Machine RatioInterval q.2)
    (fun q => Machine RatioInterval q.2)

private def actualValue : Realization sigValue.{u} :=
  realize sigValue (fun _ q M => polynomial q.1 M) (fun e => nomatch e)

/-- Every emitted interval is replaced by one whose endpoints are not in order. -/
private def rejectedValue : Realization sigValue.{u} :=
  realize sigValue (fun _ _ M => broken M.start) (fun e => nomatch e)

private theorem dependenceValue : ObservationalDependence sigValue.{u} actualValue := by
  intro ⟨⟩
  exact ⟨⟨[.zero, .one], PUnit⟩, steady, ⟨⟨⟩, fun s => (point .zero, some s)⟩, fun h =>
    absurd (congrArg (fun M : Machine RatioInterval PUnit => (M.output ⟨⟩).lower.num) h) (by
      decide)⟩

private abbrev sigInverse : Signature :=
  signature (Σ S : Type u, Σ _ : Machine RatioInterval S, Nat) (fun _ => Nat)
    (fun p => Machine RatioInterval p.1)

private def actualInverse : Realization sigInverse.{u} :=
  realize sigInverse (fun _ q t => inv q.2.2 t q.2.1) (fun e => nomatch e)

/-- Every emitted interval is replaced by one whose endpoints are not in order. -/
private def rejectedInverse : Realization sigInverse.{u} :=
  realize sigInverse (fun _ q _ => broken q.2.1.start) (fun e => nomatch e)

private theorem dependenceInverse : ObservationalDependence sigInverse.{u} actualInverse := by
  intro ⟨⟩
  exact ⟨⟨_, counter, 0⟩, 0, 1, fun h =>
    absurd (congrArg (fun M : Machine RatioInterval (ULift.{u} Nat) => M.start.down) h) (by decide)⟩

private abbrev sigChosen : Signature :=
  signature (Σ S : Type u, Machine RatioInterval S) (fun _ => Nat → Nat)
    (fun p => Machine RatioInterval (p.1 × Nat))

private def actualChosen : Realization sigChosen.{u} :=
  realize sigChosen (fun _ q f => Machine.resample f q.2) (fun e => nomatch e)

/-- Every emitted interval is replaced by one whose endpoints are not in order. -/
private def rejectedChosen : Realization sigChosen.{u} :=
  realize sigChosen (fun _ q _ => broken (q.2.start, 0)) (fun e => nomatch e)

private theorem dependenceChosen : ObservationalDependence sigChosen.{u} actualChosen := by
  intro ⟨⟩
  exact ⟨⟨_, counter⟩, fun _ => 0, fun _ => 1, fun h =>
    absurd (congrArg (fun M : Machine RatioInterval (ULift.{u} Nat × Nat) => M.start.1.down) h)
      (by decide)⟩

namespace EffectiveStreamsIff

private abbrev arena : Arena where
  signature := sigStream
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : RecursionClosed C)
      (I : Omega.Nat → RatioInterval),
      Omega.Iff
        (Omega.Exists (fun S : Type => Omega.Exists (fun M : Machine RatioInterval S =>
          Omega.And (IsEffective C M) (M.Reads I))))
        (Omega.And (Computable C Coding.nat Coding.interval I)
          (RatioInterval.Sequence.IsDyadic (observed.readout () () I)))

private theorem rejected_law : ¬ arena.Law rejectedStream := fun h =>
  absurd (((h every (const .zero)).mp ((effective_streams_iff every _).mpr
    ⟨computed _ _ _, isDyadic_const _⟩)).2.ordered 0) (by decide)

def source : Registration arena (type_of% @effective_streams_iff) where
  actual := actualStream
  bridge := Iff.rfl
  variation := ⟨@effective_streams_iff, rejectedStream, rejected_law⟩
  sensitivity := sensitivity arena.Law actualStream rejectedStream rejected_law
  dependence := dependenceStream

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@effective_streams_iff) (Realization sigStream) Unit Unit where
  unitName := .str ``effective_streams_iff "audit"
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
  readout := some (realize sigStream (fun _ _ I => I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EffectiveStreamsIff

namespace EffectiveArithmetic

private abbrev arena : Arena where
  signature := sigConstant
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : RecursionClosed C),
      Omega.And
        (∀ r : FiniteRatio, IsEffective C (observed.readout () () r))
        (∀ {S : Type u} {T : Type v} {M : Machine RatioInterval S} {N : Machine RatioInterval T},
          IsEffective C M → IsEffective C N →
            Omega.And (Omega.And (IsEffective C (neg M)) (IsEffective C (add M N)))
              (Omega.And (IsEffective C (mul (magnitudeLevel M) (magnitudeLevel N) M N))
                (∀ s t,
                  (∀ I, Omega.Eq (M.readout t.succ) (Omega.Option.some I) →
                    Le I.magnitude (twoPow s)) →
                  (∀ J, Omega.Eq (N.readout s.succ) (Omega.Option.some J) →
                    Le J.magnitude (twoPow t)) →
                  IsEffective C (mul s t M N))))

private theorem rejected_law : ¬ arena.{u, v}.Law rejectedConstant := fun h =>
  broken_not_dyadic 0 ((h every).1 .zero).2

def source : Registration arena.{u, v} (type_of% @effective_arithmetic.{u, v}) where
  actual := actualConstant
  bridge := Iff.rfl
  variation := ⟨@effective_arithmetic, rejectedConstant, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actualConstant rejectedConstant rejected_law
  dependence := dependenceConstant

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@effective_arithmetic.{u, v}) (Realization sigConstant) Unit Unit where
  unitName := .str ``effective_arithmetic "audit"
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
  readout := some (realize sigConstant (fun _ _ r => Machine.ofStream (const r)) (fun e => nomatch
    e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EffectiveArithmetic

namespace EffectivePolynomial

private abbrev arena : Arena where
  signature := sigValue.{u}
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : RecursionClosed C)
      (p : Omega.List FiniteRatio) {S : Type u} {M : Machine RatioInterval S},
      Omega.And (IsEffective C M → IsEffective C (observed.readout () ⟨p, S⟩ M))
        (∀ {I : Omega.Nat → RatioInterval}, M.Reads I → (polynomial p M).Reads
          (sample (shift (evaluationLevel p M)) (RatioPolynomial.evaluate p I)))

private theorem rejected_law : ¬ arena.{u}.Law rejectedValue.{u} := fun h =>
  broken_not_dyadic _ ((h every [.one]).1
    ⟨steady_computed, _, steady_reads, isDyadic_const _⟩).2

def source : Registration arena.{u} (type_of% @effective_polynomial.{u}) where
  actual := actualValue
  bridge := Iff.rfl
  variation := ⟨@effective_polynomial, rejectedValue, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualValue rejectedValue rejected_law
  dependence := dependenceValue

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@effective_polynomial.{u}) (Realization sigValue.{u}) Unit Unit where
  unitName := .str ``effective_polynomial "audit"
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
  readout := some (realize sigValue (fun _ q M => polynomial q.1 M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EffectivePolynomial

namespace EffectiveInverse

private abbrev arena : Arena where
  signature := sigInverse.{u}
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : RecursionClosed C) {S : Type u}
      {M : Machine RatioInterval S} (_ : IsEffective C M) (n : Omega.Nat),
      Omega.And
        ((∀ I, Omega.Eq (M.readout n) (Omega.Option.some I) → RatioInterval.AvoidsZero I) →
          Omega.Exists (fun N : Machine RatioInterval S => Omega.And (IsEffective C N)
            (∀ s u, Overlap (mul s u M N)
              (Machine.ofStream (RatioInterval.Sequence.const FiniteRatio.one)))))
        (∀ t, FarFromZero n t M → Omega.And (IsEffective C (observed.readout () ⟨S, M, n⟩ t))
          (∀ s u, Overlap (mul s u M (inv n t M))
            (Machine.ofStream (RatioInterval.Sequence.const FiniteRatio.one))))

private theorem rejected_law : ¬ arena.{u}.Law rejectedInverse.{u} := fun h =>
  broken_not_dyadic _ ((h every ⟨steady_computed, _, steady_reads, isDyadic_const _⟩ 0).2 0
    fun _ e => .inl (Option.some.inj e ▸ by decide)).1.2

def source : Registration arena.{u} (type_of% @effective_inverse.{u}) where
  actual := actualInverse
  bridge := Iff.rfl
  variation := ⟨@effective_inverse, rejectedInverse, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualInverse rejectedInverse rejected_law
  dependence := dependenceInverse

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@effective_inverse.{u}) (Realization sigInverse.{u}) Unit Unit where
  unitName := .str ``effective_inverse "audit"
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
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
    definition := none
    coordinates := #[2, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EffectiveInverse

namespace EffectiveRateBySearch

private abbrev arena : Arena where
  signature := sigChosen.{u}
  Law observed := ∀ {C : (Omega.Nat → Omega.Nat) → Prop} (_ : SearchClosed C) {S : Type u}
      {M : Machine RatioInterval S} {I : Omega.Nat → RatioInterval}
      (_ : M.Effective C Coding.interval) (_ : M.Reads I) (_ : RatioInterval.Sequence.Ordered I)
      (_ : RatioInterval.Sequence.Nested I)
      (_ : ∀ k, Omega.Exists (fun n => Le (I n).width.abs (dyadic k))),
      Omega.Exists (fun f : Omega.Nat → Omega.Nat => Omega.And (C f)
        (Omega.And (IsEffective C (observed.readout () ⟨S, M⟩ f)) (Overlap (Machine.resample f M)
          M)))

private theorem rejected_law : ¬ arena.{u}.Law rejectedChosen.{u} := fun h => by
  obtain ⟨_, _, effective, _⟩ := h ⟨every, fun _ _ => trivial⟩ steady_computed steady_reads
    (isDyadic_const _).ordered (isDyadic_const _).nested fun k => ⟨k, (isDyadic_const _).rate k⟩
  exact broken_not_dyadic _ effective.2

def source : Registration arena.{u} (type_of% @effective_rate_by_search.{u}) where
  actual := actualChosen
  bridge := Iff.rfl
  variation := ⟨@effective_rate_by_search, rejectedChosen, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualChosen rejectedChosen rejected_law
  dependence := dependenceChosen

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@effective_rate_by_search.{u}) (Realization sigChosen.{u}) Unit Unit where
  unitName := .str ``effective_rate_by_search "audit"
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
  readout := some (realize sigChosen (fun _ q f => Machine.resample f q.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EffectiveRateBySearch

end

end Reg.D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
