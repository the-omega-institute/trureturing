import D5.S3.ObserverMemory.FeistelCells.FluxOne
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the public record, of the classes of equal records, of the sequences read on an
ambiguous axis and of the exchange of codes for the ring cell under a constant flux. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.ConstantFlux

open _root_.D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.ConstantFlux
open _root_.D5.S3.ObserverMemory.FeistelCells.FluxOne
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

/-- Two distinct states of the two-axis cell with zero flux give the same record. -/
private theorem exists_twin : ∃ s s' : State 2, s ≠ s' ∧ SameRecord 0 s s' :=
  (exists_commuting_iff 0).1 <| (constantFlux_observable_iff le_rfl 0).2.2 fun h =>
    absurd (congrFun h 0) (by decide)

/-- Some axis of some state of the two-axis cell with zero flux is ambiguous. -/
private theorem exists_ambiguous :
    ∃ (s : State 2) (k : ZMod 2) (a : ZMod 3), AmbiguousAt 0 s k a := by
  obtain ⟨s, s', hne, hsame⟩ := exists_twin
  obtain ⟨hout, hcode⟩ := (sameRecord_iff 0 s s').1 hsame
  by_contra hno
  refine hne (Prod.ext (congrArg Prod.fst hout : (output s).1 = (output s').1)
    (Prod.ext (congrArg Prod.snd hout : (output s).2 = (output s').2) ?_))
  funext k
  rcases hcode k with h | ⟨a, ha, -⟩
  · exact h.symm
  · exact (hno ⟨s, k, a, ha⟩).elim

/-- The two states with a public word `p = 1` and `p = 0`, all else zero. -/
private theorem output_ne : output ((1 : Bits 1), (0 : Bits 1), (0 : Word 1)) ≠ output (0, 0, 0) :=
  fun h => absurd (congrFun (congrArg Prod.fst h) 0) (by decide)

/-! ### The public record of a state -/

private abbrev recordSignature := signature ℕ (fun d => State d) (fun d => Bits d × Bits d)

private def recordActual : Realization recordSignature :=
  realize recordSignature (fun _ d s => @output (Bits d) (Word d) s) (fun e => nomatch e)

private def recordRejected : Realization recordSignature :=
  realize recordSignature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev recordArena : Arena where
  signature := recordSignature
  Law R := ∀ {d : ℕ} (E : Bits d) (s s' : State d),
    SameRecord E s s' ↔ R.readout () d s = output s' ∧ ∀ k, s'.2.2 k = s.2.2 k ∨
      ∃ a, AmbiguousAt E s k a ∧
        (s.2.2 k = 2 ∧ s'.2.2 k = cyc a ∨ s.2.2 k = cyc a ∧ s'.2.2 k = 2)

private theorem record_rejected : ¬ recordArena.Law recordRejected := fun h =>
  absurd (congrFun (congrArg Prod.fst ((h (d := 1) 0 (1, 0, 0) (1, 0, 0)).1 rfl).1) 0)
    (by decide)

private theorem record_dependence : ObservationalDependence recordSignature recordActual :=
  fun _ => ⟨1, (1, 0, 0), (0, 0, 0), output_ne⟩

def recordSource : Registration recordArena (type_of% @sameRecord_iff) where
  actual := recordActual
  bridge := Iff.rfl
  variation := ⟨sameRecord_iff, recordRejected, record_rejected⟩
  sensitivity := sensitivity recordArena.Law recordActual recordRejected record_rejected
  dependence := record_dependence

def recordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sameRecord_iff) (Realization recordSignature) Unit Unit where
  unitName := .str ``sameRecord_iff "audit"
  realizationName := ``recordSource
  realizationSource := none
  generated := false
  arena := .source ⟨recordArena⟩
  objectArena := .source ⟨recordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recordArena ⟨recordSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recordSignature recordActual.readout recordActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ConstantFlux
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The size of a class of equal records -/

private abbrev classSignature := signature ℕ (fun d => Set (State d)) (fun _ => ℕ)

private def classActual : Realization classSignature :=
  realize classSignature (fun _ _ A => A.ncard) (fun e => nomatch e)

private def classRejected : Realization classSignature :=
  realize classSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev classArena : Arena where
  signature := classSignature
  Law R := ∀ {d : ℕ} [NeZero d] (E : Bits d) (s : State d),
    R.readout () d {s' | SameRecord E s s'} = 2 ^ (ambiguousAxes E s).ncard

private theorem class_rejected : ¬ classArena.Law classRejected := fun h =>
  pow_ne_zero _ two_ne_zero (h (d := 1) 0 0).symm

private theorem class_dependence : ObservationalDependence classSignature classActual := by
  intro _
  refine ⟨1, ∅, {0}, ?_⟩
  change Set.ncard (∅ : Set (State 1)) ≠ Set.ncard ({0} : Set (State 1))
  rw [Set.ncard_empty, Set.ncard_singleton]
  decide

def classSource : Registration classArena (type_of% @ncard_sameRecord) where
  actual := classActual
  bridge := Iff.rfl
  variation := ⟨ncard_sameRecord, classRejected, class_rejected⟩
  sensitivity := sensitivity classArena.Law classActual classRejected class_rejected
  dependence := class_dependence

def classAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_sameRecord) (Realization classSignature) Unit Unit where
  unitName := .str ``ncard_sameRecord "audit"
  realizationName := ``classSource
  realizationSource := none
  generated := false
  arena := .source ⟨classArena⟩
  objectArena := .source ⟨classArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classArena ⟨classSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize classSignature classActual.readout classActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ConstantFlux
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The sequence read on an ambiguous axis -/

private abbrev waveSignature := signature (ZMod 3) (fun _ => ℕ) (fun _ => ZMod 2)

private def waveActual : Realization waveSignature :=
  realize waveSignature (fun _ a t => wave a t) (fun e => nomatch e)

private def waveRejected : Realization waveSignature :=
  realize waveSignature (fun _ a t => wave a t + 1) (fun e => nomatch e)

private abbrev waveArena : Arena where
  signature := waveSignature
  Law R := ∀ {d : ℕ} (E : Bits d) (s : State d) (k : ZMod d) (a : ZMod 3),
    AmbiguousAt E s k a ↔ (∀ t : ℕ, ((ringTick E)^[t] s).2.1 (k + 1) = R.readout () a t) ∧
      (∀ t : ℕ, (t : ZMod 3) = a - 1 → ((ringTick E)^[t] s).2.1 (k + 2) = 0) ∧
      ∀ t : ℕ, ((ringTick E)^[t + 1] s).2.1 k + ((ringTick E)^[t] s).1 k = wave a t + E k

private theorem wave_rejected : ¬ waveArena.Law waveRejected := by
  intro h
  obtain ⟨s, k, a, ha⟩ := exists_ambiguous
  have h1 := ((h 0 s k a).1 ha).1 0
  rw [ha.next_eq 0] at h1
  change wave a ((0 : ℕ) : ZMod 3) = wave a ((0 : ℕ) : ZMod 3) + 1 at h1
  generalize wave a ((0 : ℕ) : ZMod 3) = x at h1
  revert h1
  revert x
  decide

private theorem wave_dependence : ObservationalDependence waveSignature waveActual := by
  intro i
  cases i
  exact ⟨0, 0, 1, by decide⟩

def waveSource : Registration waveArena (type_of% @ambiguousAt_iff) where
  actual := waveActual
  bridge := Iff.rfl
  variation := ⟨ambiguousAt_iff, waveRejected, wave_rejected⟩
  sensitivity := sensitivity waveArena.Law waveActual waveRejected wave_rejected
  dependence := wave_dependence

def waveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ambiguousAt_iff) (Realization waveSignature) Unit Unit where
  unitName := .str ``ambiguousAt_iff "audit"
  realizationName := ``waveSource
  realizationSource := none
  generated := false
  arena := .source ⟨waveArena⟩
  objectArena := .source ⟨waveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source waveArena ⟨waveSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize waveSignature waveActual.readout waveActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ConstantFlux
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The exchange of codes -/

private abbrev exchangeSignature := signature (Σ d : ℕ, Bits d) (fun p => State p.1)
  (fun p => Set (ZMod p.1) → State p.1)

private def exchangeActual : Realization exchangeSignature :=
  realize exchangeSignature (fun _ p s => exchange p.2 s) (fun e => nomatch e)

private def exchangeRejected : Realization exchangeSignature :=
  realize exchangeSignature (fun _ _ s _ => s) (fun e => nomatch e)

private abbrev exchangeArena : Arena where
  signature := exchangeSignature
  Law R := ∀ {d : ℕ} (E : Bits d),
    (∀ s : State d,
      Set.BijOn (R.readout () ⟨d, E⟩ s) (𝒫 ambiguousAxes E s) {s' | SameRecord E s s'}) ∧
    (∀ s s' : State d, SameRecord E s s' → ambiguousAxes E s = ambiguousAxes E s') ∧
    (∀ (s : State d) (k : ZMod d), k ∈ ambiguousAxes E s → k + 1 ∉ ambiguousAxes E s) ∧
    Nat.card (ControlledCompletion (fun (_ : Unit) => ringTick E) output) =
      {s : State d | ∀ k ∈ ambiguousAxes E s, s.2.2 k = 2}.ncard

private theorem exchange_rejected : ¬ exchangeArena.Law exchangeRejected := by
  intro h
  obtain ⟨s, k, a, ha⟩ := exists_ambiguous
  have hk : k ∈ ambiguousAxes 0 s := ⟨a, ha⟩
  have h1 := ((h (d := 2) 0).1 s).injOn (Set.mem_powerset (Set.empty_subset _))
    (Set.mem_powerset subset_rfl) rfl
  exact (h1 ▸ hk : k ∈ (∅ : Set (ZMod 2)))

private theorem exchange_dependence : ObservationalDependence exchangeSignature exchangeActual := by
  intro i
  cases i
  refine ⟨⟨1, 0⟩, (1, 0, 0), (0, 0, 0), fun h => ?_⟩
  exact absurd (congrFun (congrArg Prod.fst (congrFun h ∅)) 0) (by decide)

def exchangeSource : Registration exchangeArena (type_of% @sameRecord_classes) where
  actual := exchangeActual
  bridge := Iff.rfl
  variation := ⟨sameRecord_classes, exchangeRejected, exchange_rejected⟩
  sensitivity := sensitivity exchangeArena.Law exchangeActual exchangeRejected exchange_rejected
  dependence := exchange_dependence

def exchangeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sameRecord_classes) (Realization exchangeSignature) Unit Unit where
  unitName := .str ``sameRecord_classes "audit"
  realizationName := ``exchangeSource
  realizationSource := none
  generated := false
  arena := .source ⟨exchangeArena⟩
  objectArena := .source ⟨exchangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exchangeArena ⟨exchangeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exchangeSignature exchangeActual.readout exchangeActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ConstantFlux
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The record of a commuting map -/

private def commutingRejected : Realization recordSignature := recordRejected

private abbrev commutingArena : Arena where
  signature := recordSignature
  Law R := ∀ {d : ℕ} [NeZero d] (E : Bits d),
    (∃ α : State d → State d, α ≠ id ∧ (∀ s, R.readout () d (α s) = output s) ∧
      ∀ s, α (ringTick E s) = ringTick E (α s)) ↔
    ∃ s s' : State d, s ≠ s' ∧ SameRecord E s s'

private theorem commuting_rejected : ¬ commutingArena.Law commutingRejected := by
  intro h
  obtain ⟨α, -, hout, -⟩ := (h (d := 2) 0).2 exists_twin
  have h1 := congrFun (congrArg Prod.fst (hout (1, 0, 0))) 0
  change (0 : ZMod 2) = 1 at h1
  exact absurd h1 (by decide)

def commutingSource : Registration commutingArena (type_of% @exists_commuting_iff) where
  actual := recordActual
  bridge := Iff.rfl
  variation := ⟨exists_commuting_iff, commutingRejected, commuting_rejected⟩
  sensitivity := sensitivity commutingArena.Law recordActual commutingRejected commuting_rejected
  dependence := record_dependence

def commutingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_commuting_iff) (Realization recordSignature) Unit Unit where
  unitName := .str ``exists_commuting_iff "audit"
  realizationName := ``commutingSource
  realizationSource := none
  generated := false
  arena := .source ⟨commutingArena⟩
  objectArena := .source ⟨commutingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source commutingArena ⟨commutingSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recordSignature recordActual.readout recordActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ConstantFlux
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.ConstantFlux
