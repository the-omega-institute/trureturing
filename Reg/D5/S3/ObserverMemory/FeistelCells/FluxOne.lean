import D5.S3.ObserverMemory.FeistelCells.FluxOne
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the ambiguous axes and of the behaviour of the system with one letter, both as
functions of the constant flux. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.FluxOne

open _root_.D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.ConstantFlux
open _root_.D5.S3.ObserverMemory.FeistelCells.FluxOne
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

/-- The flux `0` is not the flux `1`. -/
private theorem zero_ne_one_bits : (0 : Bits 2) ≠ 1 := fun h => absurd (congrFun h 0) (by decide)

/-- Some axis of some state of the two-axis cell with zero flux is ambiguous. -/
private theorem exists_ambiguous :
    ∃ (s : State 2) (k : ZMod 2) (a : ZMod 3), AmbiguousAt 0 s k a := by
  obtain ⟨s, s', hne, hsame⟩ :=
    (exists_commuting_iff 0).1 ((constantFlux_observable_iff le_rfl 0).2.2 zero_ne_one_bits)
  obtain ⟨hout, hcode⟩ := (sameRecord_iff 0 s s').1 hsame
  by_contra hno
  refine hne (Prod.ext (congrArg Prod.fst hout : (output s).1 = (output s').1)
    (Prod.ext (congrArg Prod.snd hout : (output s).2 = (output s').2) ?_))
  funext k
  rcases hcode k with h | ⟨a, ha, -⟩
  · exact h.symm
  · exact (hno ⟨s, k, a, ha⟩).elim

/-! ### The ambiguous axes under the flux `1` -/

private abbrev axesSignature := signature (Σ d : ℕ, State d) (fun p => Bits p.1)
  (fun p => Set (ZMod p.1))

private def axesActual : Realization axesSignature :=
  realize axesSignature (fun _ p E => ambiguousAxes E p.2) (fun e => nomatch e)

private def axesRejected : Realization axesSignature :=
  realize axesSignature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev axesArena : Arena where
  signature := axesSignature
  Law R := ∀ {d : ℕ} [NeZero d] (s : State d), R.readout () ⟨d, s⟩ 1 = ∅

private theorem axes_rejected : ¬ axesArena.Law axesRejected := fun h =>
  Set.univ_nonempty.ne_empty (h (d := 1) 0)

private theorem axes_dependence : ObservationalDependence axesSignature axesActual := by
  intro i
  cases i
  obtain ⟨s, k, a, ha⟩ := exists_ambiguous
  refine ⟨⟨2, s⟩, 1, 0, fun h => ?_⟩
  change ambiguousAxes 1 s = ambiguousAxes 0 s at h
  rw [ambiguousAxes_one] at h
  exact (h ▸ ⟨a, ha⟩ : k ∈ (∅ : Set (ZMod 2)))

def axesSource : Registration axesArena (type_of% @ambiguousAxes_one) where
  actual := axesActual
  bridge := Iff.rfl
  variation := ⟨ambiguousAxes_one, axesRejected, axes_rejected⟩
  sensitivity := sensitivity axesArena.Law axesActual axesRejected axes_rejected
  dependence := axes_dependence

def axesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ambiguousAxes_one) (Realization axesSignature) Unit Unit where
  unitName := .str ``ambiguousAxes_one "audit"
  realizationName := ``axesSource
  realizationSource := none
  generated := false
  arena := .source ⟨axesArena⟩
  objectArena := .source ⟨axesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source axesArena ⟨axesSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axesSignature axesActual.readout axesActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.FluxOne
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The behaviour of the system with one letter -/

private abbrev letterSignature := signature ℕ (fun d => Bits d)
  (fun d => State d → List Unit → Bits d × Bits d)

private def letterActual : Realization letterSignature :=
  realize letterSignature (fun _ d E => controlledBehavior (fun (_ : Unit) => @ringTick d E) output)
    (fun e => nomatch e)

private def letterRejected : Realization letterSignature :=
  realize letterSignature (fun _ _ _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev letterArena : Arena where
  signature := letterSignature
  Law R := ∀ {d : ℕ} (_ : 2 ≤ d) (E : Bits d),
    (Function.Injective (R.readout () d E) ↔ E = 1) ∧
    ((∃ α : State d → State d, α ≠ id ∧ (∀ s, output (α s) = output s) ∧
      ∀ s, α (ringTick E s) = ringTick E (α s)) ↔ E ≠ 1)

private theorem letter_rejected : ¬ letterArena.Law letterRejected := by
  intro h
  have h1 := (h le_rfl (1 : Bits 2)).1.2 rfl (a₁ := ((0 : Bits 2), (0 : Bits 2), (0 : Word 2)))
    (a₂ := ((1 : Bits 2), (0 : Bits 2), (0 : Word 2))) rfl
  exact zero_ne_one_bits (congrArg Prod.fst h1)

/-- After one tick the state `(0, 0, 0)` has the public word `n = E`. -/
private theorem letter_dependence : ObservationalDependence letterSignature letterActual := by
  intro i
  cases i
  refine ⟨1, (0 : Bits 1), (1 : Bits 1), fun h => ?_⟩
  have h1 := congrFun (congrArg Prod.snd
    (congrFun (congrFun h ((0 : Bits 1), (0 : Bits 1), (0 : Word 1))) [()])) 0
  change (0 : ZMod 2) + 0 + 0 = 0 + 0 + 1 at h1
  exact absurd h1 (by decide)

def letterSource : Registration letterArena (type_of% @constantFlux_observable_iff) where
  actual := letterActual
  bridge := Iff.rfl
  variation := ⟨constantFlux_observable_iff, letterRejected, letter_rejected⟩
  sensitivity := sensitivity letterArena.Law letterActual letterRejected letter_rejected
  dependence := letter_dependence

def letterAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@constantFlux_observable_iff) (Realization letterSignature) Unit Unit where
  unitName := .str ``constantFlux_observable_iff "audit"
  realizationName := ``letterSource
  realizationSource := none
  generated := false
  arena := .source ⟨letterArena⟩
  objectArena := .source ⟨letterArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source letterArena ⟨letterSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize letterSignature letterActual.readout letterActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.FluxOne
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.FluxOne
