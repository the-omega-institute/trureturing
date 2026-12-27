import D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observations of the multiplicity of a value of the round function, of the masked private update
and of the number of bits of a public step. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum

open _root_.D5.S3.Entropy.MaxEntropy
open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

/-- The public word `10` of two axes. -/
private def oneZero : Bits 2 := ![1, 0]

/-! ### The multiplicity of a value of the round function -/

private abbrev spectrumSignature := signature (Σ d : ℕ, Bits d)
  (fun p => Bits p.1) (fun _ => ℕ)

private def spectrumActual : Realization spectrumSignature :=
  realize spectrumSignature (fun _ p v => readingCount p.2 v) (fun e => nomatch e)

private def spectrumRejected : Realization spectrumSignature :=
  realize spectrumSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev spectrumArena : Arena where
  signature := spectrumSignature
  Law R := ∀ {d : ℕ} [NeZero d] (n : Bits d),
    (∀ v : Bits d, R.readout () ⟨d, n⟩ v = 2 ^ (d - blocks n) * 3 ^ (blocks n -
      (Finset.univ.filter fun k => (n (k + 1) = 1 ∧ n (k + 2) = 0) ∧ v k = 0).card)) ∧
    ∀ i ≤ blocks n, (Finset.univ.filter fun v : Bits d =>
      readingCount n v = 2 ^ (d - blocks n) * 3 ^ (blocks n - i)).card =
        2 ^ (d - blocks n) * (blocks n).choose i

private theorem spectrum_rejected : ¬ spectrumArena.Law spectrumRejected := fun h =>
  absurd ((h (d := 1) 0).1 0).symm (by positivity)

/-- At the public word `10` the readings `00` and `11` come from two and from six private words. -/
private theorem spectrum_dependence : ObservationalDependence spectrumSignature spectrumActual := by
  intro i
  cases i
  refine ⟨⟨2, oneZero⟩, (0 : Bits 2), (1 : Bits 2), fun h => ?_⟩
  change readingCount oneZero 0 = readingCount oneZero 1 at h
  simp only [readingCount, Set.ncard_eq_toFinset_card'] at h
  exact absurd h (by decide +kernel)

def spectrumSource : Registration spectrumArena (type_of% @reading_spectrum) where
  actual := spectrumActual
  bridge := Iff.rfl
  variation := ⟨@reading_spectrum, spectrumRejected, spectrum_rejected⟩
  sensitivity := sensitivity spectrumArena.Law spectrumActual spectrumRejected spectrum_rejected
  dependence := spectrum_dependence

def spectrumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reading_spectrum) (Realization spectrumSignature) Unit Unit where
  unitName := .str ``reading_spectrum "audit"
  realizationName := ``spectrumSource
  realizationSource := none
  generated := false
  arena := .source ⟨spectrumArena⟩
  objectArena := .source ⟨spectrumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spectrumArena ⟨spectrumSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spectrumSignature spectrumActual.readout spectrumActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The masked private update -/

private abbrev maskSignature := signature (Σ d : ℕ, Word d) (fun p => Word p.1) (fun p => Word p.1)

private def maskActual : Realization maskSignature :=
  realize maskSignature (fun _ p Δ => turn fun k => p.2 k ^^^ Δ k) (fun e => nomatch e)

private def maskRejected : Realization maskSignature :=
  realize maskSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev maskArena : Arena where
  signature := maskSignature
  Law R := ∀ {d : ℕ} [NeZero d],
    (∀ u : Word d, Function.Bijective fun Δ : Word d => R.readout () ⟨d, u⟩ Δ) ∧
    ∀ (s : State d) (E E' : Bits d) (Δ' : Word d),
      (∀ v : Bits d, (Finset.univ.filter fun Δ : Word d =>
        (maskedTick Δ' E' (maskedTick Δ E s)).2.1 = v).card =
        readingCount (s.1 + gates s.2.2 s.2.1 + E) (v - (s.2.1 + E'))) ∧
      ∀ i ≤ blocks (s.1 + gates s.2.2 s.2.1 + E),
        (Finset.univ.filter fun v : Bits d => (Finset.univ.filter fun Δ : Word d =>
          (maskedTick Δ' E' (maskedTick Δ E s)).2.1 = v).card =
            2 ^ (d - blocks (s.1 + gates s.2.2 s.2.1 + E)) *
              3 ^ (blocks (s.1 + gates s.2.2 s.2.1 + E) - i)).card =
          2 ^ (d - blocks (s.1 + gates s.2.2 s.2.1 + E)) *
            (blocks (s.1 + gates s.2.2 s.2.1 + E)).choose i

private theorem mask_rejected : ¬ maskArena.Law maskRejected := by
  intro h
  have h1 := ((h (d := 1)).1 0).1 (a₁ := 0) (a₂ := 1) rfl
  exact absurd (congrFun h1 0) (by decide)

private theorem mask_dependence : ObservationalDependence maskSignature maskActual := by
  intro i
  cases i
  refine ⟨⟨1, 0⟩, 0, 1, fun h => ?_⟩
  exact absurd (congrFun h 0) (by decide)

def maskSource : Registration maskArena (type_of% @masked_reading_spectrum) where
  actual := maskActual
  bridge := Iff.rfl
  variation := ⟨masked_reading_spectrum, maskRejected, mask_rejected⟩
  sensitivity := sensitivity maskArena.Law maskActual maskRejected mask_rejected
  dependence := mask_dependence

def maskAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@masked_reading_spectrum) (Realization maskSignature) Unit Unit where
  unitName := .str ``masked_reading_spectrum "audit"
  realizationName := ``maskSource
  realizationSource := none
  generated := false
  arena := .source ⟨maskArena⟩
  objectArena := .source ⟨maskArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maskArena ⟨maskSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize maskSignature maskActual.readout maskActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The number of bits of a public step -/

private abbrev bitsSignature := signature ℕ (fun d => Bits d) (fun _ => ℝ)

private def bitsActual : Realization bitsSignature :=
  realize bitsSignature (fun _ _ n => stepBits n) (fun e => nomatch e)

private def bitsRejected : Realization bitsSignature :=
  realize bitsSignature (fun _ _ n => stepBits n + 1) (fun e => nomatch e)

private abbrev bitsArena : Arena where
  signature := bitsSignature
  Law R := ∀ {d : ℕ} [NeZero d],
    quarterEntropy = 2 - 3 / 4 * Real.logb 2 3 ∧ ∀ n : Bits d,
      (∀ c : Bits d, shannonEntropy (fun v => (readingCount n (v - c) : ℝ) / 4 ^ d) =
        R.readout () d n * Real.log 2) ∧
      ∑ u : Word d, Real.log (readingCount n (gates u n)) =
        (4 : ℝ) ^ d * (2 * d * Real.log 2 - stepBits n * Real.log 2)

private theorem bits_rejected : ¬ bitsArena.Law bitsRejected := by
  intro h
  have h1 := (((h (d := 1)).2 0).1 0).symm.trans (((entropy_reading (d := 1)).2 0).1 0)
  change (stepBits (0 : Bits 1) + 1) * Real.log 2 = stepBits (0 : Bits 1) * Real.log 2 at h1
  linarith [Real.log_pos one_lt_two]

/-- At the public word `00` a step has two bits, at `10` it has fewer. -/
private theorem bits_dependence : ObservationalDependence bitsSignature bitsActual := by
  intro i
  cases i
  refine ⟨2, (0 : Bits 2), oneZero, fun h => ?_⟩
  dsimp only [bitsActual, realize] at h
  have h0 : blocks (d := 2) 0 = 0 := by
    simp only [blocks, Set.ncard_eq_toFinset_card']
    decide +kernel
  have h1 : blocks oneZero = 1 := by
    refine Set.ncard_eq_one.2 ⟨0, Set.ext ?_⟩
    change ∀ k : ZMod 2, (oneZero k = 1 ∧ oneZero (k + 1) = 0) ↔ k = 0
    decide
  have h2 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have h3 : Real.logb 2 9 = 2 * Real.logb 2 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have h4 : Real.logb 2 8 < Real.logb 2 9 :=
    Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  unfold stepBits at h
  rw [h0, h1, (entropy_reading (d := 1)).1] at h
  push_cast at h
  linarith

def bitsSource : Registration bitsArena (type_of% @entropy_reading) where
  actual := bitsActual
  bridge := Iff.rfl
  variation := ⟨entropy_reading, bitsRejected, bits_rejected⟩
  sensitivity := sensitivity bitsArena.Law bitsActual bitsRejected bits_rejected
  dependence := bits_dependence

def bitsAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@entropy_reading) (Realization bitsSignature) Unit Unit where
  unitName := .str ``entropy_reading "audit"
  realizationName := ``bitsSource
  realizationSource := none
  generated := false
  arena := .source ⟨bitsArena⟩
  objectArena := .source ⟨bitsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bitsArena ⟨bitsSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bitsSignature bitsActual.readout bitsActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
