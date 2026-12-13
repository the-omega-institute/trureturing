import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Recovery.Repetition.OddRound

/-! Source-bound readouts for the odd repetition recovery round. -/

noncomputable section
open scoped Matrix BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery
open _root_.D5.S3.Quantum.Recovery.Repetition
open OddRound InverseCompatibility

namespace Reg.D5.S3.Quantum.Recovery.Repetition.OddRound

/-- One input-bearing role for a dependent family of observations. -/
abbrev readoutSignature (P : Type) (S : P → Type) (O : P → Type) : Signature where
  Params := P
  State := S
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := O
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Whole-family rejection witnesses sensitivity for the unique observation role. -/
theorem oneRoleSensitivity {P : Type} {S O : P → Type}
    {law : Realization (readoutSignature P S O) → Prop}
    (actual rejected : Realization (readoutSignature P S O)) (bad : ¬ law rejected) :
    Sensitivity ⟨readoutSignature P S O, law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, bad⟩
    · intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

namespace Decoded

abbrev Logical := Matrix (Fin 2) (Fin 2) ℂ
abbrev signature := readoutSignature Unit (fun _ => Logical) (fun _ => Logical)

def actual : Realization signature :=
  realize signature (fun _ _ ρ => ρ) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e _ => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (θ : Fin (2 * r + 1) → ℝ),
    (∀ E : Representative r, (branch θ E)ᴴ * branch θ E = (syndromeWeight θ E : ℂ) • 1) ∧
    ∀ ρ, decodedRound θ ρ = normalChannel (majority (fun j => Real.cos (θ j)))
      (-(tie r / 2) * ∏ j, Real.sin (θ j)) (R.readout () () ρ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let θ : Fin (2 * 0 + 1) → ℝ := fun _ => 0
  have h' := (h θ).2 (1 : Logical)
  rw [(decoded_round_normal θ).2] at h'
  have hk : -(tie 0 / 2) * ∏ j, Real.sin (θ j) = 0 := by simp [θ]
  rw [hk] at h'
  have ht : majority (fun j => Real.cos (θ j)) = 1 := by
    have onlyEmpty (E : Representative 0) : E.val = ∅ := by
      have h := E.property
      have hz : E.val.card = 0 := by omega
      exact Finset.card_eq_zero.mp hz
    have : Unique (Representative 0) :=
      { default := ⟨∅, by simp⟩, uniq := fun E => Subtype.ext (onlyEmpty E) }
    simp [majority, onlyEmpty, θ, weight]
  rw [ht] at h'
  have he := congrArg (fun M : Logical => M 0 0) h'
  norm_num [normalChannel, rejected, realize, Matrix.one_apply] at he

def source : Registration arena (type_of% (@decoded_round_normal)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decoded_round_normal, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddRound.decoded_round_normal)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Decoded.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Decoded.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Decoded

namespace CheckFiber

abbrev signature := readoutSignature ℕ Word Word

def actual : Realization signature :=
  realize signature (fun _ _ E => E) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e _ => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r,
    (∀ E F : Word r, checks (R.readout () r E) = checks F ↔ F = E ∨ F = Eᶜ) ∧
    OrthogonalSyndromeDecoding.OrthogonalSyndromes (frame (r := r)) ∧
    ∀ (θ : Fin (2 * r + 1) → ℝ) (E : Representative r),
      branch θ E =
        amplitude θ E.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        amplitude θ E.valᶜ • (Matrix.of fun i j : Fin 2 => if i = j then (0 : ℂ) else 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := ((h 1).1 ({0} : Word 1) ∅).mp rfl
  rcases h' with h' | h'
  · simp at h'
  · have hi : (1 : Fin (2 * 1 + 1)) ∈ ({0} : Word 1)ᶜ := by decide
    rw [← h'] at hi
    exact Finset.notMem_empty _ hi

def source : Registration arena (type_of% complementary_syndrome_recovery) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨complementary_syndrome_recovery, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := fun _ => ⟨1, ∅, {0}, by simp [actual, realize]⟩

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddRound.complementary_syndrome_recovery)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.CheckFiber.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.CheckFiber.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end CheckFiber

namespace Parity

abbrev signature :=
  readoutSignature ℕ (fun m => Finset (Fin (m + 1))) (fun m => Fin m → Bool)

def actual : Realization signature :=
  realize signature (fun _ m E => Round.checks (m := m) E) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => false) (fun e => nomatch e)

/-- Observe the parity function of the first word in the check comparison. -/
abbrev checks_iff_pairArena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (E F : Finset (Fin (m + 1))),
    R.readout () m E = Round.checks F ↔ F = E ∨ F = Eᶜ

private theorem rejected_law : ¬ checks_iff_pairArena.Law rejected := by
  intro h
  have hpair := (h (m := 1) {0} ∅).mp (by
    funext j
    simp [rejected, realize, Round.checks])
  exact (by decide : ¬ ((∅ : Finset (Fin 2)) = {0} ∨ ∅ = ({0} : Finset (Fin 2))ᶜ)) hpair

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, ∅, {0}, ?_⟩
  intro h
  have hbit := congrFun h (0 : Fin 1)
  exact (by decide : Round.checks (m := 1) ∅ 0 ≠ Round.checks (m := 1) {0} 0) hbit

def checks_iff_pairEvidence :
    Registration checks_iff_pairArena (type_of% (@Round.checks_iff_pair)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Round.checks_iff_pair, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := checks_iff_pairArena.Law) actual rejected rejected_law
  dependence := dependence

def checks_iff_pairRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@Round.checks_iff_pair) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.Round.checks_iff_pair.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Parity.checks_iff_pairEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨checks_iff_pairArena⟩
  objectArena := .source ⟨checks_iff_pairArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source checks_iff_pairArena ⟨checks_iff_pairEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m E => Round.checks (m := m) E)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms checks_iff_pairRegistration

end Parity

namespace Amplitude

/-- The observation is the flip amplitude at fixed length and angles. -/
abbrev signature :=
  readoutSignature (Σ n : ℕ, Fin n → ℝ) (fun p => Finset (Fin p.1)) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p E => Round.amplitude p.2 E) (fun e => nomatch e)

def zeroAmplitude : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def unitAmplitude : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, fun _ => 0⟩, ∅, {0}, ?_⟩
  change Round.amplitude (fun _ : Fin 1 => 0) ∅ ≠ Round.amplitude (fun _ : Fin 1 => 0) {0}
  simp [Round.amplitude, localEntry]

/-- Observe the amplitude in the logical-zero branch. -/
abbrev rotation_encoding_applyArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (θ : Fin n → ℝ) (E : Finset (Fin n)) (b : Fin 2),
    (Round.rotation θ * Round.encoding n) E b =
      if b = 0 then R.readout () ⟨n, θ⟩ E else Round.amplitude θ Eᶜ

private theorem rotationRejected : ¬ rotation_encoding_applyArena.Law zeroAmplitude := by
  intro h
  have hz := h (n := 1) (fun _ => 0) ∅ 0
  rw [Round.rotation_encoding_apply] at hz
  simp [zeroAmplitude, realize, Round.amplitude, localEntry] at hz

/-- Observe the unstarred occurrence in the squared amplitude. -/
abbrev squared_amplitudeArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (θ : Fin n → ℝ) (E : Finset (Fin n)),
    star (Round.amplitude θ E) * R.readout () ⟨n, θ⟩ E =
      (Round.weight (fun j => Real.cos (θ j)) E : ℂ)

private theorem squaredRejected : ¬ squared_amplitudeArena.Law zeroAmplitude := by
  intro h
  have hz := h (n := 1) (fun _ => 0) ∅
  norm_num [zeroAmplitude, realize, Round.weight, Fin.prod_univ_one] at hz

/-- Observe the amplitude under the star in the complementary product. -/
abbrev mixed_amplitudeArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (θ : Fin n → ℝ) (E : Finset (Fin n)),
    star (R.readout () ⟨n, θ⟩ E) * Round.amplitude θ Eᶜ =
      ((-1 : ℂ) ^ E.card * (-Complex.I) ^ n) *
        ((∏ j, Real.sin (θ j) / 2 : ℝ) : ℂ)

private theorem mixedRejected : ¬ mixed_amplitudeArena.Law unitAmplitude := by
  intro h
  have hz := h (n := 1) (fun _ => 0) {0}
  have hc : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  simp [unitAmplitude, realize, hc, Round.amplitude, localEntry] at hz

def rotation_encoding_applyEvidence :
    Registration rotation_encoding_applyArena (type_of% (@Round.rotation_encoding_apply)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Round.rotation_encoding_apply, zeroAmplitude, rotationRejected⟩
  sensitivity := oneRoleSensitivity (law := rotation_encoding_applyArena.Law) actual zeroAmplitude rotationRejected
  dependence := dependence

def rotation_encoding_applyRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@Round.rotation_encoding_apply) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.Round.rotation_encoding_apply.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Amplitude.rotation_encoding_applyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rotation_encoding_applyArena⟩
  objectArena := .source ⟨rotation_encoding_applyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rotation_encoding_applyArena ⟨rotation_encoding_applyEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p E => Round.amplitude p.2 E)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms rotation_encoding_applyRegistration

def squared_amplitudeEvidence :
    Registration squared_amplitudeArena (type_of% (@Round.squared_amplitude)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Round.squared_amplitude, zeroAmplitude, squaredRejected⟩
  sensitivity := oneRoleSensitivity (law := squared_amplitudeArena.Law) actual zeroAmplitude squaredRejected
  dependence := dependence

def squared_amplitudeRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@Round.squared_amplitude) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.Round.squared_amplitude.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Amplitude.squared_amplitudeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨squared_amplitudeArena⟩
  objectArena := .source ⟨squared_amplitudeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source squared_amplitudeArena ⟨squared_amplitudeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p E => Round.amplitude p.2 E)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms squared_amplitudeRegistration

def mixed_amplitudeEvidence :
    Registration mixed_amplitudeArena (type_of% (@Round.mixed_amplitude)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Round.mixed_amplitude, unitAmplitude, mixedRejected⟩
  sensitivity := oneRoleSensitivity (law := mixed_amplitudeArena.Law) actual unitAmplitude mixedRejected
  dependence := dependence

def mixed_amplitudeRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@Round.mixed_amplitude) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.Round.mixed_amplitude.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.Amplitude.mixed_amplitudeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨mixed_amplitudeArena⟩
  objectArena := .source ⟨mixed_amplitudeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source mixed_amplitudeArena ⟨mixed_amplitudeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p E => Round.amplitude p.2 E)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms mixed_amplitudeRegistration

end Amplitude


namespace CheckSurjectivity

abbrev signature := Parity.signature
def actual : Realization signature := Parity.actual
def rejected : Realization signature := Parity.rejected

abbrev arena : Arena where
  signature := signature
  Law R := ∀ m : ℕ, Function.Surjective (R.readout () m)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨E, hE⟩ := h 1 (fun _ => true)
  have hbit := congrFun hE (0 : Fin 1)
  change false = true at hbit
  exact Bool.noConfusion hbit

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, ∅, {0}, ?_⟩
  intro h
  have hbit := congrFun h (0 : Fin 1)
  exact (by decide : Round.checks (m := 1) ∅ 0 ≠ Round.checks (m := 1) {0} 0) hbit

def evidence : Registration arena (type_of% (Round.checks_surjective)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Round.checks_surjective, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def checks_surjectiveRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (Round.checks_surjective) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.Round.checks_surjective.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.CheckSurjectivity.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m E => Round.checks (m := m) E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms checks_surjectiveRegistration

end CheckSurjectivity

namespace WeightedCharacter

open Finset

/-- Observe the word weight in the weighted endpoint-character sum. -/
abbrev signature :=
  readoutSignature (Σ n : ℕ, Fin n → ℝ) (fun p => Finset (Fin p.1)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p E => Round.weight p.2 E) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)),
    ∑ E : Finset (Fin n), R.readout () ⟨n, x⟩ E * Round.endpointCharacter T E =
      ∏ j ∈ T, x j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h (n := 0) (fun _ => 0) ∅
  norm_num [rejected, realize] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, fun _ => 1⟩, ∅, {0}, ?_⟩
  intro h
  change Round.weight (fun _ : Fin 1 => 1) ∅ =
    Round.weight (fun _ : Fin 1 => 1) {0} at h
  norm_num [Round.weight, Fin.prod_univ_one] at h

def evidence : Registration arena (type_of% (@Round.weighted_character)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Round.weighted_character, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def weighted_characterRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@Round.weighted_character) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Repetition.Round.weighted_character.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddRound.WeightedCharacter.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p E => Round.weight p.2 E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddRound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms weighted_characterRegistration

end WeightedCharacter

end Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
