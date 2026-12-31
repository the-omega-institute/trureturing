import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
import Reg.Support.SingleDependentReadout

/-! Source-bound four-slot registrations for the Bogoliubov block spectrum and quartic certificate. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actualEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def actualLt : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x < y) (fun e => nomatch e)

private def rejectedFalse : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependenceEq : ObservationalDependence scalarSignature actualEq := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num [actualEq, realize] at h0

private theorem dependenceLt : ObservationalDependence scalarSignature actualLt := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 : (0 : ℝ) < 1 := zero_lt_one
  have h1 : (1 : ℝ) < 1 := Eq.mp (congrFun h 1) h0
  exact lt_irrefl _ h1

namespace DetFactorization

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ (n ℓ : ℕ) (κ : ℝ),
    let J := spinCasimir n
    let k := (ℓ : ℝ) / 2
    R.readout () () (bogoliubovDet n ℓ κ)
      (4 * J * k ^ 2 * κ ^ 2 + 2 * J * (J - 2 + k ^ 2) * κ + (J - 2 - 2 * k) * (J - 2 + 2 * k))

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => h 3 1 1

def family : Registration arena (type_of% @bogoliubovDet_eq_quadratic) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@bogoliubovDet_eq_quadratic, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bogoliubovDet_eq_quadratic) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.bogoliubovDet_eq_quadratic.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.DetFactorization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DetFactorization

namespace MatrixTraceDet

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {n ℓ : ℕ}, 3 ≤ n → ℓ + 2 ≤ n → ∀ (κ : ℝ),
    (bogoliubovMatrix n ℓ κ).IsSymm ∧
    (bogoliubovMatrix n ℓ κ).trace = 2 * bogoliubovHalfTrace n ℓ κ ∧
    (bogoliubovMatrix n ℓ κ).det = bogoliubovDet n ℓ κ ∧
    bogoliubovLower n ℓ κ + bogoliubovUpper n ℓ κ = 8 * (bogoliubovMatrix n ℓ κ).trace ∧
    R.readout () ()
      (bogoliubovLower n ℓ κ * bogoliubovUpper n ℓ κ)
      (64 * (bogoliubovMatrix n ℓ κ).det)

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @bogoliubovMatrix_trace_det

private theorem rejectedLaw : ¬ arena.Law rejectedFalse :=
  fun h => (h (n := 3) (ℓ := 1) le_rfl le_rfl 1).2.2.2.2

def family : Registration arena statement where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@bogoliubovMatrix_trace_det, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bogoliubovMatrix_trace_det) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.bogoliubovMatrix_trace_det.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.MatrixTraceDet.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MatrixTraceDet

namespace LowerPos

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {n ℓ : ℕ}, 3 ≤ n → 1 ≤ ℓ → ℓ + 2 ≤ n → ∀ {κ : ℝ}, 0 ≤ κ →
    R.readout () () 0 (bogoliubovLower n ℓ κ) ∧
    ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < dotProduct v (((8 : ℝ) • bogoliubovMatrix n ℓ κ) *ᵥ v)

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @bogoliubovLower_pos

private theorem rejectedLaw : ¬ arena.Law rejectedFalse :=
  fun h => (h (n := 3) (ℓ := 1) le_rfl le_rfl le_rfl (κ := 1) zero_le_one).1

def family : Registration arena statement where
  actual := actualLt
  bridge := Iff.rfl
  variation := ⟨@bogoliubovLower_pos, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLt rejectedFalse rejectedLaw
  dependence := dependenceLt

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bogoliubovLower_pos) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.bogoliubovLower_pos.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.LowerPos.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowerPos

namespace PairedSpectralGap

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {n ℓ : ℕ}, 3 ≤ n → 1 ≤ ℓ → ℓ + 2 ≤ n → ∀ {κ : ℝ}, 0 ≤ κ →
    R.readout () () (conformalDilationEig κ) (bogoliubovLower n ℓ κ)

private theorem rejectedLaw : ¬ arena.Law rejectedFalse :=
  fun h => h (n := 3) (ℓ := 1) le_rfl le_rfl le_rfl (κ := 0) le_rfl

def family : Registration arena (type_of% @paired_mode_gt_spectral_gap) where
  actual := actualLt
  bridge := Iff.rfl
  variation := ⟨@paired_mode_gt_spectral_gap, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLt rejectedFalse rejectedLaw
  dependence := dependenceLt

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_mode_gt_spectral_gap) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.paired_mode_gt_spectral_gap.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.PairedSpectralGap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairedSpectralGap

namespace LevelCrossing

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ (κ : ℝ),
    R.readout () () (selfPairedSdiffEig 2) 32 ∧
    (∀ j : ℕ, 2 ≤ j → 32 ≤ selfPairedSdiffEig j) ∧
    (conformalDilationEig κ = selfPairedSdiffEig 2 ↔ κ = 17 / 2)

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => (h 1).1

def family : Registration arena (type_of% @nine_fold_level_crossing) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@nine_fold_level_crossing, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nine_fold_level_crossing) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.nine_fold_level_crossing.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.LevelCrossing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LevelCrossing

namespace ThresholdFirstPositive

private abbrev arena : Arena where
  signature := scalarSignature
  Law R :=
    R.readout () () (bogoliubovLower 3 1 (1 / 2)) (30 - 2 * Real.sqrt 57) ∧
    0 < 30 - 2 * Real.sqrt 57 ∧
    ∀ {n ℓ : ℕ}, 4 ≤ n → 1 ≤ ℓ → ℓ + 2 ≤ n →
      30 - 2 * Real.sqrt 57 < bogoliubovLower n ℓ (1 / 2)

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => h.1

def family : Registration arena (type_of% @threshold_first_positive_eigenvalue) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@threshold_first_positive_eigenvalue, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threshold_first_positive_eigenvalue) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.threshold_first_positive_eigenvalue.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.ThresholdFirstPositive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThresholdFirstPositive

namespace QuarticCertificate

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ (α β qPerp : ℝ),
    R.readout () () (criticalQuarticEnergy α β qPerp)
      (13 / 288 + (1 / 16) * (α - 8 / 3) ^ 2 + (1 / 24) * (β - 3 / 2) ^ 2 + qPerp) ∧
    (0 ≤ qPerp → 13 / 288 ≤ criticalQuarticEnergy α β qPerp) ∧
    (0 ≤ qPerp → (criticalQuarticEnergy α β qPerp = 13 / 288 ↔ α = 8 / 3 ∧ β = 3 / 2 ∧ qPerp = 0)) ∧
    criticalQuarticEnergy 3 1 0 / criticalQuarticEnergy (8 / 3) (3 / 2) 0 = 18 / 13 ∧
    criticalQuarticEnergy 3 (3 / 2) 0 / criticalQuarticEnergy (8 / 3) (3 / 2) 0 = 15 / 13

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @hopf_quartic_completing_square_certificate

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => (h 0 0 0).1

def family : Registration arena statement where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@hopf_quartic_completing_square_certificate, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hopf_quartic_completing_square_certificate) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.hopf_quartic_completing_square_certificate.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap.QuarticCertificate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuarticCertificate

end Reg.D5.S3.Quantum.Gauge.FaddeevSkyrmeHopfSpectralGap
