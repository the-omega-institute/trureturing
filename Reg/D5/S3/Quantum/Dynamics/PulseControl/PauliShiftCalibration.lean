import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration

/-! Source-bound observations for the Pauli common-offset calibration results. -/

set_option autoImplicit false
noncomputable section

open LeanInformationAudit Real Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration

namespace Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration

private abbrev quarterTurnSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℝ) (fun _ => ℝ)

private def quarterTurnActual : Realization quarterTurnSignature :=
  realize quarterTurnSignature (fun _ _ g => quarterTurn g) (fun e => nomatch e)

private def quarterTurnRejected : Realization quarterTurnSignature :=
  realize quarterTurnSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev quarterTurnArena : Arena where
  signature := quarterTurnSignature
  Law L := ∀ c a b δ : ℝ, L.readout () () (observed c a b δ) = shiftedSin a b δ

private theorem quarterTurn_rejected : ¬ quarterTurnArena.Law quarterTurnRejected := by
  intro h
  have hw : (0 : ℝ) = shiftedSin 0 1 0 := h 0 0 1 0
  simp [shiftedSin] at hw

def quarterTurnSource : Registration quarterTurnArena (type_of% @quarter_turn_observed) where
  actual := quarterTurnActual
  bridge := Iff.rfl
  variation := ⟨quarter_turn_observed, quarterTurnRejected, quarterTurn_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    quarterTurnArena.Law quarterTurnActual quarterTurnRejected quarterTurn_rejected
  dependence := by
    intro i
    refine ⟨(), sin, fun _ => 0, ?_⟩
    change quarterTurn sin ≠ quarterTurn (fun _ => 0)
    have h : quarterTurn sin = 1 := by simp [quarterTurn, sin_neg]
    rw [h]
    simp [quarterTurn]

private abbrev Estimator := (ℝ → ℝ) → ℝ

private abbrev ErrorParams := Σ _ : ℝ, ℝ

private abbrev errorsSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ErrorParams (fun _ => Estimator) (fun _ => Set ℝ)

private def errorsActual : Realization errorsSignature :=
  realize errorsSignature (fun _ p F => absoluteErrors p.1 p.2 F) (fun e => nomatch e)

private def errorsRejected : Realization errorsSignature :=
  realize errorsSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem errors_dependence : ObservationalDependence errorsSignature errorsActual := by
  intro i
  refine ⟨⟨0, 0⟩, fun _ => 1, fun _ => 0, ?_⟩
  change absoluteErrors 0 0 (fun _ => 1) ≠ absoluteErrors 0 0 (fun _ => 0)
  intro h
  have hOne : (1 : ℝ) ∈ absoluteErrors 0 0 (fun _ => 1) :=
    ⟨0, 0, 0, 0, by norm_num, by norm_num, by simp [deriv_harmonic_zero]⟩
  rw [h] at hOne
  obtain ⟨c, a, b, δ, hab, _, he⟩ := hOne
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  norm_num [deriv_harmonic_zero, hb] at he

private abbrev uniformArena : Arena where
  signature := errorsSignature
  Law L := ∀ {R ε : ℝ}, 0 ≤ R → 0 ≤ ε →
    IsLeast {B | ∃ F : Estimator, B ∈ upperBounds (L.readout () ⟨R, ε⟩ F)}
      (minimaxError R ε)

private theorem uniform_rejected : ¬ uniformArena.Law errorsRejected := by
  intro h
  have hw := h (R := 0) (ε := 0) le_rfl le_rfl
  have hBelow := hw.2 (show (-1 : ℝ) ∈
      {B | ∃ F : Estimator, B ∈ upperBounds (errorsRejected.readout () ⟨0, 0⟩ F)} from
    ⟨fun _ => 0, by simp [errorsRejected, realize, upperBounds]⟩)
  norm_num [minimaxError] at hBelow

def uniformSource : Registration uniformArena (type_of% @uniform_error_is_least) where
  actual := errorsActual
  bridge := Iff.rfl
  variation := ⟨@uniform_error_is_least, errorsRejected, uniform_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    uniformArena.Law errorsActual errorsRejected uniform_rejected
  dependence := errors_dependence

private abbrev multiplierArena : Arena where
  signature := errorsSignature
  Law L := ∀ {R ε : ℝ}, 0 ≤ R → 0 ≤ ε → ∀ k : ℝ,
    IsGreatest (L.readout () ⟨R, ε⟩ (fun g => k * quarterTurn g)) (multiplierError R ε k)

private theorem multiplier_rejected : ¬ multiplierArena.Law errorsRejected := by
  intro h
  exact (h (R := 0) (ε := 0) le_rfl le_rfl 0).1

def multiplierSource : Registration multiplierArena (type_of% @multiplier_error_is_greatest) where
  actual := errorsActual
  bridge := Iff.rfl
  variation := ⟨@multiplier_error_is_greatest, errorsRejected, multiplier_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    multiplierArena.Law errorsActual errorsRejected multiplier_rejected
  dependence := errors_dependence

private abbrev calibratedArena : Arena where
  signature := errorsSignature
  Law L := ∀ {R ε : ℝ}, 0 ≤ R → 0 ≤ ε →
    IsGreatest (L.readout () ⟨R, ε⟩ (calibratedEstimator ε)) (minimaxError R ε)

private theorem calibrated_rejected : ¬ calibratedArena.Law errorsRejected := by
  intro h
  exact (h (R := 0) (ε := 0) le_rfl le_rfl).1

def calibratedSource : Registration calibratedArena (type_of% @calibrated_error_is_greatest) where
  actual := errorsActual
  bridge := Iff.rfl
  variation := ⟨@calibrated_error_is_greatest, errorsRejected, calibrated_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    calibratedArena.Law errorsActual errorsRejected calibrated_rejected
  dependence := errors_dependence

def quarterTurnAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @quarter_turn_observed (Realization quarterTurnSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.quarter_turn_observed.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.quarterTurnSource
  realizationSource := none
  generated := false
  arena := .source ⟨quarterTurnArena⟩
  objectArena := .source ⟨quarterTurnArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarterTurnArena ⟨quarterTurnSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quarterTurnSignature (fun _ _ g => quarterTurn g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def uniformAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @uniform_error_is_least (Realization errorsSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.uniform_error_is_least.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.uniformSource
  realizationSource := none
  generated := false
  arena := .source ⟨uniformArena⟩
  objectArena := .source ⟨uniformArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniformArena ⟨uniformSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize errorsSignature (fun _ p F => absoluteErrors p.1 p.2 F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def multiplierAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @multiplier_error_is_greatest (Realization errorsSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.multiplier_error_is_greatest.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.multiplierSource
  realizationSource := none
  generated := false
  arena := .source ⟨multiplierArena⟩
  objectArena := .source ⟨multiplierArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source multiplierArena ⟨multiplierSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize errorsSignature (fun _ p F => absoluteErrors p.1 p.2 F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def calibratedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @calibrated_error_is_greatest (Realization errorsSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.calibrated_error_is_greatest.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.calibratedSource
  realizationSource := none
  generated := false
  arena := .source ⟨calibratedArena⟩
  objectArena := .source ⟨calibratedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source calibratedArena ⟨calibratedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize errorsSignature (fun _ p F => absoluteErrors p.1 p.2 F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev derivativeArena : Arena where
  signature := quarterTurnSignature
  Law L := ∀ c a b : ℝ, L.readout () () (harmonic c a b) = b

private def derivativeActual : Realization quarterTurnSignature :=
  realize quarterTurnSignature (fun _ _ g => deriv g 0) (fun e => nomatch e)

private theorem derivative_rejected : ¬ derivativeArena.Law quarterTurnRejected := by
  intro h
  exact zero_ne_one (h 0 0 1)

def derivativeSource : Registration derivativeArena (type_of% @deriv_harmonic_zero) where
  actual := derivativeActual
  bridge := Iff.rfl
  variation := ⟨deriv_harmonic_zero, quarterTurnRejected, derivative_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    derivativeArena.Law derivativeActual quarterTurnRejected derivative_rejected
  dependence := by
    intro i
    refine ⟨(), harmonic 0 0 1, harmonic 0 0 0, ?_⟩
    change deriv (harmonic 0 0 1) 0 ≠ deriv (harmonic 0 0 0) 0
    simp [deriv_harmonic_zero]

private abbrev observedSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def observedActual : Realization observedSignature :=
  realize observedSignature (fun _ p δ => observed 0 p.2 p.1 δ) (fun e => nomatch e)

private def observedRejected : Realization observedSignature :=
  realize observedSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev observedArena : Arena where
  signature := observedSignature
  Law L := ∀ {R ε : ℝ}, 0 ≤ ε →
    ∀ b ∈ ({minimaxError R ε, -minimaxError R ε} : Set ℝ),
      ∃ a δ : ℝ, a ^ 2 + b ^ 2 ≤ R ^ 2 ∧ |δ| ≤ ε ∧
        L.readout () ⟨b, a⟩ δ = harmonic 0 R 0

private theorem observed_rejected : ¬ observedArena.Law observedRejected := by
  intro h
  obtain ⟨a, δ, _, _, he⟩ := h (R := 0) (ε := 0) le_rfl 0 (by simp [minimaxError])
  have hv : (1 : ℝ) = harmonic 0 0 0 0 := congrFun he 0
  norm_num [harmonic] at hv

def observedSource : Registration observedArena (type_of% @indistinguishable_slopes) where
  actual := observedActual
  bridge := Iff.rfl
  variation := ⟨@indistinguishable_slopes, observedRejected, observed_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    observedArena.Law observedActual observedRejected observed_rejected
  dependence := by
    intro i
    refine ⟨⟨1, 0⟩, 0, π / 2, ?_⟩
    intro h
    have he : observed 0 0 1 0 0 = observed 0 0 1 (π / 2) 0 := congrFun h 0
    norm_num [observed, harmonic] at he

private abbrev multiplierValueSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ErrorParams (fun _ => ℝ) (fun _ => ℝ)

private def multiplierValueActual : Realization multiplierValueSignature :=
  realize multiplierValueSignature (fun _ p k => multiplierError p.1 p.2 k) (fun e => nomatch e)

private def multiplierValueRejected : Realization multiplierValueSignature :=
  realize multiplierValueSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev multiplierValueArena : Arena where
  signature := multiplierValueSignature
  Law L := ∀ {R ε : ℝ}, 0 < R → 0 ≤ ε → ∀ k : ℝ,
    L.readout () ⟨R, ε⟩ k = minimaxError R ε ↔ k = cos (min ε (π / 2))

private theorem multiplierValue_rejected : ¬ multiplierValueArena.Law multiplierValueRejected := by
  intro h
  have hmin : min (0 : ℝ) (π / 2) = 0 := min_eq_left (by positivity)
  have he : (0 : ℝ) = cos (min 0 (π / 2)) :=
    (h (R := 1) (ε := 0) zero_lt_one le_rfl 0).mp (by
      change (0 : ℝ) = minimaxError 1 0
      simp [minimaxError, hmin])
  simp [hmin] at he

def multiplierValueSource :
    Registration multiplierValueArena (type_of% @multiplier_error_eq_minimax_error_iff) where
  actual := multiplierValueActual
  bridge := Iff.rfl
  variation := ⟨@multiplier_error_eq_minimax_error_iff, multiplierValueRejected,
    multiplierValue_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    multiplierValueArena.Law multiplierValueActual multiplierValueRejected multiplierValue_rejected
  dependence := by
    intro i
    refine ⟨⟨1, 0⟩, 0, -1, ?_⟩
    change multiplierError 1 0 0 ≠ multiplierError 1 0 (-1)
    norm_num [multiplierError]

private abbrev slopesSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ErrorParams (fun _ => ℝ) (fun _ => Set ℝ)

private def slopesActual : Realization slopesSignature :=
  realize slopesSignature (fun _ p Y => compatibleSlopes p.1 p.2 Y) (fun e => nomatch e)

private def slopesRejected : Realization slopesSignature :=
  realize slopesSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem one_mem_compatibleSlopes : (1 : ℝ) ∈ compatibleSlopes 1 0 1 :=
  ⟨0, 0, 0, by norm_num, by norm_num, by simp [quarter_turn_observed, shiftedSin]⟩

private theorem slopes_dependence : ObservationalDependence slopesSignature slopesActual := by
  intro i
  refine ⟨⟨1, 0⟩, 1, 0, ?_⟩
  change compatibleSlopes 1 0 1 ≠ compatibleSlopes 1 0 0
  intro h
  have hOne := one_mem_compatibleSlopes
  rw [h] at hOne
  obtain ⟨c, a, δ, _, hδ, he⟩ := hOne
  have hzero : δ = 0 := abs_eq_zero.mp (le_antisymm hδ (abs_nonneg δ))
  simp [quarter_turn_observed, shiftedSin, hzero] at he

private abbrev slopesIntervalArena : Arena where
  signature := slopesSignature
  Law L := ∀ {R ε Y : ℝ}, 0 ≤ ε → |Y| ≤ R →
    L.readout () ⟨R, ε⟩ Y = Icc (-slopeUpper R ε (-Y)) (slopeUpper R ε Y)

private theorem slopesInterval_rejected : ¬ slopesIntervalArena.Law slopesRejected := by
  intro h
  have hY : |(1 : ℝ)| ≤ 1 := by norm_num
  have he : (∅ : Set ℝ) = compatibleSlopes 1 0 1 :=
    (h le_rfl hY).trans (compatible_slopes_eq_Icc le_rfl hY).symm
  have hw := one_mem_compatibleSlopes
  rw [← he] at hw
  exact hw

def slopesIntervalSource : Registration slopesIntervalArena (type_of% @compatible_slopes_eq_Icc) where
  actual := slopesActual
  bridge := Iff.rfl
  variation := ⟨@compatible_slopes_eq_Icc, slopesRejected, slopesInterval_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    slopesIntervalArena.Law slopesActual slopesRejected slopesInterval_rejected
  dependence := slopes_dependence

private abbrev slopesFeasibleArena : Arena where
  signature := slopesSignature
  Law L := ∀ {R ε Y : ℝ}, 0 ≤ R → 0 ≤ ε →
    ((L.readout () ⟨R, ε⟩ Y).Nonempty ↔ |Y| ≤ R)

private theorem slopesFeasible_rejected : ¬ slopesFeasibleArena.Law slopesRejected := by
  intro h
  have hw : (∅ : Set ℝ).Nonempty := (h (R := 1) (ε := 0) (Y := 1) zero_le_one le_rfl).mpr
    (by norm_num)
  exact hw.ne_empty rfl

def slopesFeasibleSource :
    Registration slopesFeasibleArena (type_of% @compatible_slopes_nonempty_iff) where
  actual := slopesActual
  bridge := Iff.rfl
  variation := ⟨@compatible_slopes_nonempty_iff, slopesRejected, slopesFeasible_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    slopesFeasibleArena.Law slopesActual slopesRejected slopesFeasible_rejected
  dependence := slopes_dependence

def derivativeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @deriv_harmonic_zero (Realization quarterTurnSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.deriv_harmonic_zero.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.derivativeSource
  realizationSource := none
  generated := false
  arena := .source ⟨derivativeArena⟩
  objectArena := .source ⟨derivativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source derivativeArena ⟨derivativeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quarterTurnSignature (fun _ _ g => deriv g 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def observedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @indistinguishable_slopes (Realization observedSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.indistinguishable_slopes.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.observedSource
  realizationSource := none
  generated := false
  arena := .source ⟨observedArena⟩
  objectArena := .source ⟨observedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source observedArena ⟨observedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observedSignature (fun _ p δ => observed 0 p.2 p.1 δ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def multiplierValueAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @multiplier_error_eq_minimax_error_iff (Realization multiplierValueSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.multiplier_error_eq_minimax_error_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.multiplierValueSource
  realizationSource := none
  generated := false
  arena := .source ⟨multiplierValueArena⟩
  objectArena := .source ⟨multiplierValueArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source multiplierValueArena ⟨multiplierValueSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize multiplierValueSignature (fun _ p k => multiplierError p.1 p.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def slopesIntervalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @compatible_slopes_eq_Icc (Realization slopesSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.compatible_slopes_eq_Icc.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.slopesIntervalSource
  realizationSource := none
  generated := false
  arena := .source ⟨slopesIntervalArena⟩
  objectArena := .source ⟨slopesIntervalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source slopesIntervalArena ⟨slopesIntervalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slopesSignature (fun _ p Y => compatibleSlopes p.1 p.2 Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def slopesFeasibleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @compatible_slopes_nonempty_iff (Realization slopesSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.compatible_slopes_nonempty_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration.slopesFeasibleSource
  realizationSource := none
  generated := false
  arena := .source ⟨slopesFeasibleArena⟩
  objectArena := .source ⟨slopesFeasibleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source slopesFeasibleArena ⟨slopesFeasibleSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slopesSignature (fun _ p Y => compatibleSlopes p.1 p.2 Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.PulseControl.PauliShiftCalibration
