import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
import Reg.Support.SingleDependentReadout
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The plane wave and its rank-one projection respond to changes of frequency. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.Reg.Support LeanInformationAudit MeasureTheory Set InnerProductSpace
open scoped InnerProductSpace

namespace Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation

set_option autoImplicit false

noncomputable section

private theorem zero_frequency_orthogonal :
    ⟪unitCellWave 0, unitCellWave (2 * Real.pi)⟫_ℂ = 0 := by
  have hi : ⟪unitCellWave 0, unitCellWave (2 * Real.pi)⟫_ℂ =
      ∫ x, Complex.exp ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) * x) ∂(cellMeasure 1) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [unitCellWave_ae 0, unitCellWave_ae (2 * Real.pi)] with x h₀ h₁
    rw [RCLike.inner_apply', h₀, h₁]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, map_one, one_mul]
    congr 1
    push_cast
    ring
  rw [hi]
  rw [cellMeasure, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  change (∫ x in Ioc (0 : ℝ) 1, Complex.exp ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) * x)) = 0
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_exp_mul_complex]
  · simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    rw [Complex.exp_two_pi_mul_I, sub_self, zero_div]
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

private theorem wave_zero_ne_period : unitCellWave 0 ≠ unitCellWave (2 * Real.pi) := by
  intro hw
  have hh := zero_frequency_orthogonal
  rw [← hw, inner_self_eq_norm_sq_to_K, unitCellWave_norm] at hh
  norm_num at hh

private theorem projection_zero_ne_period :
    unitCellProjection 0 ≠ unitCellProjection (2 * Real.pi) := by
  intro hp
  let u := unitCellWave 0
  let v := unitCellWave (2 * Real.pi)
  have h := congrArg
    (fun T : TraceClass (Cell 1) => T.1 u) hp
  change rankOne ℂ u u u = rankOne ℂ v v u at h
  have hi : ⟪v, u⟫_ℂ = 0 := by
    rw [← inner_conj_symm, zero_frequency_orthogonal, map_zero]
  have hu : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖u‖ = 1 from unitCellWave_norm 0]
    norm_num
  rw [rankOne_apply, rankOne_apply, hi, zero_smul, hu, one_smul] at h
  have hn := unitCellWave_norm 0
  change ‖u‖ = 1 at hn
  rw [h, norm_zero] at hn
  norm_num at hn

abbrev waveSignature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Cell 1)

private def waveActual : Realization waveSignature :=
  realize waveSignature (fun _ _ t => unitCellWave t) (fun e => nomatch e)

private def waveZero : Realization waveSignature :=
  realize waveSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem wave_dependence : ObservationalDependence waveSignature waveActual := by
  intro r
  cases r
  exact ⟨(), 0, 2 * Real.pi, wave_zero_ne_period⟩

abbrev projectionSignature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => TraceClass (Cell 1))

def projectionActual : Realization projectionSignature :=
  realize projectionSignature (fun _ _ t => unitCellProjection t) (fun e => nomatch e)

def projectionZero : Realization projectionSignature :=
  realize projectionSignature (fun _ _ _ => 0) (fun e => nomatch e)

theorem projection_dependence : ObservationalDependence projectionSignature projectionActual := by
  intro r
  cases r
  exact ⟨(), 0, 2 * Real.pi, projection_zero_ne_period⟩

abbrev waveNormArena : Arena where
  signature := waveSignature
  Law R := ∀ a : ℝ, ‖R.readout () () a‖ = 1

private theorem zero_wave_wrong_norm : ¬ waveNormArena.Law waveZero := by
  intro h
  have hz : ‖(0 : Cell 1)‖ = 1 := h 0
  simpa using hz

abbrev projectionNormArena : Arena where
  signature := projectionSignature
  Law R := ∀ t : ℝ, ‖R.readout () () t‖ = 1

private theorem zero_projection_wrong_norm : ¬ projectionNormArena.Law projectionZero := by
  intro h
  have hz : ‖(0 : TraceClass (Cell 1))‖ = 1 := h 0
  simpa using hz

abbrev projectionContinuityArena : Arena where
  signature := projectionSignature
  Law R := LipschitzWith 2 (R.readout () ())

private def isolatedProjection : Realization projectionSignature :=
  realize projectionSignature
    (fun _ _ t => if t = 0 then unitCellProjection 0 else 0)
    (fun e => nomatch e)

private theorem isolated_projection_not_lipschitz : ¬ projectionContinuityArena.Law isolatedProjection := by
  intro h
  have hb := h.dist_le_mul (0 : ℝ) (1 / 4)
  change dist (ite ((0 : ℝ) = 0) (unitCellProjection 0) 0)
    (ite ((1 / 4 : ℝ) = 0) (unitCellProjection 0) 0) ≤ 2 * dist (0 : ℝ) (1 / 4) at hb
  rw [if_pos rfl, if_neg (by norm_num : (1 / 4 : ℝ) ≠ 0), dist_zero_right,
    unitCellProjection_norm, Real.dist_eq] at hb
  norm_num at hb

def waveNormFamily : Registration waveNormArena (type_of% @unitCellWave_norm) where
  actual := waveActual
  bridge := Iff.rfl
  variation := ⟨@unitCellWave_norm, waveZero, zero_wave_wrong_norm⟩
  sensitivity := SingleDependentReadout.sensitivity
    waveNormArena.Law waveActual waveZero zero_wave_wrong_norm
  dependence := wave_dependence

def waveNormAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unitCellWave_norm) (Realization waveSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.unitCellWave_norm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation.waveNormFamily
  realizationSource := none
  generated := false
  arena := .source ⟨waveNormArena⟩
  objectArena := .source ⟨waveNormArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source waveNormArena ⟨waveNormFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize waveSignature (fun _ _ t => unitCellWave t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def projectionNormFamily : Registration projectionNormArena (type_of% @unitCellProjection_norm) where
  actual := projectionActual
  bridge := Iff.rfl
  variation := ⟨@unitCellProjection_norm, projectionZero, zero_projection_wrong_norm⟩
  sensitivity := SingleDependentReadout.sensitivity
    projectionNormArena.Law projectionActual projectionZero zero_projection_wrong_norm
  dependence := projection_dependence

def projectionNormAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unitCellProjection_norm) (Realization projectionSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.unitCellProjection_norm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation.projectionNormFamily
  realizationSource := none
  generated := false
  arena := .source ⟨projectionNormArena⟩
  objectArena := .source ⟨projectionNormArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionNormArena ⟨projectionNormFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectionSignature (fun _ _ t => unitCellProjection t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def projectionContinuityFamily : Registration projectionContinuityArena (type_of% @unitCellProjection_lipschitz) where
  actual := projectionActual
  bridge := Iff.rfl
  variation := ⟨@unitCellProjection_lipschitz, isolatedProjection, isolated_projection_not_lipschitz⟩
  sensitivity := SingleDependentReadout.sensitivity
    projectionContinuityArena.Law projectionActual isolatedProjection isolated_projection_not_lipschitz
  dependence := projection_dependence

def projectionContinuityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unitCellProjection_lipschitz) (Realization projectionSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.unitCellProjection_lipschitz.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation.projectionContinuityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨projectionContinuityArena⟩
  objectArena := .source ⟨projectionContinuityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionContinuityArena ⟨projectionContinuityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectionSignature (fun _ _ t => unitCellProjection t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev waveRepresentativeArena : Arena where
  signature := waveSignature
  Law R := ∀ a : ℝ, (R.readout () () a : ℝ → ℂ) =ᵐ[cellMeasure 1]
    fun x => Complex.exp (((a * x : ℝ) : ℂ) * Complex.I)

private theorem zero_wave_wrong_representative : ¬ waveRepresentativeArena.Law waveZero := by
  intro h
  have hz : (0 : Cell 1) = unitCellWave 0 := by
    apply Lp.ext
    exact (h 0).trans (unitCellWave_ae 0).symm
  have hnorm := unitCellWave_norm 0
  rw [← hz, norm_zero] at hnorm
  norm_num at hnorm

def waveRepresentativeFamily : Registration waveRepresentativeArena (type_of% @unitCellWave_ae) where
  actual := waveActual
  bridge := Iff.rfl
  variation := ⟨@unitCellWave_ae, waveZero, zero_wave_wrong_representative⟩
  sensitivity := SingleDependentReadout.sensitivity waveRepresentativeArena.Law waveActual waveZero zero_wave_wrong_representative
  dependence := wave_dependence

def waveRepresentativeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unitCellWave_ae) (Realization waveSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.unitCellWave_ae.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation.waveRepresentativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨waveRepresentativeArena⟩
  objectArena := .source ⟨waveRepresentativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source waveRepresentativeArena ⟨waveRepresentativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize waveSignature (fun _ _ t => unitCellWave t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev rotationParams := Σ _ : ℝ, ℝ

abbrev rotationSignature : Signature :=
  SingleDependentReadout.signature rotationParams (fun p => Cell p.1) (fun p => Cell p.1)

private def rotationActual : Realization rotationSignature :=
  realize rotationSignature (fun _ p u => rotationUnitary p.1 p.2 u) (fun e => nomatch e)

private def rotationZero : Realization rotationSignature :=
  realize rotationSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev rotationRepresentativeArena : Arena where
  signature := rotationSignature
  Law R := ∀ (ell a : ℝ) (u : Cell ell),
    (R.readout () ⟨ell, a⟩ u : ℝ → ℂ) =ᵐ[cellMeasure ell]
      fun x => Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) * u x

private theorem rotation_dependence : ObservationalDependence rotationSignature rotationActual := by
  intro r
  cases r
  refine ⟨⟨1, 0⟩, constantWave, 0, ?_⟩
  change rotationUnitary 1 0 constantWave ≠ rotationUnitary 1 0 0
  intro h
  have hh := (rotationUnitary 1 0).injective h
  have hnorm := constantWave_norm
  rw [hh, norm_zero] at hnorm
  norm_num at hnorm

private theorem zero_rotation_wrong_representative : ¬ rotationRepresentativeArena.Law rotationZero := by
  intro h
  have hz : (0 : Cell 1) = rotationUnitary 1 0 constantWave := by
    apply Lp.ext
    exact (h 1 0 constantWave).trans (rotationUnitary_ae 1 0 constantWave).symm
  have hn : ‖rotationUnitary 1 0 constantWave‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, constantWave_norm]
  rw [← hz, norm_zero] at hn
  norm_num at hn

abbrev rotationOperatorSignature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Cell 1 →L[ℂ] Cell 1)

private def rotationOperator (a : ℝ) : Cell 1 →L[ℂ] Cell 1 :=
  (rotationUnitary 1 a).toLinearIsometry.toContinuousLinearMap

private def rotationOperatorActual : Realization rotationOperatorSignature :=
  realize rotationOperatorSignature (fun _ _ a => rotationOperator a) (fun e => nomatch e)

private def isolatedRotation : Realization rotationOperatorSignature :=
  realize rotationOperatorSignature (fun _ _ a => if a = 0 then rotationOperator 0 else 0)
    (fun e => nomatch e)

abbrev rotationContinuityArena : Arena where
  signature := rotationOperatorSignature
  Law R := LipschitzWith 1 (R.readout () ())

private theorem rotationOperator_dependence :
    ObservationalDependence rotationOperatorSignature rotationOperatorActual := by
  intro r
  cases r
  refine ⟨(), 0, 2 * Real.pi, ?_⟩
  intro h
  exact wave_zero_ne_period (congrArg (fun A : Cell 1 →L[ℂ] Cell 1 => A constantWave) h)

private theorem isolated_rotation_not_lipschitz :
    ¬ rotationContinuityArena.Law isolatedRotation := by
  intro h
  have hb := h.dist_le_mul (0 : ℝ) (1 / 2)
  change dist (ite ((0 : ℝ) = 0) (rotationOperator 0) 0)
    (ite ((1 / 2 : ℝ) = 0) (rotationOperator 0) 0) ≤ 1 * dist (0 : ℝ) (1 / 2) at hb
  rw [ite_eq_left rfl, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0), dist_zero_right,
    one_mul, Real.dist_eq] at hb
  have hop := (rotationOperator 0).le_opNorm constantWave
  change ‖unitCellWave 0‖ ≤ ‖rotationOperator 0‖ * ‖constantWave‖ at hop
  rw [unitCellWave_norm, constantWave_norm, mul_one] at hop
  norm_num at hb
  linarith

def rotationRepresentativeFamily : Registration rotationRepresentativeArena (type_of% @rotationUnitary_ae) where
  actual := rotationActual
  bridge := Iff.rfl
  variation := ⟨@rotationUnitary_ae, rotationZero, zero_rotation_wrong_representative⟩
  sensitivity := SingleDependentReadout.sensitivity rotationRepresentativeArena.Law rotationActual rotationZero zero_rotation_wrong_representative
  dependence := rotation_dependence

def rotationRepresentativeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rotationUnitary_ae) (Realization rotationSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.rotationUnitary_ae.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation.rotationRepresentativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rotationRepresentativeArena⟩
  objectArena := .source ⟨rotationRepresentativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rotationRepresentativeArena ⟨rotationRepresentativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rotationSignature (fun _ p u => rotationUnitary p.1 p.2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rotationContinuityFamily : Registration rotationContinuityArena (type_of% @unit_modulation_lipschitz) where
  actual := rotationOperatorActual
  bridge := Iff.rfl
  variation := ⟨@unit_modulation_lipschitz, isolatedRotation, isolated_rotation_not_lipschitz⟩
  sensitivity := SingleDependentReadout.sensitivity rotationContinuityArena.Law rotationOperatorActual isolatedRotation isolated_rotation_not_lipschitz
  dependence := rotationOperator_dependence

def rotationContinuityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unit_modulation_lipschitz) (Realization rotationOperatorSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.unit_modulation_lipschitz.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation.rotationContinuityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rotationContinuityArena⟩
  objectArena := .source ⟨rotationContinuityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rotationContinuityArena ⟨rotationContinuityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rotationOperatorSignature (fun _ _ t => (rotationUnitary 1 t).toLinearIsometry.toContinuousLinearMap) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
