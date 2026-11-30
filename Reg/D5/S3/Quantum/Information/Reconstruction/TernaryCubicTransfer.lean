import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the spectral and cubic readouts of a ternary law. -/

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer

open LeanInformationAudit Polynomial Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer

open private mode_gram modeMatrix energy center_jointMass uniformJoint_jointMass from
  D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer

noncomputable section

private theorem centered_zero : Centered (0 : TernaryMatrix) := by
  constructor <;> intro i <;> simp

private theorem uniformLaw : UniformJoint (jointMass (0 : TernaryMatrix)) :=
  uniformJoint_jointMass centered_zero (by simp)

private theorem spec_zero : gramCharpoly (0 : TernaryMatrix) = gramSpectrum 0 0 := by
  have hzero : modeMatrix 0 0 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [modeMatrix, Matrix.cons_val_two]
  simpa only [hzero, add_zero, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
    mode_gram 0 0 0 0 0 0 (by norm_num [energy]) (by norm_num [energy])

private def allOnes : TernaryMatrix := Matrix.of fun _ _ => 1

private theorem moment_dep : moment 3 (0 : TernaryMatrix) ≠ moment 3 allOnes := by
  norm_num [moment, allOnes, Fin.sum_univ_three]

private theorem gram_dep : gramCharpoly (0 : TernaryMatrix) ≠ gramCharpoly allOnes := by
  intro h
  have he := congrArg (Polynomial.eval (1 : ℝ)) h
  rw [spec_zero] at he
  norm_num [gramSpectrum, gramCharpoly, Matrix.eval_charpoly, Matrix.det_fin_three,
    transfer, allOnes, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at he

abbrev momentSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => TernaryMatrix) (fun _ => ℝ)

abbrev gramSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => TernaryMatrix) (fun _ => ℝ[X])

def actualMoment : Realization momentSignature :=
  realize momentSignature (fun _ _ F => moment 3 F) (fun e => nomatch e)

def rejectedMoment : Realization momentSignature :=
  realize momentSignature (fun _ _ _ => 2) (fun e => nomatch e)

def actualGram : Realization gramSignature :=
  realize gramSignature (fun _ _ F => gramCharpoly F) (fun e => nomatch e)

def rejectedGram : Realization gramSignature :=
  realize gramSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem momentDependence : ObservationalDependence momentSignature actualMoment := by
  intro i
  cases i
  exact ⟨(), 0, allOnes, moment_dep⟩

private theorem gramDependence : ObservationalDependence gramSignature actualGram := by
  intro i
  cases i
  exact ⟨(), 0, allOnes, gram_dep⟩

abbrev boundArena : Arena where
  signature := momentSignature
  Law S := ∀ {F : TernaryMatrix} {u v : ℝ}, Centered F → 0 ≤ v → v ≤ u →
    gramCharpoly F = gramSpectrum (u ^ 2) (v ^ 2) →
    moment 2 F = 1 + u ^ 2 + v ^ 2 ∧ S.readout () () F ∈ cubicInterval u v

abbrev rangeArena : Arena where
  signature := momentSignature
  Law S := ∀ {u v q : ℝ}, 0 ≤ v → v ≤ u →
    ((∃ P : TernaryMatrix, UniformJoint P ∧
      gramCharpoly (center P) = gramSpectrum (u ^ 2) (v ^ 2) ∧
      S.readout () () (center P) = q) ↔ u ≤ 1 ∧ q ∈ fullCubicInterval u v)

abbrev spectrumArena : Arena where
  signature := gramSignature
  Law S := ∀ {P : TernaryMatrix}, UniformJoint P →
    ∃ u v : ℝ, 0 ≤ v ∧ v ≤ u ∧ u ≤ 1 ∧
      S.readout () () (center P) = gramSpectrum (u ^ 2) (v ^ 2)

private theorem rejected_bound : ¬ boundArena.Law rejectedMoment := by
  intro h
  have hb := (h (F := 0) (u := 0) (v := 0) centered_zero le_rfl le_rfl
    (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using spec_zero)).2
  change (2 : ℝ) ∈ cubicInterval 0 0 at hb
  norm_num [cubicInterval] at hb

private theorem rejected_range : ¬ rangeArena.Law rejectedMoment := by
  intro h
  have hr := (h (u := 0) (v := 0) (q := 1) le_rfl le_rfl).mpr
    (by norm_num [fullCubicInterval, cubicDecrease])
  obtain ⟨P, _, _, hp⟩ := hr
  change (2 : ℝ) = 1 at hp
  norm_num at hp

private theorem rejected_spectrum : ¬ spectrumArena.Law rejectedGram := by
  intro h
  obtain ⟨u, v, _, _, _, hs⟩ := h uniformLaw
  change (0 : ℝ[X]) = gramSpectrum (u ^ 2) (v ^ 2) at hs
  exact (mul_ne_zero (X_sub_C_ne_zero (1 : ℝ))
    (mul_ne_zero (X_sub_C_ne_zero (u ^ 2)) (X_sub_C_ne_zero (v ^ 2)))) hs.symm

def boundFamily : Registration boundArena (type_of% @moments_of_spectrum) where
  actual := actualMoment
  bridge := Iff.rfl
  variation := ⟨@moments_of_spectrum, rejectedMoment, rejected_bound⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    boundArena.Law actualMoment rejectedMoment rejected_bound
  dependence := momentDependence

def rangeFamily : Registration rangeArena (type_of% @uniformJoint_cubicMoment_iff_full) where
  actual := actualMoment
  bridge := Iff.rfl
  variation := ⟨@uniformJoint_cubicMoment_iff_full, rejectedMoment, rejected_range⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    rangeArena.Law actualMoment rejectedMoment rejected_range
  dependence := momentDependence

def spectrumFamily : Registration spectrumArena (type_of% @uniformJoint_has_physicalSpectrum) where
  actual := actualGram
  bridge := Iff.rfl
  variation := ⟨@uniformJoint_has_physicalSpectrum, rejectedGram, rejected_spectrum⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    spectrumArena.Law actualGram rejectedGram rejected_spectrum
  dependence := gramDependence

def boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moments_of_spectrum) (Realization momentSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer.boundUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature (fun _ _ F => moment 3 F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rangeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniformJoint_cubicMoment_iff_full) (Realization momentSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer.rangeUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer.rangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rangeArena⟩
  objectArena := .source ⟨rangeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rangeArena ⟨rangeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature (fun _ _ F => moment 3 F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def spectrumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniformJoint_has_physicalSpectrum) (Realization gramSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer.spectrumUnit
  realizationName := `Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer.spectrumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨spectrumArena⟩
  objectArena := .source ⟨spectrumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spectrumArena ⟨spectrumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gramSignature (fun _ _ F => gramCharpoly F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.Reconstruction.TernaryCubicTransfer
