import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
import Reg.Support.SingleDependentReadout

/-! Observe the phase mass, crossing, and scalar Fourier kernels. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.Reg.Support LeanInformationAudit MeasureTheory Real Set

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellMass

set_option autoImplicit false

noncomputable section

abbrev aliasSignature : Signature :=
  SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def aliasActual : Realization aliasSignature :=
  realize aliasSignature (fun _ p θ => aliasMass p.1 p.2 θ) (fun e => nomatch e)

def aliasZero : Realization aliasSignature :=
  realize aliasSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev aliasArena : Arena where
  signature := aliasSignature
  Law R := ∀ {P b θ : ℝ}, 0 < b → θ ∈ Ioc 0 P →
    R.readout () ⟨P, b⟩ θ = (P / b) * exp (-θ / b) / (1 - exp (-P / b))

private theorem alias_zero_rejected : ¬ aliasArena.Law aliasZero := by
  intro h
  have htest := h (P := 2) (b := 1) (θ := 1)
    (by norm_num) (by constructor <;> norm_num)
  change (0 : ℝ) = (2 / 1) * exp (-1 / 1) / (1 - exp (-2 / 1)) at htest
  have hden : 0 < 1 - exp (-(2 : ℝ) / 1) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  exact (ne_of_gt (div_pos (mul_pos (by norm_num) (exp_pos _)) hden)) htest.symm

private theorem alias_dependence : ObservationalDependence aliasSignature aliasActual := by
  intro role
  cases role
  refine ⟨⟨3, 1⟩, 1, 2, ?_⟩
  change aliasMass 3 1 1 ≠ aliasMass 3 1 2
  have hφ₁ : (1 : ℝ) ∈ Ioc 0 3 := by constructor <;> norm_num
  have hφ₂ : (2 : ℝ) ∈ Ioc 0 3 := by constructor <;> norm_num
  rw [aliasMass_eq_geometric (by norm_num) hφ₁, aliasMass_eq_geometric (by norm_num) hφ₂]
  simp only [div_one]
  apply ne_of_gt
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by norm_num)) (by norm_num))
    (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))

def aliasFamily : Registration aliasArena (type_of% @aliasMass_eq_geometric) where
  actual := aliasActual
  bridge := Iff.rfl
  variation := ⟨@aliasMass_eq_geometric, aliasZero, alias_zero_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity aliasArena.Law
    aliasActual aliasZero alias_zero_rejected
  dependence := alias_dependence

def aliasAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aliasMass_eq_geometric) (Realization aliasSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.aliasMass_eq_geometric.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellMass.aliasFamily
  realizationSource := none
  generated := false
  arena := .source ⟨aliasArena⟩
  objectArena := .source ⟨aliasArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source aliasArena ⟨aliasFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize aliasSignature (fun _ p θ => aliasMass p.1 p.2 θ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev crossingArena : Arena where
  signature := aliasSignature
  Law R := ∀ {P b θ : ℝ}, 0 < b → θ ∈ Ioc 0 P →
    (R.readout () ⟨P, b⟩ θ = 1 ↔ θ = b * log ((P / b) / (1 - exp (-P / b))))

private theorem crossing_zero_rejected : ¬ crossingArena.Law aliasZero := by
  intro h
  have hb : (0 : ℝ) < 1 := by norm_num
  obtain ⟨θ, hθ, hmass⟩ := (exists_unique_aliasMass_eq_one
    (by norm_num : (0 : ℝ) < 2) hb).exists
  have hphase : θ ∈ Ioc 0 2 := ⟨hθ.1, hθ.2.le⟩
  exact zero_ne_one ((h hb hphase).2 ((aliasMass_eq_one_iff hb hphase).1 hmass))

def crossingFamily : Registration crossingArena (type_of% @aliasMass_eq_one_iff) where
  actual := aliasActual
  bridge := Iff.rfl
  variation := ⟨@aliasMass_eq_one_iff, aliasZero, crossing_zero_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity crossingArena.Law
    aliasActual aliasZero crossing_zero_rejected
  dependence := alias_dependence

def crossingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aliasMass_eq_one_iff) (Realization aliasSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.aliasMass_eq_one_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellMass.crossingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨crossingArena⟩
  objectArena := .source ⟨crossingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source crossingArena ⟨crossingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize aliasSignature (fun _ p θ => aliasMass p.1 p.2 θ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev equalMassArena : Arena where
  signature := aliasSignature
  Law R := ∀ {P b : ℝ}, 0 < P → 0 < b →
    ∃! θ : ℝ, θ ∈ Ioo 0 P ∧ R.readout () ⟨P, b⟩ θ = 1

private theorem equal_mass_zero_rejected : ¬ equalMassArena.Law aliasZero := by
  intro h
  obtain ⟨θ, hθ⟩ := (h (P := 2) (b := 1) (by norm_num) (by norm_num)).exists
  have htest : (0 : ℝ) = 1 := hθ.2
  norm_num at htest

def equalMassFamily : Registration equalMassArena (type_of% @exists_unique_aliasMass_eq_one) where
  actual := aliasActual
  bridge := Iff.rfl
  variation := ⟨@exists_unique_aliasMass_eq_one, aliasZero, equal_mass_zero_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity equalMassArena.Law
    aliasActual aliasZero equal_mass_zero_rejected
  dependence := alias_dependence

def equalMassAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_unique_aliasMass_eq_one) (Realization aliasSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.exists_unique_aliasMass_eq_one.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellMass.equalMassFamily
  realizationSource := none
  generated := false
  arena := .source ⟨equalMassArena⟩
  objectArena := .source ⟨equalMassArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equalMassArena ⟨equalMassFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize aliasSignature (fun _ p θ => aliasMass p.1 p.2 θ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev transformSignature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℂ)

def transformActual : Realization transformSignature :=
  realize transformSignature (fun _ b x => (1 - Complex.I * b * x)⁻¹) (fun e => nomatch e)

def transformZero : Realization transformSignature :=
  realize transformSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev transformArena : Arena where
  signature := transformSignature
  Law R := ∀ {b : ℝ}, 0 < b → ∀ x : ℝ,
    (∫ t : ℝ, (density b t : ℂ) * Complex.exp (Complex.I * x * t)) = R.readout () b x

private theorem transform_zero_rejected : ¬ transformArena.Law transformZero := by
  intro h
  have hx := h (b := 1) (by norm_num) 0
  rw [integral_density_exp_I (by norm_num : (0 : ℝ) < 1)] at hx
  change (1 - Complex.I * (1 : ℝ) * (0 : ℝ))⁻¹ = (0 : ℂ) at hx
  norm_num at hx

private theorem transform_dependence : ObservationalDependence transformSignature transformActual := by
  intro role
  cases role
  refine ⟨1, 0, 1, ?_⟩
  change (1 - Complex.I * (1 : ℝ) * (0 : ℝ))⁻¹ ≠
    (1 - Complex.I * (1 : ℝ) * (1 : ℝ))⁻¹
  intro h
  have hh := congrArg Complex.im (inv_injective h)
  norm_num [Complex.mul_im, Complex.sub_im] at hh

def transformFamily : Registration transformArena (type_of% @integral_density_exp_I) where
  actual := transformActual
  bridge := Iff.rfl
  variation := ⟨@integral_density_exp_I, transformZero, transform_zero_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity transformArena.Law
    transformActual transformZero transform_zero_rejected
  dependence := transform_dependence

def transformAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_density_exp_I) (Realization transformSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.integral_density_exp_I.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellMass.transformFamily
  realizationSource := none
  generated := false
  arena := .source ⟨transformArena⟩
  objectArena := .source ⟨transformArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transformArena ⟨transformFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transformSignature
    (fun _ b x => (1 - Complex.I * b * x)⁻¹) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def aliasKernel (b θ : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ) * (∑' j : ℤ, (density b (θ + 2 * π * j) : ℂ) *
    Complex.exp (Complex.I * (θ + 2 * π * (j : ℝ) : ℝ)))

private theorem one_scale_phase_exists : ∃ θ : ℝ, θ ∈ Ioo 0 (2 * π) ∧
    aliasMass (2 * π) 1 θ = 1 :=
  (exists_unique_aliasMass_eq_one (by positivity : 0 < 2 * π)
    (by norm_num : (0 : ℝ) < 1)).exists

private def oneScalePhase : ℝ := Classical.choose one_scale_phase_exists

abbrev separationSignature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℂ)

def separationActual : Realization separationSignature :=
  realize separationSignature
    (fun _ _ b => ∫ t : ℝ, (density b t : ℂ) * Complex.exp (Complex.I * t))
    (fun e => nomatch e)

def separationRejected : Realization separationSignature :=
  realize separationSignature (fun _ _ _ => aliasKernel 1 oneScalePhase) (fun e => nomatch e)

abbrev separationArena : Arena where
  signature := separationSignature
  Law R := ∀ {b θ : ℝ}, 0 < b → 1 ≤ aliasMass (2 * π) b θ →
    ‖R.readout () () b‖ < ‖aliasKernel b θ‖

private theorem separation_rejected : ¬ separationArena.Law separationRejected := by
  intro h
  have hfalse := h (b := 1) (θ := oneScalePhase) (by norm_num)
    (Classical.choose_spec one_scale_phase_exists).2.ge
  exact lt_irrefl _ hfalse

private theorem separation_dependence : ObservationalDependence
    separationSignature separationActual := by
  intro role
  cases role
  refine ⟨(), 1, 2, ?_⟩
  change (∫ t : ℝ, (density 1 t : ℂ) * Complex.exp (Complex.I * t)) ≠
    ∫ t : ℝ, (density 2 t : ℂ) * Complex.exp (Complex.I * t)
  have h₁ := integral_density_exp_I (by norm_num : (0 : ℝ) < 1) 1
  have h₂ := integral_density_exp_I (by norm_num : (0 : ℝ) < 2) 1
  simp only [Complex.ofReal_one, mul_one] at h₁ h₂
  rw [h₁, h₂]
  intro h
  have hh := congrArg Complex.im (inv_injective h)
  norm_num [Complex.mul_im, Complex.sub_im] at hh

def separationFamily : Registration separationArena (type_of% @equalMass_kernel_separation) where
  actual := separationActual
  bridge := Iff.rfl
  variation := ⟨@equalMass_kernel_separation, separationRejected, separation_rejected⟩
  sensitivity := SingleDependentReadout.sensitivity separationArena.Law
    separationActual separationRejected separation_rejected
  dependence := separation_dependence

def separationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equalMass_kernel_separation) (Realization separationSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.equalMass_kernel_separation.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellMass.separationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨separationArena⟩
  objectArena := .source ⟨separationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source separationArena ⟨separationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize separationSignature
    (fun _ _ b => ∫ t : ℝ, (density b t : ℂ) * Complex.exp (Complex.I * t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellMass
