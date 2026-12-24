import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.SineGaussianIntegral
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.Fourier.SineGaussianIntegral
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Analytic.Fourier.SineGaussianIntegral

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ ↦ ℝ) (fun _ ↦ ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ b ↦ angularIntegral b) (fun e ↦ nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ ↦ 0) (fun e ↦ nomatch e)

/-- The equality-case observation can vary while the bound and parameter domain stay fixed. -/
def arena : Arena where
  signature := signature
  Law R := ∀ (b : ℝ), 0 ≤ b →
    angularIntegral b ≤ Real.pi / Real.sqrt (1 + b) ∧
      (R.readout () () b = Real.pi / Real.sqrt (1 + b) ↔ b = 0)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := (h 0 le_rfl).2.mpr rfl
  have hpi : (0 : ℝ) = Real.pi := by
    simpa [rejected, realize] using he
  exact Real.pi_pos.ne hpi

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change angularIntegral 0 ≠ angularIntegral 1
  have h₀ : angularIntegral 0 = Real.pi := by
    simpa using (angularIntegral_le 0 le_rfl).2.mpr rfl
  have h₂ : (1 : ℝ) ≤ Real.sqrt (1 + 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 1 + 1)
  have h₁ := (angularIntegral_le 1 zero_le_one).1
  have hbound : Real.pi / Real.sqrt (1 + 1) ≤ Real.pi := by
    exact (div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right Real.pi_pos.le h₂)
  have hne := (angularIntegral_le 1 zero_le_one).2.not.mpr one_ne_zero
  rw [h₀]
  exact ((lt_of_le_of_ne h₁ hne).trans_le hbound).ne'

def evidence : Registration arena (type_of% angularIntegral_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨angularIntegral_le, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    angularIntegral_le (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.SineGaussianIntegral.angularIntegral_le.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.SineGaussianIntegral.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b ↦ angularIntegral b) (fun e ↦ nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.SineGaussianIntegral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.SineGaussianIntegral
