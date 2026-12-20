import D5.S3.Geometry.ProbabilityTransport.SignedResidualTailCheck
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The boundary residual participates in the exact absolute tolerance test. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.SignedResidualTailCheck

open _root_.CostTransport.SignedResidualTailCheck
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

private abbrev ToleranceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a)

private def rejected : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := ToleranceSignature
  Law O := ∀
      (Q : Measure ℝ) (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c a : ℝ} (_hc : 0 < c) (_hca : c ≤ a) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hlo : ∀ᵐ w ∂Q, w ≤ a → 0 ≤ g w) (_hhi : ∀ᵐ w ∂Q, a < w → g w ≤ 0),
      let ρ := (Q.restrict (Iic a)).withDensity (fun w => ENNReal.ofReal (g w / w))
      let b := -(∫ w in Ioi a, w⁻¹ * g w ∂Q)
      ∃ q ∈ Icc c a,
        ρ.real (Ioi q) ≤ b ∧ (q = c ∨ b ≤ ρ.real (Ici q)) ∧
        (∀ t ≥ c, correction Q g q ≤ correction Q g t) ∧
        ∀ ε ≥ 0, (∀ t ≥ c, |correction Q g t| ≤ ε) ↔
          (correction Q g c ≤ O.readout () () ε ∧ -correction Q g q ≤ ε)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := 0
  let g : ℝ → ℝ := fun _ => 0
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by simp [Q]
  have hlo : ∀ᵐ w ∂Q, w ≤ 1 → 0 ≤ g w := by simp [Q]
  have hhi : ∀ᵐ w ∂Q, (1 : ℝ) < w → g w ≤ 0 := by simp [Q]
  obtain ⟨_, _, _, _, _, htest⟩ := law Q g (by simp [g]) (c := 1) (a := 1)
    zero_lt_one le_rfl hQ hlo hhi
  have hneg := ((htest 0 le_rfl).mp (fun _ _ => by simp [Q, correction])).1
  change correction Q g 1 ≤ -1 at hneg
  norm_num [Q, correction] at hneg

def family : Registration arena (type_of% @signed_tail_crossing_two_tests) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_tail_crossing_two_tests, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_tail_crossing_two_tests) (Realization ToleranceSignature) Unit Unit where
  unitName := `CostTransport.SignedResidualTailCheck.signed_tail_crossing_two_tests.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.SignedResidualTailCheck.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.SignedResidualTailCheck
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "arg",
        "arg", "arg", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.SignedResidualTailCheck
