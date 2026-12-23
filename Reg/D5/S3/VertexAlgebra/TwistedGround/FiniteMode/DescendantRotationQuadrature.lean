import Reg.Support.FactorialFockMetric
import Reg.Support.SingleDependentReadout
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature

/-! Equality observation for Fourier extraction from the actual angular response. -/

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.VertexAlgebra.FactorialFockMetric
open LeanInformationAudit

namespace Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature
namespace contourResponse_fourier

abbrev arena : Arena where
  signature := complexSignature
  Law R := ∀ {T : ℝ}, 0 < T → ∀ (A M : ℝ → ℂ),
    Continuous A → Continuous M → Function.Periodic A T → ∀ n : ℤ,
    R.readout () ()
      (angularMean T (fun δ => angularCharacter T n δ * contourResponse T A M δ))
      (angularCoefficient T A n * angularCoefficient T M (-n))

private theorem rejected_fails : ¬ arena.Law complexFalse := by
  intro h
  exact h (T := 1) (by norm_num) (fun _ => 0) (fun _ => 0)
    continuous_const continuous_const (fun _ => rfl) 0

def family : Registration arena (type_of% (@contourResponse_fourier)) where
  actual := complexEqual
  bridge := Iff.rfl
  variation := ⟨@contourResponse_fourier, complexFalse, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law complexEqual complexFalse rejected_fails
  dependence := complexEqualDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@contourResponse_fourier) (Realization complexSignature) Type Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature.contourResponse_fourier.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature.contourResponse_fourier.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize complexSignature complexEqual.readout complexEqual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end contourResponse_fourier
end Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.DescendantRotationQuadrature
