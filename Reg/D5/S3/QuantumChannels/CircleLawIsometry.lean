import D5.S3.QuantumChannels.CircleLawIsometry
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.QuantumChannels.CircleLawIsometry

open _root_.D5.S3.QuantumChannels.CircleLawIsometry
open _root_.D5.S3.Quantum.Measurement.BasisMeasurementProjection (HermitianSpace)
open _root_.D5.S3.QuantumChannels.CoPRelativeQuantumnessRefutation (IsDensity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ η => η) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

/-- The observation is the strength at which the circle law is tested in the equivalence. -/
private abbrev circleArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d),
    (∀ (η : ℝ) (X : HermitianSpace d),
      linearEntropy (mix E η X) - linearEntropy X -
          η * (2 - η) * (linearEntropy (E X) - linearEntropy X) =
        1 / 2 * η * (1 - η) * (hsSq (reflection E X) - hsSq X)) ∧
    (∀ η : ℝ, η ≠ 0 → η ≠ 1 →
      ((∀ ρ : HermitianSpace d, IsDensity ρ.1 → ρ.1.rank ≤ 2 →
          CircleLaw E (R.readout () () η) ρ) ↔
        ∀ X : HermitianSpace d, hsSq (reflection E X) = hsSq X)) ∧
    ((∀ X : HermitianSpace d, hsSq (reflection E X) = hsSq X) →
      ∀ (η : ℝ) (X : HermitianSpace d), CircleLaw E η X)

/-- Tested at strength zero the law is empty, so it cannot detect that the reflection
`3·id` of doubling is not an isometry in dimension one. -/
private theorem circle_rejected : ¬ circleArena.Law zero := by
  intro h
  let E : HermitianSpace 1 →ₗ[ℝ] HermitianSpace 1 := (2 : ℝ) • LinearMap.id
  let one : HermitianSpace 1 := ⟨1, Matrix.isHermitian_one⟩
  have hiso := ((h E).2.1 2 (by norm_num) (by norm_num)).1 (fun ρ _ _ => by
    change CircleLaw E 0 ρ
    simp [CircleLaw, mix]) one
  have hr : (reflection E one).1 = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    change (2 : ℝ) • ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) - 1 = _
    module
  have h1 : one.1 = 1 := rfl
  simp only [hsSq, hr, h1] at hiso
  norm_num [Matrix.trace_smul] at hiso

def circleFamily : Registration circleArena
    (type_of% @circle_law_iff_reflection_isometry) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@circle_law_iff_reflection_isometry, zero, circle_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ circle_rejected
  dependence := depends

def circleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circle_law_iff_reflection_isometry) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuantumChannels.CircleLawIsometry.circle_law_iff_reflection_isometry.__information_unit
  realizationName := `Reg.D5.S3.QuantumChannels.CircleLawIsometry.circleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨circleArena⟩
  objectArena := .source ⟨circleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source circleArena ⟨circleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ η => η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.CircleLawIsometry
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuantumChannels.CircleLawIsometry
