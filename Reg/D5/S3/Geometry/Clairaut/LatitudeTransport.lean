import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Clairaut.LatitudeTransport
import Reg.Support.SingleDependentReadout

open D5.S3.Geometry.Clairaut
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Reg.Support

namespace Reg.D5.S3.Geometry.Clairaut.LatitudeTransport

noncomputable section

abbrev signature := SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def measured : Realization signature :=
  realize signature (fun _ q p => kernel q.1 (warpedRadius q.1) q.2 p) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {b a p : ℝ}, 0 < b → 0 < warpedRadius b a → p^2 < (warpedRadius b a)^2 →
    Real.sin a ≠ 0 → b*Real.cos a ≤ 1 → (warpedRadius b a)^2 < 2*p^2 →
    let m := R.readout () ⟨b,a⟩ p
    Real.cos a * (m*Real.sin a*(1/(warpedRadius b a*Real.cos a)-m^2/(2*b))) / 12 ≠ 0

private theorem radius_at_reference : warpedRadius (3/2) (Real.pi/3) = 1/4 := by
  norm_num [warpedRadius,Real.cos_pi_div_three]

private theorem sine_at_reference_ne_zero : Real.sin (Real.pi/3) ≠ 0 := by
  rw [Real.sin_pi_div_three]
  positivity

private theorem rejects_zero : ¬ arena.Law erased := by
  intro h
  have hRadius := radius_at_reference
  have hPos : 0 < warpedRadius (3/2) (Real.pi/3) := by rw [hRadius]; norm_num
  have hInside : (1/5 : ℝ)^2 < (warpedRadius (3/2) (Real.pi/3))^2 := by rw [hRadius]; norm_num
  have hCap : (3/2 : ℝ)*Real.cos (Real.pi/3) ≤ 1 := by norm_num [Real.cos_pi_div_three]
  have hOblique : (warpedRadius (3/2) (Real.pi/3))^2 < 2*(1/5 : ℝ)^2 := by rw [hRadius]; norm_num
  have hLaw := h (by norm_num : 0 < (3/2 : ℝ)) hPos hInside sine_at_reference_ne_zero hCap hOblique
  simp [erased,realize] at hLaw

private theorem dependence : ObservationalDependence signature measured := by
  intro i
  refine ⟨⟨3/2,Real.pi/3⟩,0,1/5,?_⟩
  change kernel (3/2) (warpedRadius (3/2)) (Real.pi/3) 0 ≠
    kernel (3/2) (warpedRadius (3/2)) (Real.pi/3) (1/5)
  rw [kernel,kernel,radius_at_reference]
  have h : 0 < (1/4 : ℝ)^2-(1/5 : ℝ)^2 := by norm_num
  have hPositive : 0 < (3/2 : ℝ)*(1/5)/((1/4)*Real.sqrt ((1/4)^2-(1/5)^2)) := by positivity
  simp only [mul_zero,zero_div]
  exact hPositive.ne

def coefficientEvidence : Registration arena (type_of% (@warped_round_coefficient_ne_zero)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@warped_round_coefficient_ne_zero, erased, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law measured erased rejects_zero
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@warped_round_coefficient_ne_zero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Clairaut.warped_round_coefficient_ne_zero.audit
  realizationName := `Reg.D5.S3.Geometry.Clairaut.LatitudeTransport.coefficientEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨coefficientEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ q p => kernel q.1 (warpedRadius q.1) q.2 p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Clairaut.LatitudeTransport
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Clairaut.LatitudeTransport
