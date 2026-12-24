import D5.S3.Analytic.Asymptotics.SpectralSineRatioEndpoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The common sine denominator is a source observation for the endpoint comparison. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralSineRatioEndpoint
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralSineRatioEndpoint

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ a x => Real.sin (a * x)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ x => if x = 1 then 1 else 1 / 8) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b c k x : ℝ, 0 < a → a < b → b < c → c < Real.pi → 0 < x → x ≤ 1 →
    let denominator := fun y : ℝ => R.readout () a y
    Real.sin (c*x)/denominator x - k*(Real.sin (b*x)/denominator x) ≤
      max (c/a-k*(b/a)) (Real.sin c/denominator 1-k*(Real.sin b/denominator 1))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (Real.pi/6) (Real.pi/3) (Real.pi/2) 0 (1/2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by norm_num) (by norm_num)
  have hratio : (Real.pi / 2) / (Real.pi / 6) = 3 := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [show (Real.pi/2)*(1/2)=Real.pi/4 by ring] at h
  norm_num [erased, realize, hratio, Real.sin_pi_div_four, Real.sin_pi_div_two] at h
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]

def source : Registration arena (type_of% @spectral_sine_ratio_endpoint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_sine_ratio_endpoint, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨Real.pi/2, 0, 1, ?_⟩
    change Real.sin ((Real.pi/2)*0) ≠ Real.sin ((Real.pi/2)*1)
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_sine_ratio_endpoint) (Realization signature) Unit Unit where
  unitName := `SpectralSineRatioEndpoint.spectral_sine_ratio_endpoint.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralSineRatioEndpoint.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a x => Real.sin (a * x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralSineRatioEndpoint
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralSineRatioEndpoint
