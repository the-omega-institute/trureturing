import D5.S3.Geometry.Lorentz.TransverseSchurSlope
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.TransverseSchurSlope
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.TransverseSchurSlope

noncomputable section

private abbrev Parameters := Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p α₂ => variance p.1 p.2.1 p.2.2 α₂) (fun e => nomatch e)

private def altered : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def slopeLaw (R : Realization signature) : Prop :=
  ∀ (a b d : ℝ → ℝ) (a₁ b₁ d₁ x scale w₁ w₂ α₁ α₂ : ℝ)
    (_ha : HasDerivAt a a₁ x) (_hb : HasDerivAt b b₁ x) (_hd : HasDerivAt d d₁ x)
    (_hden : d x ≠ 0) (_hscale : 0 < scale) (_hw₁ : 0 < w₁) (_hw₂ : 0 < w₂)
    (_hsep : α₁ ≠ α₂)
    (_bound : ∀ τ : ℝ,
      scale * (w₁ * (α₁ - τ) ^ 2 + w₂ * (α₂ - τ) ^ 2) ≤
        a₁ + 2 * b₁ * τ + d₁ * τ ^ 2),
    HasDerivAt (schur a b d) (slope b d a₁ b₁ d₁ x) x ∧
      0 < scale * variance w₁ w₂ α₁ α₂ ∧
      scale * R.readout () ⟨w₁, w₂, α₁⟩ α₂ ≤ slope b d a₁ b₁ d₁ x

private abbrev arena : Arena := ⟨signature, slopeLaw⟩

private theorem altered_fails : ¬ arena.Law altered := by
  intro law
  have ha : HasDerivAt (fun y : ℝ => y * 2) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const 2
  have hb : HasDerivAt (fun y : ℝ => 1 - y * 2) (-2) 0 :=
    ha.const_sub 1
  have hd : HasDerivAt (fun y : ℝ => y * 4 - 2) 4 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const 4).sub_const 2
  have result := law _ _ _ 2 (-2) 4 0 2 1 1 0 1 ha hb hd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro τ
      apply le_of_eq
      ring)
  have lower := result.2.2
  change (2 : ℝ) * 1 ≤ slope (fun y => 1 - y * 2) (fun y => y * 4 - 2) 2 (-2) 4 0 at lower
  norm_num [slope] at lower

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 0⟩, 1, 2, ?_⟩
  change variance 1 1 0 1 ≠ variance 1 1 0 2
  norm_num [variance]

def source : Registration arena (type_of% sharp_schur_slope) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_schur_slope, altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    sharp_schur_slope (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TransverseSchurSlope.sharp_schur_slope.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TransverseSchurSlope.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p α₂ => variance p.1 p.2.1 p.2.2 α₂)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TransverseSchurSlope
    definition := none
    coordinates := #[8, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.TransverseSchurSlope
