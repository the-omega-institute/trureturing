import D5.S3.Geometry.Riemannian.SphericalHeightBasin
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound readout of the strict radial descent inequality. -/

open Real Set LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightBasin

noncomputable section

namespace Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin
namespace RadialDescent

private abbrev signature : Signature.{0,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ η r => radialStep η r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η r : ℝ}, 0 < η → η ≤ 2 → r ∈ Ioo 0 π → R.readout () η r < r

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := h (η := 1) (r := π/2) (by norm_num) (by norm_num)
    ⟨by positivity, by linarith [pi_pos]⟩
  exact (lt_irrefl _) hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change radialStep 0 0 ≠ radialStep 0 1
  norm_num [radialStep, turning]

def source : Registration arena (type_of% @radialStep_lt_self) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radialStep_lt_self, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radialStep_lt_self) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightBasin.radialStep_lt_self.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin.RadialDescent.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ η r => radialStep η r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightBasin
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RadialDescent
end Reg.D5.S3.Geometry.Riemannian.SphericalHeightBasin
