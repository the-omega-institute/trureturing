import D5.S3.Geometry.Lorentz.SpatialDoubleCurlPolarization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Changing spatial wave number changes the visible double-curl scale. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.GRLinearizedWavesQuadrupole4D
open _root_.SpatialDoubleCurlPolarization
open LeanInformationAudit Matrix
open scoped Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.SpatialDoubleCurlPolarization

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Fin 3 → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => -spatialSq k) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ k : Fin 3 → ℝ,
    let scale := R.readout () () k
    polarizationLaw k scale

private abbrev arena : Arena := ⟨signature, law⟩

private def direction : Fin 3 → ℝ := ![0, 0, 1]

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  let B : SpatialMatrix := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  have hk : direction ≠ 0 := by
    intro h
    have := congrFun h (2 : Fin 3)
    norm_num [direction] at this
  have observed := ((spatial_double_curl_polarization direction B).2 hk).1
  have masked := (((bad direction) B).2 hk).1
  have difference := observed.symm.trans masked
  have at00 := congrArg (fun M : SpatialMatrix => M 0 0) difference
  norm_num [spatialSq, direction, ttProj, transverseProj, B, Matrix.mul_apply,
    Matrix.trace_fin_three, Fin.sum_univ_three] at at00
  change (-1 : ℝ) = 0 at at00
  norm_num at at00

def source : Registration arena (type_of% @spatial_double_curl_polarization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spatial_double_curl_polarization, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, direction, ?_⟩
    change -spatialSq (0 : Fin 3 → ℝ) ≠ -spatialSq direction
    norm_num [spatialSq, direction]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spatial_double_curl_polarization) (Realization signature) Unit Unit where
  unitName := `SpatialDoubleCurlPolarization.spatial_double_curl_polarization.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.SpatialDoubleCurlPolarization.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => -spatialSq k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.SpatialDoubleCurlPolarization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.SpatialDoubleCurlPolarization
