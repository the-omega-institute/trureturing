import D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open Filter LeanInformationAudit
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin

namespace Reg.D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin

noncomputable section

namespace OffsetTime

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

private def observe : (r : signature.Role) → (q : signature.Params) → signature.State q → signature.Output r q :=
  fun _ N n => time N n

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ N : ℝ, Tendsto (R.readout () N) atTop atTop

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact not_tendsto_const_atTop (0 : ℝ) (atTop : Filter ℕ) (h 0)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  norm_num [actual, observe, realize, time]

def source : Registration arena (type_of% @time_tendsto) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨time_tendsto, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@time_tendsto) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin.time_tendsto.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin.OffsetTime.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end OffsetTime

end

end Reg.D5.S3.Geometry.Riemannian.SphericalHeightHarmonicBasin
