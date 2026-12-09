import D5.S3.Topology.Antipodal.PairedSphereChains
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ContinuousMap RealInnerProductSpace

namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains

open _root_.PairedSphereChains (UnitSphere even_tangent_three_sphere_has_zero)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

noncomputable section

private abbrev Ambient := EuclideanSpace ℝ (Fin 4)
private abbrev Sphere := UnitSphere Ambient
private abbrev Field := C(Sphere, Ambient)

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Field (fun _ => Sphere) (fun _ => Ambient)

private def actual : Realization signature :=
  realize signature (fun _ f x => f x) (fun e => nomatch e)

private def northVector : Ambient := EuclideanSpace.basisFun (Fin 4) ℝ 0

private theorem northVector_norm : ‖northVector‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one 0

private def north : Sphere :=
  ⟨northVector, mem_sphere_zero_iff_norm.mpr northVector_norm⟩

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => northVector) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ f : Field, (∀ x, f (-x) = f x) →
    (∀ x : Sphere, ⟪f x, (x : Ambient)⟫ = 0) →
    ∃ x : Sphere, R.readout () f x = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let zeroField : Field := ContinuousMap.const _ 0
  obtain ⟨x, hx⟩ := h zeroField (by intro; rfl) (by intro; simp [zeroField])
  change northVector = 0 at hx
  have := congrArg norm hx
  simp [northVector_norm] at this

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let inclusion : Field := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨inclusion, north, -north, ?_⟩
  change northVector ≠ -northVector
  intro h
  have hzero : northVector = 0 := by
    have hadd := congrArg (fun y : Ambient => y + northVector) h
    have hs : (2 : ℝ) • northVector = 0 := by
      simpa only [two_smul, neg_add_cancel] using hadd
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have hn := congrArg norm hzero
  simp [northVector_norm] at hn

def source : Registration arena (type_of% @even_tangent_three_sphere_has_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨even_tangent_three_sphere_has_zero, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@even_tangent_three_sphere_has_zero) (Realization signature) Unit Unit where
  unitName := `PairedSphereChains.even_tangent_three_sphere_has_zero.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f x => f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Topology.Antipodal.PairedSphereChains
