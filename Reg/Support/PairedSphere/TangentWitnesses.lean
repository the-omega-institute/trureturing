import D5.S3.Topology.Antipodal.PairedSphereChains
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ContinuousMap RealInnerProductSpace

namespace Reg.Support.PairedSphere.TangentWitnesses

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.PairedSphereChains (UnitSphere)

noncomputable section

private abbrev Ambient := EuclideanSpace ℝ (Fin 4)
private abbrev Sphere := UnitSphere Ambient
private abbrev Field := C(Sphere, Ambient)

abbrev signature : Signature :=
  UniverseSingleReadout.signature Field (fun _ => Sphere) (fun _ => Ambient)

def actual : Realization signature :=
  realize signature (fun _ f x => f x) (fun e => nomatch e)

private def northVector : Ambient := EuclideanSpace.basisFun (Fin 4) ℝ 0

private theorem northVector_norm : ‖northVector‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one 0

private def north : Sphere :=
  ⟨northVector, mem_sphere_zero_iff_norm.mpr northVector_norm⟩

def rejected : Realization signature :=
  realize signature (fun _ _ _ => northVector) (fun e => nomatch e)

def law (R : Realization signature) : Prop := ∀ f : Field, (∀ x, f (-x) = f x) →
    (∀ x : Sphere, ⟪f x, (x : Ambient)⟫ = 0) →
    ∃ x : Sphere, R.readout () f x = 0

theorem rejected_law : ¬ law rejected := by
  intro h
  let zeroField : Field := ContinuousMap.const _ 0
  obtain ⟨x, hx⟩ := h zeroField (by intro; rfl) (by intro; simp [zeroField])
  change northVector = 0 at hx
  have := congrArg norm hx
  simp [northVector_norm] at this

theorem dependence : ObservationalDependence signature actual := by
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

end
end Reg.Support.PairedSphere.TangentWitnesses
