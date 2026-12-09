import D5.S3.Topology.Antipodal.PairedSphereChains
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.PairedSphereAdditiveWitnesses
import Reg.Support.PairedSphereExtensionWitnesses
import Reg.Support.PairedSphereChainsInducedWitnesses
import Reg.Support.PairedSphereMapChainWitnesses
import Reg.Support.PairedSpherePointWitnesses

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


namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditivePush

open _root_.PairedSphereChains (Chain pointChain coeff chains boundary prev push push_id push_add cycleClass)
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Metric Module
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open _root_.Reg.Support.PairedSphereAdditiveWitnesses

noncomputable section

private abbrev signature : Signature := Push.signature
private def actual : Realization signature := Push.actual
private def rejected : Realization signature := Push.rejected

abbrev arena : Arena where
  signature := signature
  Law := Push.arena.Law

def source : Registration arena (type_of% @push_add) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@push_add, rejected, Push.rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected Push.rejected_law
  dependence := Push.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@push_add) (Realization signature) Unit Unit where
  unitName := `PairedSphereChains.push_add.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditivePush.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q z => push q.2.2.1 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditivePush

namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditiveBoundary

open _root_.PairedSphereChains (Chain coeff chains boundary prev boundary_add double_zero)
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Metric Module
open scoped Simplicial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open _root_.Reg.Support.PairedSphereAdditiveWitnesses

noncomputable section

private abbrev signature : Signature := Boundary.signature
private def actual : Realization signature := Boundary.actual
private def rejected : Realization signature := Boundary.rejected

abbrev arena : Arena where
  signature := signature
  Law := Boundary.arena.Law

def source : Registration arena (type_of% @boundary_add) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@boundary_add, rejected, Boundary.rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected Boundary.rejected_law
  dependence := Boundary.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boundary_add) (Realization signature) Unit Unit where
  unitName := `PairedSphereChains.boundary_add.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditiveBoundary.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => boundary z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditiveBoundary

namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditiveClass

open _root_.PairedSphereChains (Chain coeff chains boundary prev pointChain class_add cycleClass boundary_add)
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Metric Module
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open _root_.Reg.Support.PairedSphereAdditiveWitnesses

noncomputable section

private abbrev signature : Signature := Class.signature
private def actual : Realization signature := Class.actual
private def rejected : Realization signature := Class.rejected

abbrev arena : Arena where
  signature := signature
  Law := Class.arena.Law

def source : Registration arena (type_of% @class_add) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@class_add, rejected, Class.rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected Class.rejected_law
  dependence := Class.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@class_add) (Realization signature) Unit Unit where
  unitName := `PairedSphereChains.class_add.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditiveClass.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a b => a + b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AdditiveClass

namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains

open _root_.PairedSphereChains (UnitSphere even_tangent_three_sphere_has_zero)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

noncomputable section

section

open _root_.Reg.Support.PairedSphereExtensionWitnesses

namespace AntipodeInvolutive

open CategoryTheory
open _root_.PairedSphereChains (antipode antipode_involutive)

abbrev arena : Arena where
  signature := Antipode.signature
  Law := Antipode.law

def source : Registration arena (type_of% @antipode_involutive) where
  actual := Antipode.actual
  bridge := Iff.rfl
  variation := ⟨antipode_involutive, Antipode.rejected, Antipode.rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law Antipode.actual Antipode.rejected Antipode.rejected_law
  dependence := Antipode.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@antipode_involutive) (Realization Antipode.signature) Unit Unit where
  unitName := `PairedSphereChains.antipode_involutive.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.AntipodeInvolutive.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Antipode.signature (fun _ p g =>
    letI := p.2
    antipode p.1 ≫ g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AntipodeInvolutive

namespace LowerPush

open _root_.PairedSphereChains (push)
open _root_.HopfStiefelChains (lower lower_push)

abbrev arena : Arena where
  signature := IntervalBoundary.signature
  Law := IntervalBoundary.law

def source : Registration arena (type_of% @lower_push) where
  actual := IntervalBoundary.actual
  bridge := Iff.rfl
  variation := ⟨@lower_push, IntervalBoundary.rejected, IntervalBoundary.rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law
    IntervalBoundary.actual IntervalBoundary.rejected IntervalBoundary.rejected_law
  dependence := IntervalBoundary.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lower_push) (Realization IntervalBoundary.signature) Unit Unit where
  unitName := `HopfStiefelChains.lower_push.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.LowerPush.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize IntervalBoundary.signature
    (fun _ p z => lower p.2.2.2 (push p.2.2.1 z)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowerPush

namespace EquatorEmbeddingFlip

open CategoryTheory
open _root_.HopfStiefelChains (equatorEmbedding equator_embedding_flip)

abbrev arena : Arena where
  signature := EquatorFlip.signature
  Law := EquatorFlip.law

def source : Registration arena (type_of% @equator_embedding_flip) where
  actual := EquatorFlip.actual
  bridge := Iff.rfl
  variation := ⟨@equator_embedding_flip, EquatorFlip.rejected, EquatorFlip.rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law
    EquatorFlip.actual EquatorFlip.rejected EquatorFlip.rejected_law
  dependence := EquatorFlip.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equator_embedding_flip) (Realization EquatorFlip.signature) Unit Unit where
  unitName := `HopfStiefelChains.equator_embedding_flip.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.EquatorEmbeddingFlip.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EquatorFlip.signature (fun _ p f =>
    letI := p.2.1
    letI := p.2.2.1
    equatorEmbedding p.2.2.2 ≫ f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EquatorEmbeddingFlip

namespace SphereExtendPaired

open _root_.HopfStiefelChains (lower sphere_extend_paired)

abbrev arena : Arena where
  signature := PairedExtension.signature
  Law := PairedExtension.law

def source : Registration arena (type_of% @sphere_extend_paired) where
  actual := PairedExtension.actual
  bridge := Iff.rfl
  variation := ⟨@sphere_extend_paired, PairedExtension.rejected, PairedExtension.rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law
    PairedExtension.actual PairedExtension.rejected PairedExtension.rejected_law
  dependence := PairedExtension.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sphere_extend_paired) (Realization PairedExtension.signature) Unit Unit where
  unitName := `HopfStiefelChains.sphere_extend_paired.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.SphereExtendPaired.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PairedExtension.signature (fun _ p u => lower p.2.2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SphereExtendPaired

end

end
end Reg.D5.S3.Topology.Antipodal.PairedSphereChains

namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains

open CategoryTheory HomologicalComplex AlgebraicTopology Metric Module CategoryTheory.Limits
open _root_.PairedSphereChains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

noncomputable section

namespace PushClass

open _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PushClass renaming
  actual → inducedActual, rejected → inducedRejected,
  rejects_zero → rejectsZero, dependence → inducedDependence

abbrev arena : Arena where
  signature := _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PushClass.signature
  Law := _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PushClass.law

def source : Registration arena (type_of% @push_class) where
  actual := inducedActual
  bridge := Iff.rfl
  variation := ⟨@push_class, inducedRejected, rejectsZero⟩
  sensitivity := UniverseSingleReadout.sensitivity
    arena.Law inducedActual inducedRejected rejectsZero
  dependence := inducedDependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@push_class) (Realization arena.signature) Unit Unit where
  unitName := `PairedSphereChains.push_class.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PushClass.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arena.signature (fun _ ⟨_, _, n, f⟩ c =>
    c ≫ homologyMap (chains.map f) n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PushClass

namespace PairFixed

open _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PairFixed renaming
  actual → inducedActual, rejected → inducedRejected,
  rejects_zero → rejectsZero, dependence → inducedDependence

abbrev arena : Arena where
  signature := _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PairFixed.signature
  Law := _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PairFixed.law

def source : Registration arena (type_of% @pair_fixed) where
  actual := inducedActual
  bridge := Iff.rfl
  variation := ⟨@pair_fixed, inducedRejected, rejectsZero⟩
  sensitivity := UniverseSingleReadout.sensitivity
    arena.Law inducedActual inducedRejected rejectsZero
  dependence := inducedDependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_fixed) (Realization arena.signature) Unit Unit where
  unitName := `PairedSphereChains.pair_fixed.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PairFixed.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arena.signature (fun _ ⟨_, a, _⟩ z => push a z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairFixed

namespace PairMap

open _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PairMap renaming
  actual → inducedActual, rejected → inducedRejected,
  rejects_zero → rejectsZero, dependence → inducedDependence

abbrev arena : Arena where
  signature := _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PairMap.signature
  Law := _root_.Reg.Support.PairedSphereChainsInducedWitnesses.PairMap.law

def source : Registration arena (type_of% @pair_map) where
  actual := inducedActual
  bridge := Iff.rfl
  variation := ⟨@pair_map, inducedRejected, rejectsZero⟩
  sensitivity := UniverseSingleReadout.sensitivity
    arena.Law inducedActual inducedRejected rejectsZero
  dependence := inducedDependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_map) (Realization arena.signature) Unit Unit where
  unitName := `PairedSphereChains.pair_map.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PairMap.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arena.signature (fun _ ⟨_, _, f, _⟩ z => push f z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairMap

end

end Reg.D5.S3.Topology.Antipodal.PairedSphereChains

namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains

open CategoryTheory
open _root_.PairedSphereChains (double_zero push push_id boundary push_bound)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

noncomputable section

namespace DoubleZero

open _root_.Reg.Support.PairedSphereMapChainWitnesses.DoubleZero
  renaming signature → witnessSignature, actual → witnessActual, rejected → witnessRejected,
    law → witnessLaw, rejects_zero → witnessRejectsZero, dependence → witnessDependence

universe u

abbrev arena : Arena where
  signature := witnessSignature.{u}
  Law := witnessLaw.{u}

def source : Registration arena.{u} (type_of% @double_zero.{u}) where
  actual := witnessActual.{u}
  bridge := Iff.rfl
  variation := ⟨@double_zero.{u}, witnessRejected.{u}, witnessRejectsZero.{u}⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.{u}.Law witnessActual.{u} witnessRejected.{u} witnessRejectsZero.{u}
  dependence := witnessDependence.{u}

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@double_zero.{u}) (Realization witnessSignature.{u}) Unit Unit where
  unitName := `PairedSphereChains.double_zero.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.DoubleZero.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature.{u} (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DoubleZero

namespace PushId

open _root_.Reg.Support.PairedSphereMapChainWitnesses.PushId
  renaming signature → witnessSignature, actual → witnessActual, rejected → witnessRejected,
    law → witnessLaw, rejects_zero → witnessRejectsZero, dependence → witnessDependence

abbrev arena : Arena where
  signature := witnessSignature
  Law := witnessLaw

def source : Registration arena (type_of% @push_id) where
  actual := witnessActual
  bridge := Iff.rfl
  variation := ⟨@push_id, witnessRejected, witnessRejectsZero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law witnessActual witnessRejected witnessRejectsZero
  dependence := witnessDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@push_id) (Realization witnessSignature) Unit Unit where
  unitName := `PairedSphereChains.push_id.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PushId.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature (fun _ p z => push (𝟙 p.1) z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PushId

namespace PushBound

open _root_.Reg.Support.PairedSphereMapChainWitnesses.PushBound
  renaming signature → witnessSignature, actual → witnessActual, rejected → witnessRejected,
    law → witnessLaw, rejects_zero → witnessRejectsZero, dependence → witnessDependence

abbrev arena : Arena where
  signature := witnessSignature
  Law := witnessLaw

def source : Registration arena (type_of% @push_bound) where
  actual := witnessActual
  bridge := Iff.rfl
  variation := ⟨@push_bound, witnessRejected, witnessRejectsZero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law witnessActual witnessRejected witnessRejectsZero
  dependence := witnessDependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@push_bound) (Realization witnessSignature) Unit Unit where
  unitName := `PairedSphereChains.push_bound.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PushBound.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize witnessSignature (fun _ p z => boundary (push p.2.2.1 z)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PushBound

end
end Reg.D5.S3.Topology.Antipodal.PairedSphereChains

namespace Reg.D5.S3.Topology.Antipodal.PairedSphereChains

open _root_.PairedSphereChains (UnitSphere even_tangent_three_sphere_has_zero)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

noncomputable section

end

open CategoryTheory
open _root_.Reg.Support.PairedSpherePointWitnesses
open _root_.PairedSphereChains (chains pointChain
  pointChain_push point_pair_nonzero point_pair_augmentation_zero)

noncomputable section

namespace PointChainPush

abbrev arena : Arena where
  signature := PointChainPush.signature
  Law := PointChainPush.law

def source : Registration arena (type_of% @pointChain_push) where
  actual := PointChainPush.actual
  bridge := Iff.rfl
  variation := ⟨@pointChain_push, PointChainPush.rejected, PointChainPush.rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law
    PointChainPush.actual PointChainPush.rejected PointChainPush.rejects
  dependence := PointChainPush.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pointChain_push) (Realization arena.signature) Unit Unit where
  unitName := `PairedSphereChains.pointChain_push.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PointChainPush.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arena.signature (fun _ p x => pointChain (p.2.2 x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PointChainPush

namespace PointPairNonzero

abbrev arena : Arena where
  signature := PointPairNonzero.signature
  Law := PointPairNonzero.law

def source : Registration arena (type_of% @point_pair_nonzero) where
  actual := PointPairNonzero.actual
  bridge := Iff.rfl
  variation := ⟨@point_pair_nonzero, PointPairNonzero.rejected, PointPairNonzero.rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law
    PointPairNonzero.actual PointPairNonzero.rejected PointPairNonzero.rejects
  dependence := PointPairNonzero.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@point_pair_nonzero) (Realization arena.signature) Unit Unit where
  unitName := `PairedSphereChains.point_pair_nonzero.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PointPairNonzero.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arena.signature (fun _ p x => pointChain x + pointChain x ≫ (chains.map p.2).f 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PointPairNonzero

namespace PointPairAugmentationZero

abbrev arena : Arena where
  signature := PointPairAugmentationZero.signature
  Law := PointPairAugmentationZero.law

def source : Registration arena (type_of% @point_pair_augmentation_zero) where
  actual := PointPairAugmentationZero.actual
  bridge := Iff.rfl
  variation := ⟨@point_pair_augmentation_zero, PointPairAugmentationZero.rejected, PointPairAugmentationZero.rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law
    PointPairAugmentationZero.actual PointPairAugmentationZero.rejected PointPairAugmentationZero.rejects
  dependence := PointPairAugmentationZero.dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@point_pair_augmentation_zero) (Realization arena.signature) Unit Unit where
  unitName := `PairedSphereChains.point_pair_augmentation_zero.audit
  realizationName := `Reg.D5.S3.Topology.Antipodal.PairedSphereChains.PointPairAugmentationZero.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arena.signature (fun _ _ x => pointChain x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Antipodal.PairedSphereChains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PointPairAugmentationZero

end
end Reg.D5.S3.Topology.Antipodal.PairedSphereChains
