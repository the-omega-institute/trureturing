import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.VectorSpaces.OpenMapping

/-!
# Full source scopes and open-image observations

These are partial audit components. The source telescopes and the open-image
laws are equivalent by the definition of IsOpenMap. The actual observations
are applications of the enrolled dependent-family transport. They do not
constitute four-slot registrations: a raw source selection through the
definition IsOpenMap and the whole-family variation, sensitivity and actual
observational-dependence evidence are not supplied.
-/

namespace Reg.D5.S3.Topology.VectorSpaces.OpenMapping

open Set Filter Topology
open _root_.D5.S3.Topology.VectorSpaces.OpenMapping
open _root_.D5.S3.ConceptDynamics.InformationEscape

universe u v w

structure LiftingInputs where
  G : Type v
  H : Type w
  [groupG : AddCommGroup G]
  [uniformG : UniformSpace G]
  [uniformAddG : IsUniformAddGroup G]
  [completeG : CompleteSpace G]
  [countableG : FirstCountableTopology G]
  [groupH : AddCommGroup H]
  [topH : TopologicalSpace H]
  [topAddH : IsTopologicalAddGroup H]
  [countableH : FirstCountableTopology H]
  [hausdorffH : T2Space H]
  f : G →+ H
  continuous : Continuous f
  closure_images : ∀ U ∈ 𝓝 (0 : G), closure (f '' U) ∈ 𝓝 (0 : H)

attribute [instance] LiftingInputs.groupG LiftingInputs.uniformG LiftingInputs.uniformAddG
  LiftingInputs.completeG LiftingInputs.countableG LiftingInputs.groupH LiftingInputs.topH
  LiftingInputs.topAddH LiftingInputs.countableH LiftingInputs.hausdorffH

def liftingSignature : DependentFamily.Signature where
  Params := LiftingInputs.{v,w}
  State p := Set p.G
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def liftingActual : DependentFamily.Realization liftingSignature.{v,w} :=
  DependentFamily.realize liftingSignature
    (fun _ p U => IsOpen (p.f '' U)) (fun e => nomatch e)

def liftingArena : DependentFamily.Arena where
  signature := liftingSignature.{v,w}
  Law r := ∀ p U, IsOpen U → r.readout () p U

abbrev liftingScope := type_of% (@is_open_map_of_closure_image_mem_nhds_zero.{v,w})

theorem lifting_bridge : liftingScope.{v,w} ↔ liftingArena.{v,w}.Law liftingActual := by
  constructor
  · intro h p U hU
    exact h p.f p.continuous p.closure_images U hU
  · intro h G H _ _ _ _ _ _ _ _ _ _ f hf hc U hU
    exact h { G := G, H := H, f := f, continuous := hf, closure_images := hc } U hU

theorem lifting_actual_positive : liftingArena.{v,w}.Law liftingActual :=
  lifting_bridge.mp (@is_open_map_of_closure_image_mem_nhds_zero.{v,w})

structure LinearInputs where
  k : Type u
  G : Type v
  H : Type w
  [field : NontriviallyNormedField k]
  [groupG : AddCommGroup G]
  [moduleG : Module k G]
  [uniformG : UniformSpace G]
  [uniformAddG : IsUniformAddGroup G]
  [completeG : CompleteSpace G]
  [countableG : FirstCountableTopology G]
  [smulG : ContinuousSMul k G]
  [groupH : AddCommGroup H]
  [moduleH : Module k H]
  [topH : TopologicalSpace H]
  [topAddH : IsTopologicalAddGroup H]
  [countableH : FirstCountableTopology H]
  [hausdorffH : T2Space H]
  [smulH : ContinuousSMul k H]
  f : G →L[k] H
  nonmeagre : ¬ IsMeagre (range f)

attribute [instance] LinearInputs.field LinearInputs.groupG LinearInputs.moduleG
  LinearInputs.uniformG LinearInputs.uniformAddG LinearInputs.completeG LinearInputs.countableG
  LinearInputs.smulG LinearInputs.groupH LinearInputs.moduleH LinearInputs.topH
  LinearInputs.topAddH LinearInputs.countableH LinearInputs.hausdorffH LinearInputs.smulH

def linearSignature : DependentFamily.Signature where
  Params := LinearInputs.{u,v,w}
  State p := Set p.G
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def linearActual : DependentFamily.Realization linearSignature.{u,v,w} :=
  DependentFamily.realize linearSignature
    (fun _ p U => IsOpen (p.f '' U)) (fun e => nomatch e)

def linearArena : DependentFamily.Arena where
  signature := linearSignature.{u,v,w}
  Law r := ∀ p U, IsOpen U → r.readout () p U

abbrev linearScope := type_of% (@is_open_map_of_not_is_meagre_range.{u,v,w})

theorem linear_bridge : linearScope.{u,v,w} ↔ linearArena.{u,v,w}.Law linearActual := by
  constructor
  · intro h p U hU
    exact h p.f p.nonmeagre U hU
  · intro h k G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf U hU
    exact h { k := k, G := G, H := H, f := f, nonmeagre := hf } U hU

theorem linear_actual_positive : linearArena.{u,v,w}.Law linearActual :=
  linear_bridge.mp (@is_open_map_of_not_is_meagre_range.{u,v,w})

end Reg.D5.S3.Topology.VectorSpaces.OpenMapping
