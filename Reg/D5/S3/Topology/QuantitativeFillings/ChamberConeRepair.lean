import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuantitativeFillings.ChamberConeRepair

/-! The dependent audit retains arbitrary actual complexes and arbitrary coefficient groups. -/

set_option Elab.async false

namespace Reg.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair

open _root_.D5.S3.Topology.QuantitativeFillings
open _root_.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
open _root_.D5.S3.Topology.BarycentricGraphDistance (Vertex oneSkeleton)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Quiver
open scoped BigOperators

noncomputable section
local instance classicalEq (α : Type*) : DecidableEq α := Classical.decEq α
local instance classicalProp (p : Prop) : Decidable p := Classical.propDecidable p

structure Inputs.{u,v,w} where
  V : Type u
  K : PreAbstractSimplicialComplex V
  Γ : Type w
  group : Group Γ
  action : @MulAction Γ (Vertex K) group.toMonoid
  vertices : Fintype (Vertex K)
  finiteGroup : Finite Γ
  d : ℕ
  dimension : 2 ≤ d
  symmetry : @SimplicialAction V K Γ group action
  pure : Pure K d
  chambers : Nonempty (Faces K (d + 1))
  transitive : ∀ c c' : Faces K (d + 1), ∃ a : Γ, symmetry.onFaces a (d + 1) c = c'
  R : ℕ
  cone : Cone K R
  H : Type v
  coefficients : Group H

attribute [instance] Inputs.group Inputs.action Inputs.vertices Inputs.finiteGroup
  Inputs.chambers Inputs.coefficients

def signature.{u,v,w} : DependentFamily.Signature where
  Params := Inputs.{u,v,w}
  State := fun P => @EdgeLabeling P.V P.K P.H P.coefficients
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual.{u,v,w} : DependentFamily.Realization signature.{u,v,w} :=
  DependentFamily.realize signature (fun _ P g =>
    letI := P.vertices
    letI := P.coefficients
    defect P.d g.extend) (fun a => nomatch a)

def arena.{u,v,w} : DependentFamily.Arena where
  signature := signature.{u,v,w}
  Law := fun r => ∀ P,
    letI := P.vertices
    letI := P.coefficients
    ∀ g, ∃ φ : Vertex P.K → P.H,
      error P.d g.extend φ ≤ ((P.d + 1).choose 3 : ℚ) * P.R * r.readout () P g

def sourceScope.{u,v,w} : Prop :=
  type_of% (@_root_.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair.exists_weighted_common_potential.{u,v,w})

theorem bridge.{u,v,w} : sourceScope.{u,v,w} ↔ arena.{u,v,w}.Law actual := by
  constructor
  · intro h P g
    exact @h P.V P.K P.Γ P.group P.action P.vertices P.finiteGroup P.d P.dimension
      P.symmetry P.pure P.chambers P.transitive P.R P.cone P.H P.coefficients g
  · intro h V K Γ group action vertices finiteGroup d hd symmetry pure chambers transitive R C H groupH g
    exact h ⟨V,K,Γ,group,action,vertices,finiteGroup,d,hd,symmetry,pure,chambers,
      transitive,R,C,H,groupH⟩ g


#print axioms bridge

end
end Reg.D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
