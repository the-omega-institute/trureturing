import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.Operators.LpCompactCoordinateDecay

noncomputable section

open Filter Topology
open scoped ENNReal lp
open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape

namespace Reg.D5.S3.Topology.Operators.LpCompactCoordinateDecay

universe u v w z

structure Inputs where
  I : Type u
  k : Type v
  scalar : RCLike k
  E : I → Type w
  F : I → Type z
  addE : ∀ i, NormedAddCommGroup (E i)
  modE : ∀ i, @NormedSpace k (E i) scalar.toNormedField (addE i).toSeminormedAddCommGroup
  addF : ∀ i, NormedAddCommGroup (F i)
  modF : ∀ i, @NormedSpace k (F i) scalar.toNormedField (addF i).toSeminormedAddCommGroup
  p : ℝ≥0∞
  lower : Fact (1 ≤ p)

attribute [instance] Inputs.scalar Inputs.addE Inputs.modE Inputs.addF Inputs.modF Inputs.lower

abbrev signature : DependentFamily.Signature where
  Params := Inputs.{u,v,w,z}
  State q := lp q.E q.p →L[q.k] lp q.F q.p
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ q := q.I → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

open Classical in
def actual : DependentFamily.Realization signature.{u,v,w,z} :=
  DependentFamily.realize signature
    (fun _ q K i ↦ ‖(lp.evalCLM q.k q.F q.p i).comp
      (K.comp (lp.singleContinuousLinearMap q.k q.E q.p i))‖)
    (fun a ↦ nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature.{u,v,w,z}
  Law r := ∀ q (K : lp q.E q.p →L[q.k] lp q.F q.p),
    IsCompactOperator K → Tendsto (r.readout () q K) cofinite (𝓝 0)

abbrev sourceScope := type_of% (@_root_.LpCompactCoordinateDecay.tendsto_norm_compression.{u,v,w,z})

theorem bridge : sourceScope.{u,v,w,z} ↔ arena.{u,v,w,z}.Law actual := by
  constructor
  · intro h q K hK
    exact h K hK
  · intro h I k scalar E F addE modE addF modF p lower K hK
    exact h ⟨I, k, scalar, E, F, addE, modE, addF, modF, p, lower⟩ K hK

def family : DependentFamily.Registration arena.{u,v,w,z} sourceScope.{u,v,w,z} := by
  refine { actual := actual, bridge := bridge, variation := ?_, sensitivity := ?_, dependence := ?_ }

end Reg.D5.S3.Topology.Operators.LpCompactCoordinateDecay
