import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange

/-! Exact source-family bridge for the Banach actual-image classifier.
The variation, sensitivity, observational dependence and raw source selection
needed for a validated registration remain unfinished. -/

noncomputable section
namespace Reg.D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange
open Set
open _root_.D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
universe u v w

structure Inputs where
  G : Type u
  X : Type v
  V : Type w
  group : Group G
  topology : TopologicalSpace X
  compact : @CompactSpace X topology
  hausdorff : @T2Space X topology
  normed : NormedAddCommGroup V
  scalar : letI := normed; NormedSpace ℝ V
  complete : letI := normed; CompleteSpace V
  α : letI := group; letI := topology; G →* Homeomorph X X
  countable : letI := group; letI := topology; Countable α.range

attribute [instance] Inputs.group Inputs.topology Inputs.compact Inputs.hausdorff
  Inputs.normed Inputs.scalar Inputs.complete Inputs.countable

abbrev signature : Signature where
  Params := Inputs.{u,v,w}
  State P := C(P.X, P.V)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ P := P.G → C(P.X, P.V)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ P f => coboundary P.α f) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ P : Inputs.{u,v,w},
    IsClosed (Set.range (R.readout () P)) ↔
      Subsingleton P.V ∨ ∃ J : Subgroup P.α.range, Finite J ∧
        ∀ g : P.G, ∀ x : P.X, ∃ j : J, P.α g x = j.val.val x

abbrev sourceScope := type_of% (@closed_range_coboundary_iff.{u,v,w})

theorem source_bridge : sourceScope.{u,v,w} ↔ arena.{u,v,w}.Law actual := by
  constructor
  · intro h P
    exact @h P.G P.X P.V P.group P.topology P.compact P.hausdorff
      P.normed P.scalar P.complete P.α P.countable
  · intro h G X V group topology compact hausdorff normed scalar complete α countable
    exact h ⟨G, X, V, group, topology, compact, hausdorff, normed, scalar, complete, α, countable⟩

theorem actual_positive : arena.{u,v,w}.Law actual :=
  source_bridge.mp (@closed_range_coboundary_iff.{u,v,w})

end Reg.D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange
