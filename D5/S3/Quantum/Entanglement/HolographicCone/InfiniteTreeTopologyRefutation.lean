/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.claim; result=D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.result; claim=D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeTopologyRefutation.claim
   digest: Ray 207 has no forest realization and both tree conjectures fail at every party count from six onward. -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.AllNRefutation
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.GenericTripleSplit
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.Primitive
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteGraphRealization

/-! The second open ray and the two parity families of counterexamples. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

/-- Either the published primitive ray has a forest model, or one of the
two tree conjectures holds at some party count at least six. -/
@[expose] public def claim : Prop :=
  HasFiniteForestRealization 6 Ray207.primitive ∨
    ∃ N : ℕ, 6 ≤ N ∧ (TreeTopologyConjecture N ∨ TreeMinCutSubspaceConjecture N)

/-- The ray obstruction and both parity families rule out every alternative. -/
public theorem result : ¬ claim := by
  rintro (hf | ⟨N, hN, ht | hs⟩)
  · exact Ray207.primitive_resolution.2.2 ((finiteForest_iff_finiteTree _).mp hf)
  · exact all_N_ge_6_C3_refutation N hN ht
  · exact all_N_ge_6_C4_refutation N hN hs

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation

-- The utility header records both fully qualified selectors on one line.
set_option linter.style.longLine.maxLineLength 320
