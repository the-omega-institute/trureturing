/- GID: D5/S3/Quantum/Foundation/FiniteStateChannelReindex
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/FiniteStateChannelReindex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite quantum channels for change of computational index. -/

import D5.S3.Quantum.Foundation.FiniteStateChannel

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Foundation.FiniteStateChannel.QuantumChannel

open scoped CStarAlgebra ComplexOrder MatrixOrder

/-- Relabel the input matrix along an equivalence of the finite indices. -/
def reindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) : QuantumChannel I J where
  toCompletelyPositiveMap :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (CStarMatrix.reindexₐ ℂ ℂ e)
  trace_preserving X := by
    change (∑ j : J, X (e.symm j) (e.symm j)) = ∑ i : I, X i i
    exact e.symm.sum_comp (fun i => X i i)

end D5.S3.Quantum.Foundation.FiniteStateChannel.QuantumChannel
