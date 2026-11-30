# The symmetric single-P4 prism trace at central charge 48

## Abstract

The symmetric single-P4 prism trace at central charge 48

**Theorem 1.1 (The triangle trace square sum).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48PrismTransfer.symmetric_prism_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48PrismTransfer.symmetric_prism_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set the (a, b) entry of Aᵢ to Ω(i, b, a), where Ω is cyclic and changes sign under the exchange of its last two indices. For K = Σᵢ Aᵢ ⊗ Aᵢ and each symmetric matrix Sᵤ, the column-major entry (j, i) of K vec(Sᵤ) is −tr(Sᵤ Aᵢ Aⱼ). Rotate both cubic factors, exchange the last two indices in one factor, and use symmetry of Sᵤ to put the reindexed sum in trace order.

The rung Gram Q is the sum of the outer products of the vec(Sᵤ). Since K is symmetric, tr(K² Q) is the sum of the squares of the transferred entries. The column-major reshuffle sends the rung Gram to Σᵤ Sᵤ ⊗ Sᵤ. Expanding K² and taking the trace of each Kronecker product gives the same sum by cyclicity of trace. The calculation holds for finite index types over any commutative ring.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48PrismTransfer.symmetric_prism_transfer`
