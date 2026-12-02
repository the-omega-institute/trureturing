# Exact pullback of a finite column lattice

## Abstract

Exact pullback of a finite column lattice

**Theorem 1.1 (Exact image and determinant of the pullback).**

$$\begin{aligned}\forall O:ValuationDomain,n,k:FiniteType,\\\forall F:\operatorname{Mat}(O,n,k),Q:\operatorname{Mat}(O,n,n),\operatorname{det}(Q)\neq 0\implies\\\exists s:\operatorname{Embedding}(n,\operatorname{Sum}(k,n)),W:\operatorname{Mat}(O,n,\operatorname{Sum}(k,n)),P:\operatorname{Mat}(O,k,k),H:\operatorname{Mat}(O,n,n),\\H=\operatorname{minor}([F|Q],s)\land \operatorname{det}(H)\neq 0\land [F|Q]=HW\\\land \operatorname{im}(P)=\{x\in O^{k}\mid \exists y\in O^{n},Fx=Qy\}\\\land \exists u\in O^{\times},\operatorname{det}(Q)=u\operatorname{det}(P)\operatorname{det}(H)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Core/FiniteColumnPullback.exists_finite_column_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected full minor uses the columns in the order given by the embedding. Its columns generate the concatenation over the valuation domain. Moving those columns to the end exposes a lower block that a unitriangular shear eliminates. The determinant of the resulting block triangular matrix gives the identity up to the sign of the column permutation. Applying the inverse shear to a lift of a vector in the pullback gives zero in the last block by injectivity of the selected minor. Conversely, a vector supported in the first block maps to the pullback because the lower-left block vanishes.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Core/FiniteColumnPullback.exists_finite_column_pullback`
- Dependency: [D5/S3/Zeros/GRH/New/Core/CappedMinorWitness](CappedMinorWitness.md)
