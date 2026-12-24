# Transfer counts for arbitrary capacity words

## Abstract

The ordered product counts path dilates and its trace counts labeled cycle dilates.

**Definition 1.1 (Capacity-indexed transfer).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.heightTransfer`

*Formalization.* `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.heightTransfer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

Index rows and columns by the common bounded heights. The entry at row r and column s is the stars-and-bars weight of height s when r+s is within the integer threshold, and zero otherwise. The initial vector is the multiplicity of the starting height.

**Theorem 1.2 (Path lattice-point count).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For a path with at least two blocks, multiply the initial row vector by the capacity matrices in edge order and sum the final row entries. A first-height weight and one destination-height weight per edge contribute exactly one weight per block.

**Theorem 1.3 (Labeled cycle lattice-point count).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

For a cycle with at least three blocks, take the trace of the ordered product including the closing edge. The closing edge contributes the weight of the first block, so all block weights occur once.

For the length series, fix a positive block size a, a nonnegative integer dilation q, and one height bound H for all the floored thresholds floor(q b) of the positive capacities b. Use the state set Fin (H + 1) and regard the transition matrices and initial weights as rational. For any matrix B on these states, FiniteTransferSeries.walks_resolvent gives the shifted series whose coefficient at k+1 is u Bᵏ v for row u and column v. Cancel the common factor x from its polynomial identity to obtain the unshifted series with denominator det(I−xB), which has constant coefficient one. The same denominator works for finite sums of these observations, including the trace, which sums observations with matching coordinate rows and columns.

For a fixed-phase period of p>0 thresholds, let M be its ordered product and Pᵣ the product of its first r transitions, with P₀=I. For 0≤r<p, wordProduct_append and the repeated list product give MᵏPᵣ at d=kp+r edges. Apply the resolvent with B=M and right columns Pᵣv. Substitute x=yᵖ and multiply by yʳ. At d=kp+r the coefficient is the initial-weight row times MᵏPᵣ times the all-ones column for paths, or the trace of MᵏPᵣ for labeled cycles. Coefficients outside the residue are zero. Delete degrees below one for paths and three for cycles by subtracting the corresponding truncation polynomial. Both resulting series have common denominator det(I−yᵖM). The cycle closes the fixed-phase prefix, including its tail when r>0.

For a finite labeled alphabet ι with threshold map c, set A to the sum of Tₗ=heightTransfer a H (c l). The baseline private theorem CQReplicaRegroupingSupplier.sum_pow_words in D5/S3/Quantum/Information/MultiEntropy/CQReplicaCoarseGraining.lean uses alphabet type ι with classical decidable equality, the natural square matrix semiring on Fin (H + 1), map l ↦ Tₗ, and exponent d. List.map_ofFn identifies its ordered summand for w : Fin d → ι with wordProduct a H (List.ofFn (c ∘ w)), so Aᵈ sums the products over all labeled words, including distinct letters with equal thresholds.

Cast that identity to rational matrices and apply the resolvent with B=A and x=y. The path observation of Aᵈ sums path counts over all words of d edges. The trace of Aᵈ sums labeled-cycle counts over the same words. Subtract the short-length truncation in each case. The denominator det(I−yA) works for both series and for any finite family of rational row-column observations with a nonnegative length cutoff. Subtracting a truncation polynomial subtracts the denominator times that polynomial from the numerator. These denominators may admit cancellation.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.heightTransfer`
- Dependency: [D5/S1/Recurrence/FiniteTransferSeries](../../../../S1/Recurrence/FiniteTransferSeries.md)
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers](HeightFibers.md)
- Dependency: [D5/S3/Combinatorics/Kozlov/TransferCount](../../Kozlov/TransferCount.md)
