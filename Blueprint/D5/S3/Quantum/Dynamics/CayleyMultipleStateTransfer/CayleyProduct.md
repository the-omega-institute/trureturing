# Cartesian products of oriented Cayley walks

## Abstract

Two factor exponentials with row shifts of orders two and three give 30 ordered transfers on one six-element orbit.

**Theorem 1.1 (Product transfer with two factor shifts).**

$$U(t)=M_{(q,d)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct.six_vertex_mst` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

Take a generating oriented connection set in each finite group and assume the first group is nonabelian. The union of the two axes in the product is oriented and generates the whole product. The actual signed adjacency consists of the two lifted factor adjacencies. They commute, so the product exponential at a common positive time t is the Kronecker product of their exponentials.

If those factor exponentials are the row shifts for q of order two and d of order three, their product shift has order six. The column at x moves to x(q,d)⁻¹. For distinct powers indexed by i and j choose n = (i−j) mod 6 in {1,2,3,4,5}. At time nt the source column is sent to the target column with phase +1, for each of the 30 ordered pairs.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct.six_vertex_mst`
