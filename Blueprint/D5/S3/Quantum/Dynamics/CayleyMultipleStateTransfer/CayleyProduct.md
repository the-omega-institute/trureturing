# Cartesian products of oriented Cayley walks

## Abstract

Two factor exponentials with row shifts of orders two and three give 30 ordered transfers on one six-element orbit.

**Theorem 1.1 (Product transfer with two factor shifts).**

$$U(\tau)=M_{g}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct.six_vertex_mst` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

Let Q and D be finite groups with decidable equality, with Q nonabelian. Let S ⊆ Q and T ⊆ D each be disjoint from its inverse and generate its group. Write A_S and A_T for their skew adjacencies in the paper’s convention. For any positive real τ, suppose exp(τA_S) = M_q and exp(τA_T) = M_d with q of order two and d of order three. The row shift M_h has its unit at (x,xh).

Put C = (S × {1}) ∪ ({1} × T), g = (q,d), and U(t) = exp(tA), where A is the skew adjacency for arcs x → xh with h ∈ C. The product group is nonabelian, C is inverse-disjoint, and the undirected support is connected. The element g has order six and U(τ) is the displayed row shift. The orbit W = {g⁰,…,g⁵} equals the subgroup of integer powers of g. It has six vertices and 30 ordered distinct pairs.

For every ordered distinct pair u,v ∈ W, some natural n with 0 < n < 6 has nτ > 0, |U(nτ)_(v,u)| = 1 and U(nτ)e_u = e_v, so the column transfer has phase +1.

The two lifted adjacency matrices commute, so their exponential at τ is the Kronecker product of the factor exponentials. The column at x moves to xg⁻¹. For u = gⁱ and v = gʲ take n to be the residue of i−j modulo six.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct.six_vertex_mst`
