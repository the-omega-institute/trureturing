# Six transfer vertices in a connected nonabelian oriented Cayley graph

## Abstract

An unweighted oriented Cayley graph on a 13,824-element nonabelian group has 30 ordered perfect state transfers among six vertices.

**Theorem 1.1 (The six-element transfer orbit).**

$$U(\tau)=M_{g}, \tau=\frac{\pi}{6\sqrt{3}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.six_vertex_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

Use the quaternion quotient Q and the additive factor D, written multiplicatively in G = Q × Multiplicative(D). Take C to be the union of the 27 quaternion and 32 abelian connections embedded along the two axes. The group G is nonabelian, has 13,824 vertices, and C has 59 connections. The connections are inverse-disjoint and the undirected support is connected.

Let A be the paper’s skew adjacency of this graph and put U(t) = exp(tA). For every x,h ∈ G, A_(x,xh) = 1 if and only if h ∈ C. The element g = (z,(0,b)) has order six, and U(τ) is the row shift M_g with its unit at (x,xg). The orbit W = {g⁰,…,g⁵} equals the subgroup of integer powers of g. It has six vertices and 30 ordered distinct pairs.

For every ordered distinct pair u,v ∈ W, some natural n with 0 < n < 6 has nτ > 0, |U(nτ)_(v,u)| = 1 and U(nτ)e_u = e_v, giving phase +1.

The quaternion finite-set sum equals the row-regular group-ring matrix by injectivity. In the additive factor, multiplication by a connection is addition by that same connection, and taking its inverse is negation. This identifies the finite-set signed sum with the paper’s adjacency by transposition and injectivity.

The row shift sends the column at x to xg⁻¹, giving all the transfers by the product theorem.

**Theorem 1.2 (Affirmative answer to Jiang–Liu–Wang §7(ii)).**

$$\begin{aligned}&\exists G \text{finite nonabelian group}, C \subseteq G, W \subseteq G, A \in \mathbb{R}^{G \times G}:\\&\quad(\operatorname{Disjoint}(C,C^{-1}) \land |W|>4\\&\quad\quad\land (\forall x,y \in G, A_{x,y}=\mathbf{1}_{C}(x^{-1}y)-\mathbf{1}_{C}(y^{-1}x))\\&\quad\quad\land (\forall u,v \in W, u\neq v \Rightarrow (\exists t \in \mathbb{R}, (t>0 \land \exp(tA)e_{u}=\pm e_{v}))))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.result` (`✓ std3`). ∎

*Resolves.* `Problems/jiang-liu-wang-2026-nonabelian-cayley-six-transfer` (proved) by `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-liu-wang-2026-nonabelian-cayley-six-transfer","declaration_gid":"D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ming Jiang, Xiaogang Liu, Jing Wang (2026). *Perfect state transfer in oriented abelian Cayley graphs*. DOI: [10.48550/arXiv.2612.14991](https://doi.org/10.48550/arXiv.2612.14991). URL: <https://arxiv.org/abs/2612.14991v1>.

*Commentary.*

There exists a finite nonabelian group G with a connection set C disjoint from its inverse and a vertex subset W of size greater than four. Let A be the actual real skew adjacency of the arcs x → xh for h ∈ C, with +1 at (x,xh), −1 on the reverse and zero elsewhere. For every ordered distinct pair u,v ∈ W there is a real t > 0 with exp(tA)e_u = ±e_v, using the basis columns of equations (1.2) and (1.3).

The exact question appears in arXiv:2612.14991v1, §7(ii), Transfer subsets of larger size. The concrete witness uses six powers of g and supplies phase +1 for each ordered pair.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.result`
- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/Witness.six_vertex_transfer`
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/AbelianWalk](AbelianWalk.md)
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct](CayleyProduct.md)
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk](QuaternionWalk.md)
