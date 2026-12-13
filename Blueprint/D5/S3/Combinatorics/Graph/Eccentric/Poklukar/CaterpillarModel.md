# The caterpillar of a tree with only leaves off its spine

## Abstract

The vertices off a diametral path partition into leaf fibers indexed by their unique parent on the path.

**Theorem 1.1 (A graph isomorphism and the exact leaf budget).**

$$\exists m\in \mathbb{N},\exists k\in \operatorname{Counts}(m),m+1=\operatorname{diam}(T)\land G(k)\sim T\land (\forall i\in \operatorname{Fin}(m),k(i)\le c)\land (\exists i\in \operatorname{Fin}(m),k(i)=c)\land \operatorname{total}(k)=n-(m+2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarModel.exists_caterpillar_model` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darja Rupnik Poklukar (2026). *Extremal Trees for Degree-Eccentricity Indices*. DOI: [10.48550/arXiv.2612.16448](https://doi.org/10.48550/arXiv.2612.16448). URL: <https://arxiv.org/abs/2612.16448v1>.

*Commentary.*

Let T be a tree of order n and maximum degree c+2 with a simple path p of length diam(T) whose endpoints are at distance diam(T). Assume every vertex outside p has degree one. Counts(m) is the set of natural vectors on Fin m, G(k) is the caterpillar with internal counts k and empty endpoint fibers, and total(k) sums the entries. Map each spine vertex to its index and enumerate the leaf fiber of each parent. The endpoint fibers are empty. The isomorphism and degree computation give the uniform cap, an attained cap and the total number of leaves.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarModel.exists_caterpillar_model`
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarScore](CaterpillarScore.md)
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer](LeafTransfer.md)
