# Maximum Anchoring of the Native Charge

## Abstract

The original bounded charge scan computes the maximum-anchored product-orbit bipartition of every matching component.

Use the original P(k), identity matching e(k), walk and charge from the Coulter–Do operator module. Write r = matchingPerm(p) * matchingPerm(e(k)); SameCycle(r,y,c) means that y and c lie in the same full integer-power orbit, including singleton orbits. Component(p,x,y) uses both matching colours. Decide converts a proposition to its Boolean truth value. Labels are 0 through 2k-1, preserving their order from the paper's 1 through 2k.

**Theorem 1.1 (The Component Maximum Fixes Every Native Charge).**

$$\forall k \in Nat,\; \forall p \in \operatorname{P}\left(k\right),\; \forall x \in \operatorname{Fin}\left(2 \cdot k\right),\; \exists c \in \operatorname{Fin}\left(2 \cdot k\right),\; \operatorname{Component}\left(p, x, c\right) \land \left(\left(\forall y \in \operatorname{Fin}\left(2 \cdot k\right),\; \operatorname{Component}\left(p, x, y\right) \Rightarrow \operatorname{val}\left(y\right) \le \operatorname{val}\left(c\right)\right) \land \left(\forall y \in \operatorname{Fin}\left(2 \cdot k\right),\; \operatorname{Component}\left(p, x, y\right) \Rightarrow \operatorname{charge}\left(p, y\right) = \operatorname{Decide}\left(\operatorname{SameCycle}\left(\operatorname{matchingPerm}\left(p\right) \cdot \operatorname{matchingPerm}\left(\operatorname{e}\left(k\right)\right), y, c\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyCharge.charge_maximum_characterization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Coulter, Xavier; Do, Norman (2025). *From Weingarten calculus for real Grassmannians to deformations of monotone Hurwitz numbers and Jucys–Murphy elements*. DOI: [10.48550/arXiv.2506.04002](https://doi.org/10.48550/arXiv.2506.04002). URL: <https://arxiv.org/abs/2506.04002v1>.

*Commentary.*

Choose the largest vertex c of the actual component of x. For any starting vertex y in that component, the bounded native walk reaches c. During the native fold, the retained label is a visited vertex, its Boolean records whether the retained vertex lies in the product orbit of y, and its label bounds every label scanned so far. Completeness forces the final retained label to be c. The retained Boolean is therefore true precisely when y and c are in the same product orbit. In particular the maximum has positive charge. The two-orbit split identifies these two orbits with the two alternating colours even when the two matchings share an edge.

The charge algorithm and its scan bound are unchanged. This theorem concerns the original charge on the output matching, as required by Definition 4.1 and Definition 5.1 of Coulter and Do, arXiv:2506.04002v1. It is a native charge bridge, not a theorem about the refined CJT operators. It does not supply the cut-size multiplicities, coset-type partition, preservation of coset-type sums or the normalized Laplace–Beltrami identity.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyCharge.charge_maximum_characterization`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyWalk](DeformedJucysMurphyWalk.md)
