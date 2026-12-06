# Nine-arc successor permutation exclusion

## Abstract

No successor permutation of the nine active labels satisfies the three site conditions.

**Theorem 1.1 (Exhaustive finite obstruction).**

$$\neg (\exists p \in \operatorname{Perm}\left(\operatorname{Fin}\left(9\right)\right),\; \left(\forall v \in \operatorname{Fin}\left(9\right),\; p\left(v\right) \ne v\right) \land \left(\left(\forall v \in \operatorname{Fin}\left(9\right),\; p\left(p\left(v\right)\right) \ne v\right) \land \left(\left(\forall v \in \operatorname{Fin}\left(9\right),\; 1 \le \left|\operatorname{w}\left(p, v\right)\right| \land \left|\operatorname{w}\left(p, v\right)\right| \le 3\right) \land \left(\left(\forall a \in Int,\; 1 \le a \Rightarrow \left(a \le 3 \Rightarrow \left(\exists v \in \operatorname{Fin}\left(9\right),\; \left|\operatorname{w}\left(p, v\right)\right| = a\right)\right)\right) \land \left(\forall a \in Int,\; 1 \le a \Rightarrow \left(a \le 3 \Rightarrow \operatorname{S}\left(p, a\right) = \operatorname{S}\left(p, -a\right)\right)\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion.noNineArcSuccessor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The nine indices carry labels (4, 5, 6, 7, 8, 9, 12, 13, 14) in order. The weight w(p, v) is the label of the predecessor minus that of the successor of v. The quantity S(p, a) sums the actual labels of vertices with weight a. Labels 10 and 11 are isolated in the graph application.

The search assigns one successor at a time and removes the assigned target from the available list. It rejects fixed points and checks the weight of every newly completed two-arc path. A complete assignment must occupy each magnitude and balance its two signed label sums. Lean proves that every eligible permutation survives the partial checks and verifies each of the nine initial successor cases by kernel reduction.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion.noNineArcSuccessor`
