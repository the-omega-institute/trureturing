# Local face partitions of discrete cube tilings

## Abstract

A finite labeling criterion describes the unindexed windows of a discrete cube tiling. The windows are constant in the shift exactly when the origin set is a lattice coset.

Question 10.1 asks which collections of point partitions occur and how the collection changes with the shift. Work in ℤᵈ with K = {0,1}ᵈ, signed words y in K − K, and actual faces Fᵧ = K ∩ (K − y). The map y ↦ Fᵧ is injective. The block at z+b contains Fᵧ exactly when z+b−y belongs to the origin set T. The unindexed collection is the set of these blocks as b runs over K.

**Theorem 1.1 (Which unindexed face partitions occur).**

Lean statement: `D5/S3/Arith/Lattices/CubeTilingWindows.compatibleLabeling_iff_realizable`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/CubeTilingWindows.compatibleLabeling_iff_realizable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski (2026). *Cube tilings, partition counters, and the Calkin–Wilf and Kepler trees*. DOI: [10.48550/arXiv.2611.12239](https://doi.org/10.48550/arXiv.2611.12239). URL: <https://arxiv.org/html/2611.12239v1#S10.Thmtheorem1>.

*Acknowledgement.* Andrzej P. Kisielewicz (2026). *Local fluctuations, majorization, and nontransitivity in cube tilings of ℤᵈ*. DOI: [10.48550/arXiv.2611.09844](https://doi.org/10.48550/arXiv.2611.09844). URL: <https://arxiv.org/html/2611.09844v1#Thmproblem4.p3.1>.

*Commentary.*

In every finite dimension, a collection Q of face partitions occurs as the unindexed collection of a window of a tiling exactly when it has a bijective labeling b ↦ Pᵦ by K such that b−y = c−w implies equivalent membership of Fᵧ in Pᵦ and F𝑤 in P𝒸. The proposition concerns literal set equality.

**Theorem 1.2 (Periodic realization of a fixed compatible labeling).**

Lean statement: `D5/S3/Arith/Lattices/CubeTilingWindows.compatible_unique_periodic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/CubeTilingWindows.compatible_unique_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski (2026). *Cube tilings, partition counters, and the Calkin–Wilf and Kepler trees*. DOI: [10.48550/arXiv.2611.12239](https://doi.org/10.48550/arXiv.2611.12239). URL: <https://arxiv.org/html/2611.12239v1#S10.Thmtheorem1>.

*Acknowledgement.* Andrzej P. Kisielewicz (2026). *Local fluctuations, majorization, and nontransitivity in cube tilings of ℤᵈ*. DOI: [10.48550/arXiv.2611.09844](https://doi.org/10.48550/arXiv.2611.09844). URL: <https://arxiv.org/html/2611.09844v1#Thmproblem4.p3.1>.

*Commentary.*

A compatible labeling by face partitions has a unique realization at zero among tilings whose periods contain 4ℤᵈ. In arXiv:2611.09844v1, Kisielewicz's Proposition 2.3(a,b) gives prior periodic realization of local fleet codes. At fleet window origin v = z−1, the entry for (b,y) is membership of b−y+1 in (T−v) ∩ {0,1,2,3}ᵈ, with 1 denoting the all-ones vector. The inner box becomes z + {0,1,2}ᵈ. The Lean construction extends the origin indicator from its residues and propagates C(3) = C(2) − C(1) + C(0) along each coordinate. Uniqueness uses agreement on all residues and requires the labeling.

**Theorem 1.3 (When two shifts of a fixed tiling agree).**

Lean statement: `D5/S3/Arith/Lattices/CubeTilingWindows.windowPartition_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/CubeTilingWindows.windowPartition_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski (2026). *Cube tilings, partition counters, and the Calkin–Wilf and Kepler trees*. DOI: [10.48550/arXiv.2611.12239](https://doi.org/10.48550/arXiv.2611.12239). URL: <https://arxiv.org/html/2611.12239v1#S10.Thmtheorem1>.

*Commentary.*

Write r(x) for the unique bit vector with x−r(x) in T. For signed words y,w, the faces share a block at z exactly when r(z+1−y) = r(z+1−w). The two literal collections at z and z′ are equal exactly when those remainder equalities have the same truth value for every y,w.

**Theorem 1.4 (Translation rigidity of the unindexed collection).**

Lean statement: `D5/S3/Arith/Lattices/CubeTilingWindows.windowPartition_constant_iff_coset`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/CubeTilingWindows.windowPartition_constant_iff_coset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski (2026). *Cube tilings, partition counters, and the Calkin–Wilf and Kepler trees*. DOI: [10.48550/arXiv.2611.12239](https://doi.org/10.48550/arXiv.2611.12239). URL: <https://arxiv.org/html/2611.12239v1#S10.Thmtheorem1>.

*Commentary.*

All shifts give the same collection exactly when T is a coset t+H of a subgroup of index 2ᵈ. H is the period subgroup of both T and r and contains 2ᵈ times each coordinate unit vector. For the converse, constancy transports remainder equality at every displacement with coordinates in [−2,2]. Project a nearest-neighbor path onto tile origins. Consecutive projected origins have such a displacement and both have remainder zero, so every projected displacement lies in the period subgroup. All origins are in one coset of that subgroup.

For a given tiling whose origins do not form any lattice coset, the rigidity theorem gives two shifts with distinct literal collections. A translate such as the odd origins in dimension one has constant windows even though it is not a subgroup. Dimension zero has one possible shift and one whole-cube face block. Joint realization of collections prescribed at multiple shifts lies beyond these results.

## References

- Truth anchor: `D5/S3/Arith/Lattices/CubeTilingWindows.compatibleLabeling_iff_realizable`
- Truth anchor: `D5/S3/Arith/Lattices/CubeTilingWindows.compatible_unique_periodic`
- Truth anchor: `D5/S3/Arith/Lattices/CubeTilingWindows.windowPartition_constant_iff_coset`
- Truth anchor: `D5/S3/Arith/Lattices/CubeTilingWindows.windowPartition_eq_iff`
