# A counterexample to Chen–Wang–Zhang Question 4.4

## Abstract

A 32-vertex tree refutes both printed bounds on the leaf-to-hyper-centroid ratio.

**Definition 1.1 (Local hyper-Wiener index).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.localHyperWiener`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.localHyperWiener` (`✓ std3`).

*Citation.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

At vertex v, sum d(v,x)² + d(v,x) over all vertices x, using shortest-path distance.

**Definition 1.2 (Hyper-centroid).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.IsHyperCentroid`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.IsHyperCentroid` (`✓ std3`).

*Citation.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

A hyper-centroid minimizes the local hyper-Wiener score over all vertices of the tree.

**Definition 1.3 (The right-hand side of equation (7)).**

$$\operatorname{B}\left(n, r\right) = \frac{-\left(2 \cdot r^{3}\right) + 3 \cdot n \cdot r^{2} - 3 \cdot r^{2} + 3 \cdot n \cdot r - r}{r^{3} - 7 \cdot r + 6 \cdot n}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.printedBound` (`✓ std3`).

*Citation.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

Evaluate the quotient in the rationals, including the negative terms of the numerator.

**Definition 1.4 (The upper bound allowing either printed parameter).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

Question 4.4 (MATCH 76, §4.2, p. 756, and arXiv:1702.05303v1, p. 9) asks whether every finite simple tree of order n ≥ 2, leaf w, and hyper-centroid v satisfy ww(w)/ww(v) ≤ B(n,r). It prints r = floor(√(2n)) − 1 for 0 ≤ s ≤ k−4 and r = floor(√(2n)) for k−3 ≤ s ≤ 2k. It also proposes equality at the r-comet T(n,r).

The Lean proposition keeps the same tree and vertex quantifiers and asks for some r among the two printed values for each pair (w,v). The branch-specific upper bound implies this more permissive assertion wherever a branch is prescribed.

**Theorem 1.5 (Both printed bounds fail on the same tree).**

$$\neg \mathit{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.result` (`✓ std3`). ∎

*Resolves.* `Problems/chen-wang-zhang-2016-question-4-4-leaf-hyper-centroid` (refuted) by `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chen-wang-zhang-2016-question-4-4-leaf-hyper-centroid","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

Take the path 0–1–2–3–4–5 and join each vertex from 6 through 31 directly to 0. This is the comet T(32,6). The distance certificate gives connectivity, and the graph has 31 edges and a leaf at 5.

Project the attached leaves to 0. For distinct vertices their distance is the difference in projected positions in absolute value, plus one for each endpoint off the path. The zero set, unit edge bound, and distance-decreasing step to each unequal target certify all shortest-path distances.

The scores at 0 and 5 are 122 and 1162. The proof compares the score at 0 with the score at every vertex, so 0 is a hyper-centroid. At n = 32 the two values of r are 7 and 8, with positive denominators 486 and 648. The exact comparisons are 1162/122 = 581/61 > 28/3 = B(32,7) and 581/61 > 79/9 = B(32,8).

Using the earlier decomposition 4n = k²+s gives k = 11 and s = 7. The first printed guard holds at equality, so its literal bound is 28/3. The witness ratio exceeds 28/3, the larger of the two bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.IsHyperCentroid`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.localHyperWiener`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.printedBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.result`
