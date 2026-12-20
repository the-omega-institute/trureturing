# A counterexample to the Chen–Wang–Zhang leaf hyper-Wiener bound

## Abstract

A 13-vertex tree has leaf hyper-Wiener ratio 5/2, above the bound 91/37 in Question 4.2.

**Definition 1.1 (Local hyper-Wiener index).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.localHyperWiener`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.localHyperWiener` (`✓ std3`).

*Citation.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

At vertex v, sum d(v,x)^2 + d(v,x) over all vertices x, where d is ordinary shortest-path distance. The term at x = v is zero.

**Definition 1.2 (The printed right-hand side).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.printedBound`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.printedBound` (`✓ std3`).

*Citation.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

The formula in §4.1 uses signed arithmetic. Its numerator inside the fraction is (r−1)(−r²+(n−3)r+2n)+2r−4n+6, and its denominator is (r+4)r(r−1)+6(3n−2r−3). Multiply their quotient by three and add one.

**Definition 1.3 (Question 4.2, upper-bound clause).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.claim` (`✓ std3`).

*Citation.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

The claim ranges over every finite simple tree of order n ≥ 8 and every ordered pair of degree-one vertices (w,u). The integers k ≥ 1 and 0 ≤ s ≤ 2k satisfy 4n = k²+s, so k = floor(2√n). The first branch takes r = k−2 for s+6 ≤ k and the second takes r = k−1 for k ≤ s+5. The claim bounds ww(w)/ww(u) by the printed right-hand side. The question also proposes attainment at the r-comet T(n,r).

**Theorem 1.4 (A shorter comet exceeds the proposed bound).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.result` (`✓ std3`). ∎

*Resolves.* `Problems/chen-wang-zhang-2016-question-4-2-leaf-hyper-wiener` (refuted) by `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chen-wang-zhang-2016-question-4-2-leaf-hyper-wiener","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ya-Hong Chen, Hua Wang, and Xiao-Dong Zhang (2016). *Properties of the Hyper-Wiener index as a local function*. DOI: [10.48550/arXiv.1702.05303](https://doi.org/10.48550/arXiv.1702.05303). URL: <https://arxiv.org/abs/1702.05303v1>.

*Commentary.*

Take the path 0–1–2–3–4–5 and attach vertices 6 through 12 to vertex 1. The proof checks connectedness and the twelve-edge count, and verifies that 5 and 0 have degree one.

Project the extra leaves to 1 on the path. For distinct vertices, the distance is the absolute difference of the projected positions, plus one for each off-path endpoint. The certificate checks zero distance exactly on the diagonal, the unit bound along each edge, and a step decreasing the distance by one to every unequal target. This identifies the values with shortest-path distances.

Each endpoint receives 70 from the six path vertices. Each attached leaf is at distance 5 from w = 5 and 2 from u = 0, giving ww(w) = 280 and ww(u) = 112. Here 52 = 7²+3 and 2 ≤ 3 ≤ 14, so the second branch prescribes r = 6. The printed bound evaluates to 91/37. The ratio 280/112 = 5/2 exceeds it by 3/74. Under Definition 3.1 the witness is T(13,5), which differs in the choice of comet parameter.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.localHyperWiener`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.printedBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.result`
