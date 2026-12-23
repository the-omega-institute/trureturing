# Actual labelled paths and the Euclidean mass bound

## Abstract

Signed digit paths and the Euclidean Frostman lower bound from prefix control.

**Definition 1.1 (Infinite residue labels).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.DigitStream`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.DigitStream` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A digit stream is a function from the natural numbers to Digit.

**Definition 1.2 (Infinite paths in an allowed state set).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.SignedPath`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.SignedPath` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A path consists of two infinite digit streams such that the terminal displacement of every chronological prefix, including the empty prefix, lies in the specified finite integer state set.

**Definition 1.3 (Chronological truncation).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.streamPrefix`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.streamPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Take the first n entries of both streams in order.

**Theorem 1.4 (Consecutive path states).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.prefixEnd_stream_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.prefixEnd_stream_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The state at length n+1 is obtained from the length-n state by the signed forward displacement using the next two digit labels.

**Definition 1.5 (Initial labels of an actual path).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.pathPrefix`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.pathPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Restrict both streams of a signed path to their first n labels.

**Theorem 1.6 (Continuity of truncation).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.continuous_streamPrefix`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.continuous_streamPrefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The map to each fixed finite pair of words is continuous in the product topology.

**Definition 1.7 (Labelled cylinder).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.pathCylinder`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.pathCylinder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The symbolic cylinder of a finite pair p comprises all paths whose length-n prefix is exactly p.

**Theorem 1.8 (Measurable symbolic cylinders).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.measurableSet_pathCylinder`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.measurableSet_pathCylinder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Every fixed finite labelled path cylinder is measurable.

**Definition 1.9 (Real projection of a path).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.pathPoint`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.pathPoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Map a signed path to the real digit expansion of the first stream.

**Theorem 1.10 (Measurable real projection).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.measurable_pathPoint`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.measurable_pathPoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The projection from the signed path space to the real line is measurable.

**Theorem 1.11 (Exact real scaling of a prefix).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.expansion_eq_prefix_add_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.expansion_eq_prefix_add_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a prefix of length n, add the chronological integer prefix to the tail expansion and divide the entire sum by 3^n to obtain the real expansion.

**Theorem 1.12 (The path realizes the initial displacement).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.expansions_of_path_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.expansions_of_path_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The real series of the two streams differ by exactly s. The finite prefix accounting leaves the bounded terminal displacement divided by 3^n, which tends to zero.

**Theorem 1.13 (Support in the actual overlap).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.pathPoint_mem_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.pathPoint_mem_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The projected real point belongs to O_s, since the two streams give tile points differing by s.

**Definition 1.14 (Euclidean generation scale).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.levelScale`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.levelScale` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The extended nonnegative real levelScale(n) is 3^(-n).

**Definition 1.15 (Mass control of finite cylinders).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.PrefixControlled`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedPaths.PrefixControlled` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A measure has prefix control with nonnegative constants C and d when every length-n labelled cylinder has mass at most C·(3^(-n))^d.

**Theorem 1.16 (Euclidean lower bound from exponential masses).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedPaths.le_dimH_overlap_of_exponential_cylinders`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedPaths.le_dimH_overlap_of_exponential_cylinders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

On SignedPath(k,s,S) let μ be a probability measure. Suppose a real rate r ≥ 1 and finite nonnegative C satisfy μ(cylinder p) ≤ C·r^(-n) for every labelled prefix p of length n. Then the ordinary Euclidean Hausdorff dimension of O_s is at least log(r)/log(3), in the extended nonnegative-real codomain of dimH.

The real pushforward is supported on O_s. For any U of diameter at most 3^(-n), use its closure and the uniform entering-prefix count. At most (floor(1+diam K_k)+1)·|S| labelled cylinders can contribute. The resulting mass is bounded by this constant times C·r^(-n). For α=log(r)/log(3)>0 and 0<diam U≤1, choose n with diam U≤3^(-n)≤3·diam U. This gives a Frostman estimate proportional to (diam U)^α. Diameter zero follows by shrinking scales. The scaled probability is dominated by α-dimensional Hausdorff measure and assigns positive mass to O_s. The case r=1 has the trivial zero lower bound.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.DigitStream`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.PrefixControlled`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.SignedPath`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.continuous_streamPrefix`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.expansion_eq_prefix_add_tail`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.expansions_of_path_sub`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.le_dimH_overlap_of_exponential_cylinders`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.levelScale`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.measurableSet_pathCylinder`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.measurable_pathPoint`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.pathCylinder`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.pathPoint`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.pathPoint_mem_overlap`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.pathPrefix`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.prefixEnd_stream_succ`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedPaths.streamPrefix`
- Dependency: [D5/S3/Geometry/FrankTiles/PrefixGeometry](PrefixGeometry.md)
