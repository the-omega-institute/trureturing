# The Hou–Zhao code range on the ternary plane

## Abstract

The joint range of dimension and minimum nonzero weight for the Hou–Zhao ternary-plane code is exactly {(4, 4), (4, 5), (5, 4)}.

**Theorem 1.1 (Attainable dimension and minimum-weight pairs).**

$$\forall k \in \mathrm{Nat},\; \forall d \in \mathrm{ENat},\; (\exists h \in (\operatorname{Fin}\left(2\right) \to \operatorname{ZMod}\left(3\right)) \to (\operatorname{Fin}\left(2\right) \to \operatorname{ZMod}\left(3\right)),\; \operatorname{SumFree}\left(\operatorname{ZMod}\left(3\right), 1, h\right) \land \left(\operatorname{codeDim}\left(2, 1, h\right) = k \land \operatorname{minimumWeight}\left(\operatorname{ZMod}\left(3\right), 2, 1, h\right) = d\right)) \Leftrightarrow ((k, d) = (4, 4) \lor \left((k, d) = (4, 5) \lor (k, d) = (5, 4)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange.ternary_plane_range` (`✓ std3`). ∎

*Resolves.* `Problems/hou-zhao-2026-ternary-plane-code-range` (proved) by `D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange.ternary_plane_range`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hou-zhao-2026-ternary-plane-code-range","declaration_gid":"D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange.ternary_plane_range","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xiang-Dong Hou and Shujun Zhao (2026). *Further Results on Sum-Freedom of Binary and q-ary Functions*. DOI: [10.48550/arXiv.2609.31489](https://doi.org/10.48550/arXiv.2609.31489). URL: <https://arxiv.org/abs/2609.31489v1>.

*Commentary.*

Hou and Zhao ask in v1, §4.2, printed p. 14, immediately after Theorem 4.6, "If the dimension k and the minimum weight d of C_s(f) depend on the sum-free function f, what are the ranges for k and d?" Version 2 retains the code definition in (4.7) and Theorem 4.6 and omits the question paragraph. The theorem here fixes (q, n, s) = (3, 2, 1) and ranges over every first-order sum-free map from the ternary plane to itself, including maps with redundant function-coordinate rows.

First-order sum-freedom requires a nonzero vector sum on every affine line. The original code is the kernel of the five rows 1, x, y, h₁, h₂ evaluated on all nine points. The two source definitions use this same parity kernel. The parameter k is a natural number and is the dimension of the kernel over the ternary field. The parameter d is an extended natural number and is the infimum of the Hamming weights of nonzero kernel words.

Rank–nullity gives dimension at least four. The constant row excludes weight one. At weight two it forces opposite coefficients, so the two linear rows would force the two support points to coincide. At weight three the constant row forces equal nonzero coefficients in the ternary field. The linear rows then force the three support points to form an affine line, and the two function rows would force the sum on that line to vanish.

Shorten on r coordinates by requiring them to be zero. The code loses at most r dimensions, and the remaining words retain their weights when those coordinates are deleted. In an m-dimensional subspace of the shortened code, each remaining coordinate is nonzero on at most 2·3^(m−1) words. Counting the total weight gives (3^m−1)δ ≤ (9−r)·2·3^(m−1) for a lower weight bound δ on nonzero words. The choices (m, r, δ) = (2, 4, 4), (3, 1, 6), and (3, 2, 5) exclude dimension at least six, distance at least six, and distance at least five in dimension five, respectively.

The split square (x², y²) attains (4, 4). Its weight-four word has coefficients 1, 2, 2, 1 at (0, 0), (0, 1), (1, 0), (1, 1), respectively, and vanishes elsewhere. The extension-field square (x²−y², 2xy) has no nonzero word of weight below five, so the upper exclusions give (4, 5). The norm map (x²+y², 0) has dimension five and therefore attains (5, 4). All three maps have nonzero sums on every affine line.

## References

- Truth anchor: `D5/S3/Arith/Additive/HouZhaoTernaryPlaneRange.ternary_plane_range`
- Dependency: [D5/S3/Arith/SumFreeCodeDimensionRefutation](../SumFreeCodeDimensionRefutation.md)
- Dependency: [D5/S3/Arith/SumFreeCodeMinimumWeightRefutation](../SumFreeCodeMinimumWeightRefutation.md)
