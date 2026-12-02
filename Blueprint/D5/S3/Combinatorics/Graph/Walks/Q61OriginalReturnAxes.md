# The original singleton-mark return axes

## Abstract

Exact axis updates for the original singleton-mark return matrices.

Use the three-state complete-Bob recurrence for Meyerovitch–Young Question 6.1. Rows are Bob sources and columns are destinations. The original wrapped returns from C to P have literal singleton guards zᵢ = 2 + cutᵢ, with the two cuts independently zero or one. Writing s = (z₀ + z₁)/3, the mean-zero guard is U = (−s, z₀−s, z₁−s). https://arxiv.org/html/2603.21449v1#S4.E6

**Theorem 1.1 (The literal matrix gives three exact column minima).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.literalReturnMatrix_scores`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.literalReturnMatrix_scores` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real guard z and every raw input x, put uᵢ = xᵢ − Uᵢ. The output scores in columns 0, 1 and 2 are respectively min(u₀,u₁,u₂), min(u₀,u₁,u₂ + 1 + z₁ − z₀) and min(u₀,u₁ + 1 + z₀ − z₁,u₂).

**Theorem 1.2 (A literal mark lands on one of two axes).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.literalReturnMatrix_axes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.literalReturnMatrix_axes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If |z₀ − z₁| ≤ 1, both cross-row penalties are nonnegative. A row attaining column zero also attains its own column, and row zero ties in all columns when it minimizes. For every raw input, column zero is therefore the smaller of columns 1 and 2. After subtracting column zero, either column 1 or column 2 is zero and the other is nonnegative. This covers all four wrapped returns.

**Theorem 1.3 (A marked interval has a fixed product and four closed affine branches).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.markedInterval_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.markedInterval_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose every marked edge uses one of the four wrapped matrices. For any prefix followed by a marked edge, the full matrix product A acts on every raw input. On an incoming axis with elevated coordinate k ∈ {1,2}, base s and elevation x ≥ 0, every output has the form yⱼ = s + min(aⱼ,bⱼ + x). Here aⱼ is the smaller entry of the two unelevated rows in column j and bⱼ = A(k,j). The input center is s + x/2 and the output lies on the return axes.

For every output index ℓ, comparing the two candidates in columns 0 and ℓ gives four closed branches. When both use a or both use b + x, the difference yℓ − y₀ is aℓ − a₀ or bℓ − b₀, respectively. When column 0 uses a and column ℓ uses b + x, the difference is x + bℓ − a₀ and the output center gains (a₀ + bℓ)/2. For the opposite choices the difference is −x + aℓ − b₀ and the center gains (b₀ + aℓ)/2. Ties use weak inequalities.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.literalReturnMatrix_axes`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.literalReturnMatrix_scores`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes.markedInterval_reduction`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound](Q61QuadraticReturnBound.md)
