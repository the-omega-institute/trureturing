# The paper, section "Prices are nonpositively curved": CAT(0) spaces

## Abstract

The paper, section "Prices are nonpositively curved": CAT(0) spaces

The definition of CAT(0) spaces and Lemma lem:toolkit, part by part. All of it rests on the inequality (CN) alone, which is the class Cat.CN. Two predicates of the library are used in the proofs: Cat.IsPt x v t b says that b satisfies the inequality of part (a), and Cat.IsBary w x b that b satisfies the inequality of part (c), for weights w.

**Theorem 1.1 (lem_toolkit).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Toolkit.lem_toolkit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Toolkit.lem_toolkit` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

**Paper: Lemma lem:toolkit.** "Let Y be CAT(0). (a) For x, v and t ∈ [0,1] exactly one point γ(t) has distances t|xv|, (1−t)|xv| from them, and |zγ(t)|² ≤ (1−t)|zx|² + t|zv|² − t(1−t)|xv|². (b) |xv|² + |yu|² ≤ |xu|² + |yv|² + 2|xy||uv|; in particular the squared diagonals of a quadrangle add up to at most its squared sides, and if there is equality, opposite sides are equal. (c) Points x₁, …, x_n, n ≥ 1, have a barycenter b, the minimizer of y ↦ ∑|yx_i|², with ∑|yx_i|² ≥ n|yb|² + ∑|bx_i|² for all y; if b′ is that of x′₁, …, x′_n, then n|bb′| ≤ ∑|x_ix′_i|. (d) A nonempty closed convex F has nearest points Py, with |yq|² ≥ |yPy|² + |Py,q|² for q ∈ F. (e) Finite L² products of copies of Y are CAT(0). (f) Flat rectangles: if |xy| = |uv| = δ, |xu| = |yv| = h and both diagonals have squared length δ² + h², and a ∈ [x,u], b ∈ [y,v] have |xa| = sh, |yb| = th, then |ab|² = δ² + h²(s−t)²." In (c) a barycenter is a point with the displayed inequality; by lem_toolkit_c_minimizer this is the same as being the minimizer, and there is exactly one.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Toolkit.lem_toolkit`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Core](../Nc/Cat/Core.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Prod](../Nc/Cat/Prod.md)
