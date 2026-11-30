# Strict monotonicity of the cyclic-snap convergence factor

## Abstract

The cyclic-snap convergence factor per vertex update strictly increases with the number of vertices.

**Definition 1.1 (Characteristic polynomial).**

$$\forall n \in \mathbb{N},\; \operatorname{snapPoly}\left(n\right) = 2 X^{n}+\sum_{j \in \operatorname{range}(n)} X^{j}$$

*Formalization.* `D5/S3/Zeros/CyclicSnapMonotonicity.snapPoly` (`✓ std3`).

*Citation.* Nicolas Jose Alvarez, Jiaxuan Chen, Anna Dietrich, Steven J. Miller, Uihyeon Lee, Max Weinreich, and Chenzixi Zhao (2026). *The dynamics of cyclic snap on polygons*. URL: <https://arxiv.org/abs/2611.37654v1>.

*Commentary.*

In Section 3, Lemma 3.2, the paper writes this polynomial as P(λ) for a polygon with N vertices. Here n = N − 2, and the finite sum contains exactly the powers with exponents 0 through n − 1. The complex roots of this factor are the eigenvalues other than 1 in the paper's update matrix.

**Definition 1.2 (Convergence factor per update).**

$$\forall N \in \mathbb{N},\; C_{N} = \operatorname{sup} \{\left\lVert z \right\rVert \mid z \in \mathbb{C}, \operatorname{snapPoly}\left(N-2\right)(z)=0\}$$

*Formalization.* `D5/S3/Zeros/CyclicSnapMonotonicity.C_N` (`✓ std3`).

*Citation.* Nicolas Jose Alvarez, Jiaxuan Chen, Anna Dietrich, Steven J. Miller, Uihyeon Lee, Max Weinreich, and Chenzixi Zhao (2026). *The dynamics of cyclic snap on polygons*. URL: <https://arxiv.org/abs/2611.37654v1>.

*Commentary.*

Section 3 defines C_N as the largest modulus of the roots of that factor. For N ≥ 3 the polynomial is nonconstant and its complex root set is finite and nonempty, so the supremum is attained. This factor describes convergence per vertex update for a generic polygon.

**Theorem 1.3 (Every additional vertex strictly increases the factor).**

$$\forall N \in \mathbb{N},\; (3 \le N) \Rightarrow (C_{N} < C_{N+1})$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/CyclicSnapMonotonicity.C_N_lt_succ` (`✓ std3`). ∎

*Resolves.* `Problems/alvarez-et-al-2026-cyclic-snap-rate-monotonicity` (proved) by `D5/S3/Zeros/CyclicSnapMonotonicity.C_N_lt_succ`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alvarez-et-al-2026-cyclic-snap-rate-monotonicity","declaration_gid":"D5/S3/Zeros/CyclicSnapMonotonicity.C_N_lt_succ","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nicolas Jose Alvarez, Jiaxuan Chen, Anna Dietrich, Steven J. Miller, Uihyeon Lee, Max Weinreich, and Chenzixi Zhao (2026). *The dynamics of cyclic snap on polygons*. URL: <https://arxiv.org/abs/2611.37654v1>.

*Commentary.*

Section 4(f), p. 11, states “We suspect that the convergence rate C_N increases in N, but we did not find a proof. Intuitively, it seems reasonable to guess that increasing the number of vertices causes more lag time for the convergence phenomenon to take effect.” Inverting each root turns the comparison into a search for a smaller radius among solutions other than 1 of z^(N−1) = 2 − z. For N = 3 the reciprocal root is −2. The next trinomial has the root (−1 + i√7)/2 of modulus √2.

For N ≥ 4, conjugation puts an old reciprocal root in the upper half-plane at radius r in (1, 2). The modulus equation determines its angle by arccos. If the new arccos is below π at radius r, adding a vertex strictly increases the angle and the phase there. If the new arccos reaches π, the endpoint phase exceeds 2π. The new phase starts at 0 at radius 1 and is continuous. At a radius strictly between 1 and r where the phase is 2π, the angle is less than π and satisfies the modulus equation, so this crossing gives a root. Inverting back increases the modulus, including when the old root attains C_N.

The comparison uses one vertex update as the unit of time.

## References

- Truth anchor: `D5/S3/Zeros/CyclicSnapMonotonicity.C_N`
- Truth anchor: `D5/S3/Zeros/CyclicSnapMonotonicity.C_N_lt_succ`
- Truth anchor: `D5/S3/Zeros/CyclicSnapMonotonicity.snapPoly`
