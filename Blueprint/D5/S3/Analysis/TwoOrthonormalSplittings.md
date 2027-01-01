# Sums over the Coordinates in Two Orthonormal Bases

## Abstract

A measurable sum of functions of the two coordinates is also such a sum in a second orthonormal basis with different axes exactly when it is a multiple of the squared length plus an affine function.

**Theorem 1.1 (Two splittings leave the squared length).**

$$\begin{aligned}\forall \varphi_{1},\varphi_{2}:\mathbb{R}\to \mathbb{R}, \forall c,s\in \mathbb{R}:\\c \neq 0 \land s \neq 0 \land \varphi_{1},\varphi_{2}\text{ measurable} \implies\\((\exists \psi_{1},\psi_{2}:\mathbb{R}\to \mathbb{R}, \forall x,y\in \mathbb{R}, \varphi_{1}(x)+\varphi_{2}(y)=\psi_{1}(cx-sy)+\psi_{2}(sx+cy))\\\iff (\exists k,p,q,d\in \mathbb{R}, \forall x,y\in \mathbb{R}, \varphi_{1}(x)+\varphi_{2}(y)=k(x^{2}+y^{2})+px+qy+d))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/TwoOrthonormalSplittings.two_splittings_iff_sq_add_affine` (`✓ std3`). ∎

*Citation.* G. P. Chistyakov, F. Götze (2011). *Characterization problems for linear forms with free summands*. DOI: [10.48550/arXiv.1110.1527](https://doi.org/10.48550/arXiv.1110.1527). URL: <https://arxiv.org/abs/1110.1527>.

*Commentary.*

Measurable means Borel measurable. Nothing is assumed about ψ₁ and ψ₂. When c² + s² = 1, the numbers cx - sy and sx + cy are the coordinates of (x, y) in a second orthonormal basis. The normalization is not needed: the statement holds for all nonzero c and s.

For real u and v the step (su, cu) leaves cx - sy unchanged, and the step (cv, -sv) leaves sx + cy unchanged. The mixed second difference of the right-hand side along these two steps is therefore zero. On the left it is a second difference of φ₁ that depends on x only, plus a second difference of φ₂ that depends on y only, so neither depends on its base point. As c and s are nonzero, every pair of steps occurs. Hence B(a, b) = φ₁(a + b) - φ₁(a) - φ₁(b) + φ₁(0) is symmetric and additive in each variable. A measurable additive function on the line is linear, so B(a, b) = 2k·ab. What remains of φ₁ after subtracting kx² and φ₁(0) is additive and measurable, hence of the form px. The same holds for φ₂, and the relation for u = v = 1 shows that both functions have the same k.

Conversely, put u = cx - sy, v = sx + cy and r = c² + s², which is not zero. Then u² + v² = r(x² + y²), cu + sv = rx and cv - su = ry. So k(x² + y²) + px + qy + d is the sum of ψ₁(u) = (ku² + (pc - qs)u)/r + d and ψ₂(v) = (kv² + (ps + qc)v)/r.

The following remarks are elementary and are not part of the Lean statement. If exactly one of c and s is zero, both sides split along the same axes and φ₁ and φ₂ are arbitrary. Measurability of φ₁ alone is not enough: for a discontinuous additive α, the choice ψ₁(z) = α(z) and ψ₂(w) = -α(cw/s) gives φ₁ = 0 and φ₂(y) = -α(y/s) when c² + s² = 1.

The result is known in substance. For continuous functions near the origin the forward implication is the case of two linear forms of Lemma 4.1 of Chistyakov and Götze (arXiv:1110.1527), a paper that refers for such results to the book of Kagan, Linnik and Rao on characterization problems in mathematical statistics. That equation is the one behind the Darmois-Skitovich characterization of the normal law.

**Theorem 1.2 (Invariance under one rotation).**

$$\begin{aligned}\forall f:\mathbb{R}\to \mathbb{R}, \forall c,s\in \mathbb{R}:\\c^{2}+s^{2}=1 \land c \neq 0 \land s \neq 0 \land (x\mapsto f(\lvert x\rvert))\text{ measurable} \implies\\((\forall x,y\in \mathbb{R}, f(\lvert cx-sy\rvert)+f(\lvert sx+cy\rvert)=f(\lvert x\rvert)+f(\lvert y\rvert))\\\iff (\exists k,d\in \mathbb{R}, \forall t\in \mathbb{R}, 0\le t \implies f(t)=kt^{2}+d))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/TwoOrthonormalSplittings.abs_sum_rotation_invariant_iff` (`✓ std3`). ∎

*Citation.* G. P. Chistyakov, F. Götze (2011). *Characterization problems for linear forms with free summands*. DOI: [10.48550/arXiv.1110.1527](https://doi.org/10.48550/arXiv.1110.1527). URL: <https://arxiv.org/abs/1110.1527>.

*Commentary.*

Only the values of f on the half-line t ≥ 0 enter, so measurability is required of f(|x|) as a function of x, and the conclusion concerns t ≥ 0. One rotation suffices, and it need not have infinite order: a rotation by 45 or 60 degrees already forces the square.

If the sum is invariant, the preceding theorem applies with φ₁(x) = φ₂(x) = f(|x|) and gives 2f(t) = 2kt² + (p + q)t + d at the point (t, t) with t ≥ 0, and 2f(t) = 2kt² - (p + q)t + d at the point (-t, -t). Adding the two removes the linear term. Conversely, c² + s² = 1 gives (cx - sy)² + (sx + cy)² = x² + y².

For c = 0 or s = 0 the rotation is a multiple of a quarter turn, and every f satisfies the invariance. Some regularity is needed as well: for a discontinuous additive function g the function f(t) = g(t²) gives f(|x|) + f(|y|) = g(x² + y²), which is invariant under every rotation. This remark is not part of the Lean statement.

For continuous f the local form of the forward implication follows from the same Lemma 4.1. The case f(t) = tᵖ, in any dimension and for all linear maps, is discussed in section 2 of Aaronson (arXiv:quant-ph/0401062): for p ≠ 2 only products of permutation and diagonal matrices preserve the sum of the p-th powers.

## References

- Truth anchor: `D5/S3/Analysis/TwoOrthonormalSplittings.abs_sum_rotation_invariant_iff`
- Truth anchor: `D5/S3/Analysis/TwoOrthonormalSplittings.two_splittings_iff_sq_add_affine`
