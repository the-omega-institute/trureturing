# Real Polynomials of Equal Modulus on the Imaginary Axis

## Abstract

Coprime real polynomials P and Q satisfy |P(iy)| = |Q(iy)| at infinitely many real y exactly when P(X) = Q(-X) or P(X) = -Q(-X); without coprimality, common factors are the only further freedom.

**Theorem 1.1 (Coprime numerator and denominator).**

$$\begin{aligned}\forall P, Q \in \mathbb{R}[X] \text{ coprime}: \lvert\{y \in \mathbb{R} \mid \lvert P(iy)\rvert=\lvert Q(iy)\rvert\}\rvert=\infty\\\iff P(X) P(-X)=Q(X) Q(-X)\\\iff (P=Q(-X) \lor P=-Q(-X))\\\iff (\forall y \in \mathbb{R}, \lvert P(iy)\rvert=\lvert Q(iy)\rvert)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/NormPreservingRationalStep.norm_eq_on_imaginary_axis_tfae_of_isCoprime` (`✓ std3`). ∎

*Citation.* Tobias Jawecki, Pranav Singh (2023). *Unitary rational best approximations to the exponential function*. DOI: [10.48550/arXiv.2312.13809](https://doi.org/10.48550/arXiv.2312.13809). URL: <https://arxiv.org/abs/2312.13809>.

*Commentary.*

P and Q are coprime polynomials with real coefficients and i is the imaginary unit. The four conditions are equivalent. No condition Q ≠ 0 is needed: if Q = 0, coprimality makes P a nonzero constant and all four conditions fail.

Since P is real, the conjugate of P(iy) is P(-iy), so |P(iy)|² is the value of P(X)P(-X) at iy, and likewise for Q. Equality at infinitely many y makes two polynomials agree at infinitely many points, which gives the second condition. In the second condition P divides Q(X)Q(-X) and is coprime to Q, so it divides Q(-X); in the same way Q(-X) divides P. Hence P = k·Q(-X) with a real constant k, and substitution gives k² = 1 unless Q = 0. The third condition gives |P(iy)| = |Q(-iy)| = |Q(iy)| for every real y.

Let A be the generator of a plane rotation, with eigenvalues ±iω and ω ≠ 0. A numerical step x ↦ Q(hA)⁻¹P(hA)x, defined when Q(ihω) ≠ 0, preserves the norm exactly when |P(ihω)| = |Q(ihω)|. With Q = 1 the third condition leaves only P = 1 and P = -1, so a nonconstant polynomial step preserves the norm for at most finitely many step sizes h. It can do so for some of them: 1 + z + z²/2 + z³/6 has modulus 1 at z = i√3.

Coprimality is needed for the third condition only. For P = (X-1)(X-2) and Q = (X-1)(X+2) the other three conditions hold and the third fails.

For complex coefficients, with Q(-X) replaced by the polynomial Q†(z) = conj(Q(-conj z)) and the sign by a constant of modulus one, the equivalence of the last two conditions is Proposition 2.1 of Jawecki and Singh (arXiv:2312.13809), stated there for rational functions. The proof here is self-contained and does not factor the polynomials over the complex numbers.

**Theorem 1.2 (Arbitrary real polynomials and a finite test).**

$$\begin{aligned}\forall P, Q \in \mathbb{R}[X]: (\exists s \subset \mathbb{R} \text{ finite}, \max(\operatorname{deg} P, \operatorname{deg} Q) < \lvert s\rvert \land \forall y \in s, (0 \le y \land \lvert P(iy)\rvert=\lvert Q(iy)\rvert))\\\iff P(X) P(-X)=Q(X) Q(-X)\\\iff (\exists G, S \in \mathbb{R}[X], P=G(X) S(X) \land (Q=G(X) S(-X) \lor Q=-G(X) S(-X)))\\\iff (\forall y \in \mathbb{R}, \lvert P(iy)\rvert=\lvert Q(iy)\rvert)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/NormPreservingRationalStep.norm_eq_on_imaginary_axis_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

P and Q are arbitrary polynomials with real coefficients, deg is the degree with the zero polynomial given degree 0, and |s| is the number of elements of the finite set s. The four conditions are equivalent. In particular max(deg P, deg Q) + 1 coincidences at nonnegative y already give equality on the whole imaginary axis. If the sign of y is not restricted, 2·max(deg P, deg Q) + 1 coincidences suffice, because they have at least max(deg P, deg Q) + 1 different absolute values and the modulus at iy depends only on |y|. Neither count can be lowered in general: P = X and Q = 1 have degree at most 1, and their moduli agree exactly at y = 1 and y = -1.

Since |P(-iy)| = |P(iy)|, a set of coincidences may be joined with its reflection. From more than max(deg P, deg Q) nonnegative points this gives more than 2·max(deg P, deg Q) points, as only y = 0 is its own reflection. P(X)P(-X) and Q(X)Q(-X) have degree at most 2·max(deg P, deg Q), so they agree. If Q = 0, the second condition forces P = 0. Otherwise divide P and Q by their greatest common divisor G. The factor G(X)G(-X) cancels from the second condition, and the quotients S and T are coprime, so the coprime case gives T = S(-X) or T = -S(-X).

The corresponding fact for the unit circle is classical in phase retrieval: polynomials of equal modulus there differ, up to trivial factors, by reflecting some of their zeros (for example Beinert, Information and Inference 6 (2017) 213-224, Theorem 2.2). No priority is claimed for the version stated here.

## References

- Truth anchor: `D5/S3/Analysis/NormPreservingRationalStep.norm_eq_on_imaginary_axis_tfae`
- Truth anchor: `D5/S3/Analysis/NormPreservingRationalStep.norm_eq_on_imaginary_axis_tfae_of_isCoprime`
