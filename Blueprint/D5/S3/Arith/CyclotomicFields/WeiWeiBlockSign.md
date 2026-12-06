# Wei–Wei's block-sign field generation

## Abstract

The normalized block-sign series generates the maximal real cyclotomic field.

**Theorem 1.1 (The maximal real field).**

$$\forall M, n \in \mathbb{N}_{>0}, \forall x \in \mathbb{C}, x \in \mathbb{Q}(\frac{S_{n}(M)}{\pi^{2n+1}}) \iff (x \in \mathbb{Q}(\zeta_{d(M)}) \land \operatorname{Im}(x) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSign.result` (`✓ std3`). ∎

*Resolves.* `Problems/wei-wei-2026-block-sign-field-generation` (proved) by `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSign.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wei-wei-2026-block-sign-field-generation","declaration_gid":"D5/S3/Arith/CyclotomicFields/WeiWeiBlockSign.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

For positive natural M and n, Sₙ(M) is the sine-sign series from Definition 3.14. Its term at a positive odd integer j is the sign of sin(πj/(2M)) divided by j^(2n+1). The conductor d(M) is 4M for even M and M for odd M. Here ζ_d is exp(2πi/d), and zero imaginary part selects the maximal real subfield.

For an odd residue a modulo 4M, write W(a) for the bilateral progression weight. Cotangent evaluation puts the normalized weight W(a)/π^(2n+1) in the cyclotomic field of conductor 4M. Half the signed sum of these normalized weights is Sₙ(M)/π^(2n+1). For an automorphism sending $\zeta_{4M}$ to $\zeta_{4M}^{u}$, the fourth-root action gives the signed exponent v = χ₄(u)u ≡ 1 mod 4. On the weights it acts by multiplying odd residues by v modulo 4M. Strict rearrangement gives that the automorphism fixes the normalized sum exactly when this permutation preserves the lower half. The unit multipliers preserving this half have representatives 1 and 2M − 1.

For even M, only 1 satisfies the modulo-four condition, and for M = 1 the two representatives coincide at 1 and the target field is ℚ. For odd M > 1, both representatives satisfy the condition and are distinct. They reduce to 1 and −1 modulo M. Fixing ζ_d + ζ_d⁻¹ means sending ζ_d to itself or its inverse. This yields exactly the same effective multipliers, using the congruence modulo four. The Galois correspondence gives equality with the trace field. Complex conjugation identifies that field with the real elements of the cyclotomic field at conductor d(M).

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSign.result`
- Dependency: [D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries](WeiWeiBlockSignSeries.md)
- Dependency: [D5/S3/Arith/InterlaceFan/Cyclotomic](../InterlaceFan/Cyclotomic.md)
