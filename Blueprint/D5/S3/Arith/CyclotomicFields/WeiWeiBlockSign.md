# Wei–Wei's block-sign field generation

## Abstract

The normalized block-sign series generates the maximal real cyclotomic field.

**Theorem 1.1 (The maximal real field).**

$$\forall M, n \in \mathbb{N}_{>0}, \forall x \in \mathbb{C}, x \in \mathbb{Q}(\frac{S_{n}(M)}{\pi^{2n+1}}) \iff (x \in \mathbb{Q}(\zeta_{d(M)}) \land \operatorname{Im}(x) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSign.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jesse D. Wei; Guo Wei (2026). *Odd zeta values and the secant kernel, I: Cyclotomic approximants from the discrete cosine transform*. URL: <https://arxiv.org/abs/2612.03542v1>.

*Commentary.*

Use the sine-sign series from Definition 3.14 over the positive odd integers. The conductor d(M) is 4M for even M and M for odd M. Here ζ_d is exp(2πi/d), and the condition on the imaginary part selects precisely the maximal real subfield.

Cotangent evaluation makes the residue weights algebraic. Under a cyclotomic automorphism the action on the fourth root changes the exponent u to χ₄(u)u. The strictly ordered weights force any automorphism fixing the sum to preserve the lower half of the odd residues. The two possible effective multipliers are exactly those fixing the cyclotomic trace. The Galois correspondence gives equality with the trace field, and complex conjugation identifies its elements with the real elements of the cyclotomic field.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/WeiWeiBlockSign.result`
- Dependency: [D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries](WeiWeiBlockSignSeries.md)
- Dependency: [D5/S3/Arith/InterlaceFan/Cyclotomic](../InterlaceFan/Cyclotomic.md)
