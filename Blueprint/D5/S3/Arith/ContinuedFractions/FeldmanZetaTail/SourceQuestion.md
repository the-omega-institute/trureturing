# Feldman’s zeta-tail continued fraction and Pell indices

## Abstract

The actual partial quotients of the half-tail square root include the two smallest Pell indices.

Equations (11) and (12) of arXiv v1 give the formal continued-fraction pattern for g(N) = √((ζ(3) − S_N)/2), with S_N the sum of the first N reciprocal cubes. Section 6.3(1) asks whether the first two actual positive-index partial quotients at N_k = (Q(2k + 1) − 1)/2 are Q(2k + 1) and 2Q(2k + 1) for every k ≥ 1. https://arxiv.org/html/2607.04077v1#S6.I2.i1

In Feldman’s Lean archive v1.1, ZetaPell.prop_gcf proves the first two actual reciprocal-and-floor quotients at Pell indices for k ≥ 3 (N_k ≥ 119). The k ≥ 1 version with sorry appears in a block comment. The archive’s phiEM_lt_Rtail and Rtail_upper already imply the floors at k = 1 and k = 2 (N = 3 and N = 20) by the finite rational comparisons in the literature note. The proof here uses a uniform elementary enclosure and gives the actual Mathlib stream, including the third floor in the general prefix theorem. Historical priority is unverified. https://doi.org/10.5281/zenodo.21970026 https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L2014-L2035

**Theorem 1.1 (Identification with the zeta tail).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.halfTail_eq_zeta_three_sub_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.halfTail_eq_zeta_three_sub_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For every natural N, halfTail(N) equals (ζ(3) − S_N)/2. Lean uses the real part of Mathlib’s complex Riemann zeta value at 3 and sums over 1 ≤ j ≤ N. Splitting the convergent reciprocal-cube series leaves its tail starting at N + 1.

**Definition 1.2 (The half-tail square root).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.zetaTailSqrt`

*Formalization.* `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.zetaTailSqrt` (`✓ std3`).

*Citation.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For natural N, zetaTailSqrt(N) is the nonnegative square root of (ζ(3) − S_N)/2, the real input g(N) to the continued-fraction algorithm.

**Theorem 1.3 (The actual prefix at every positive index).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.zeta_tail_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.zeta_tail_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For every natural N ≥ 2, GenContFract.of applied to g(N) begins [0; 2N + 1, 4N + 2, ⌊(12N + 6)/19⌋]. At N = 1 it begins [0; 3, 6, 1]. The formal third-floor expression in (11) gives zero at N = 1.

The half-tail identity puts g(N) in the square-root family. The first-index branch splits off half of the reciprocal cubes at indices 2 through 5 and applies the general half-tail bounds at N = 5. This gives 169/1681 < halfTail(1) < 49/484, the values of mobSq(3, x) at x = 2 and x = 1. Continuity puts the complete quotient strictly between 1 and 2. For N ≥ 2 the general rational floor window supplies the third floor. The Möbius prefix theorem computes the head and all three stream entries.

**Definition 1.4 (The index from the companion Pell numbers).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pellIndex`

*Formalization.* `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pellIndex` (`✓ std3`).

*Citation.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For natural k, pellIndex(k) = (Q(2k + 1) − 1)/2 in natural arithmetic, where the companion Pell sequence starts at Q(0) = Q(1) = 1 and satisfies Q(j + 2) = 2Q(j + 1) + Q(j). All Q(j) are odd, so the division is exact.

**Theorem 1.5 (The two actual floors at every Pell index k ≥ 1).**

Lean statement: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pell_zeta_tail_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pell_zeta_tail_prefix` (`✓ std3`). ∎

*Resolves.* `Problems/feldman-2026-zeta-tail-partial-quotients` (proved) by `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pell_zeta_tail_prefix`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"feldman-2026-zeta-tail-partial-quotients","declaration_gid":"D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pell_zeta_tail_prefix","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* David Victor Feldman (2026). *Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)*. DOI: [10.48550/arXiv.2607.04077](https://doi.org/10.48550/arXiv.2607.04077). URL: <https://arxiv.org/html/2607.04077v1#S6.I2.i1>.

*Commentary.*

For every natural k ≥ 1, put q = Q(2k + 1) and N_k = pellIndex(k). The first two actual positive-index partial quotients of g(N_k) are q and 2q. The companion recurrence gives N_k ≥ 3 and 2N_k + 1 = q, so these are the two stream entries of the general prefix theorem and the precise floors asked for in §6.3(1).

Substituting 12N_k + 6 = 6q into the all-index theorem also gives the head zero and third floor ⌊6q/19⌋ at every Pell index. The two earliest complete prefixes are [0; 7, 14, 2] for k = 1 and [0; 41, 82, 12] for k = 2.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.halfTail_eq_zeta_three_sub_sum`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pellIndex`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pell_zeta_tail_prefix`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.zetaTailSqrt`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.zeta_tail_prefix`
- Dependency: [D5/S1/Recurrence/PellCompanionGcd](../../../../S1/Recurrence/PellCompanionGcd.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/ContinuedFractionPrefix](ContinuedFractionPrefix.md)
