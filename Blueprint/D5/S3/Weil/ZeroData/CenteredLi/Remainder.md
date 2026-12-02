# A vanishing moving discrepancy tail

## Abstract

Parseval turns a subpolynomial counting error into a vanishing moving-tail square mean.

**Theorem 1.1 (Remainder parseval bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_parseval_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_parseval_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C real, U>0, N>=1 natural, and assume that the absolute counting error is at most C t to the one-eighth power for all t>=U. This envelope implies C>=0. The root mean square of R(S,U) is at most 2 abs(E(S,U))/sqrt(D(U)) plus sqrt(8 pi integral_(U,infinity) E squared/D divided by N) plus (N-1)sqrt(8 pi integral_(U,infinity) E squared/D squared divided by N). The first term uses the inclusive boundary value E(S,U).

**Theorem 1.2 (Remainder meanSquare power bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_meanSquare_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_meanSquare_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, real C, U>0 and natural N>=1 under the absolute counting-error bound C t to the one-eighth power for all t>=U, the square mean of R(S,U) is at most 12C squared U^(-7/4)+32 pi C squared U^(-3/4)/N+(96 pi C squared/11) N U^(-11/4). The envelope implies C>=0.

**Theorem 1.3 (Remainder meanSquare sqrt bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_meanSquare_sqrt_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_meanSquare_sqrt_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, real C and natural N>=1, assume the absolute counting-error bound C t^(1/8) for every t>=sqrt(N). The square mean of R(S,sqrt(N)) is at most (12C squared+32 pi C squared+96 pi C squared/11)N^(-3/8). The positive-height envelope implies C>=0.

**Theorem 1.4 (Tendsto remainder meanNorm sqrt of power).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.tendsto_remainder_meanNorm_sqrt_of_power`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Remainder.tendsto_remainder_meanNorm_sqrt_of_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real C satisfying an eventual absolute counting-error bound C t^(1/8), the root mean square of the remainder above sqrt(N) tends to zero as the natural sample size N tends to infinity. Evaluating the eventual envelope at a positive height implies C>=0.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_meanSquare_power_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_meanSquare_sqrt_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.remainder_parseval_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Remainder.tendsto_remainder_meanNorm_sqrt_of_power`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Discrepancy](Discrepancy.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Error](Error.md)
