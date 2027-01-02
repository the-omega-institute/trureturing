# Lipka–Ulas dyadic growth

## Abstract

The signed Fibonacci recurrence driven by the Thue-Morse word has a positive nth-root growth limit.

**Definition 1.1 (The literal signed Fibonacci sequence).**

Lean statement: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.h`

*Formalization.* `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.h` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial terms are zero and one. Later terms satisfy h(n+2)=t(n+2)h(n+1)+h(n), where t is the sign of the protected binary digit parity. This is the recurrence in Lipka and Ulas, arXiv:2109.15243v1, Question 5.7.

**Theorem 1.2 (Positive pair compression).**

Lean statement: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.V_actual`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.V_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The odd-index cancellation gives H(n+2)=H(n+1)−t(n+2)t(n+1)H(n) for H(n)=−h(2n). The positive pair (H(2k),H(2k−1)) evolves by the matrix with rows (a,1),(1,1), where a=1+t(k)t(k−1) is zero or two.

**Theorem 1.3 (Exact aligned dyadic block multipliers).**

Lean statement: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.V_aligned_bounds`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.V_aligned_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any aligned block of length P=2^m the protected dyadic parity identity fixes all symbols except the last. The last matrix's bottom row is independent of its symbol. Writing its common block bottom row as (c,d), the positive second coordinate grows between d and 2c+d≤3d, with 0<c≤d.

**Theorem 1.4 (Cauchy logarithmic mean).**

Lean statement: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.meanLog_exists`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.meanLog_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At fixed dyadic block size the normalized log growth is trapped near log(d)/P, with error at most log(3)/P+P log(3)/k. Choosing the block size first and then sufficiently large k proves the actual mean logarithm is Cauchy and hence convergent.

**Theorem 1.5 (Positive nth-root growth limit).**

Lean statement: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.result`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All four residue classes of original indices are exactly the positive pair coordinates, which differ by a uniformly bounded factor. Their normalized logarithms converge to one quarter of the pair exponent. Exponentiation gives a positive real g with |h(n)|^(1/n) tending to g. This settles the limit-existence clause of Question 5.7; the separate exact rational numerical enclosure is in the written proof.

## References

- Truth anchor: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.V_actual`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.V_aligned_bounds`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.h`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.meanLog_exists`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth.result`
- Dependency: [D5/S1/Words/ThueMorseDyadic](../../Words/ThueMorseDyadic.md)
