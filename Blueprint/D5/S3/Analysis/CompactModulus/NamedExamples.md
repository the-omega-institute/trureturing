# The compact-modulus counterexamples on c₀ and L¹(0,1)

## Abstract

The two Banach spaces named in Problem 1 have the same triangular pairing table.

**Definition 1.1 (The space c₀).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.CZero`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.CZero` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Use the real continuous functions on the discrete natural numbers vanishing at infinity, with the supremum norm.

**Definition 1.2 (Coordinate evaluation).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.coordinate`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.coordinate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

The jth coordinate evaluation has operator norm at most one.

**Definition 1.3 (Finite prefixes of ones).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.prefixOnes`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.prefixOnes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

The mth test vector is one through index m and zero afterwards. Its supremum norm is at most one.

**Definition 1.4 (The operator on c₀).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.cZeroOperator`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.cZeroOperator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Use the common rank-one operator with the coordinate evaluations, δ equal to one, and the zero detecting functional.

**Theorem 1.5 (Failure on c₀).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.cZero_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/NamedExamples.cZero_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Evaluation against the finite prefixes gives ones through the prefix and zeros afterwards. Every sequence in c₀ tends to zero, so some coordinate lies below one. The common operator is weakly continuous into the dual norm and violates the extended estimate on the unit ball.

**Definition 1.6 (Measure on the open unit interval).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.unitIntervalMeasure`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.unitIntervalMeasure` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Restrict Lebesgue measure on the real line to the open interval (0,1).

**Definition 1.7 (The space L¹(0,1)).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.IntervalL1`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.IntervalL1` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Use the real Mathlib Lp space for exponent one and the restricted Lebesgue measure.

**Definition 1.8 (Dyadic test vectors).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.dyadicIndicator`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.dyadicIndicator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

For each m take the indicator of [2 to the power −(m+1), 2 to the power −m) multiplied by 2 to the power m+1. The dyadic intervals are disjoint and every test vector has L¹ norm one.

**Definition 1.9 (Dyadic initial integrals).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.initialIntegral`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.initialIntegral` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

The jth functional is integration over (0, 2 to the power −j). Integration is a continuous linear functional on the actual L¹ classes.

**Definition 1.10 (The operator on L¹(0,1)).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.intervalL1Operator`

*Formalization.* `D5/S3/Analysis/CompactModulus/NamedExamples.intervalL1Operator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Use the common rank-one operator with the dyadic initial integrals, δ equal to one, and the zero detecting functional.

**Theorem 1.11 (Failure on L¹(0,1)).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.intervalL1_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/NamedExamples.intervalL1_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Acknowledgement.* Saak Gabriyelyan (2018). *Locally convex spaces and Schur type properties*. DOI: [10.48550/arXiv.1801.01992](https://doi.org/10.48550/arXiv.1801.01992). URL: <https://arxiv.org/html/1801.01992v4#S2.Thmtheorem5>.

*Commentary.*

The support of test vector m is contained in the jth integration interval for j at most m, and is disjoint from it for larger j. Integration gives exactly one and zero respectively. For every L¹ function the initial integrals tend to zero by absolute continuity of the integral.

The common rank-one map is weakly continuous into the dual norm and violates the extended estimate on the unit ball. Gabriyelyan’s Lemma 2.5 gives a related obstruction via weak functional boundedness of sequences equivalent to the ℓ¹ basis.

**Theorem 1.12 (Both named spaces fail the universal property).**

Lean statement: `D5/S3/Analysis/CompactModulus/NamedExamples.named_spaces`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/NamedExamples.named_spaces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

The two operators give negative answers for c₀ and L¹(0,1) with the sequential convention of the paper and its compact seminorm and modulus.

## References

- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.CZero`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.IntervalL1`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.cZeroOperator`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.cZero_counterexample`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.coordinate`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.dyadicIndicator`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.initialIntegral`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.intervalL1Operator`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.intervalL1_counterexample`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.named_spaces`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.prefixOnes`
- Truth anchor: `D5/S3/Analysis/CompactModulus/NamedExamples.unitIntervalMeasure`
- Dependency: [D5/S3/Analysis/CompactModulus/Obstruction](Obstruction.md)
