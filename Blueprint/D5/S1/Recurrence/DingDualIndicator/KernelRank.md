# The 2-kernel rank of Ding’s dual indicator sequence

## Abstract

Ding's full rational 2-kernel has rank r^2 + 3r + 3 for every positive r.

**Definition 1.1 (The integer recurrence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/KernelRank.ArxivDingRecurrence`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/KernelRank.ArxivDingRecurrence` (`✓ std3`).

*Citation.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

Section 13, Question 4 on page 42 defines the dual indicator family. At modulus m = 2^r, the initial values are a(0) = 0 and a(1) = 1. For every natural n, a(2n) = a(n), and a(2n+1) = a(n) + a(n + 1{m divides a(n)}). The divisor and sequence values are integers. The indicator contributes a natural index shift of zero or one. At n = 0 the odd rule gives a(1) = a(0) + a(1), consistent with the initial values.

**Definition 1.2 (The full rational 2-kernel span).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/KernelRank.arxivKernel2Span`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/KernelRank.arxivKernel2Span` (`✓ std3`).

*Citation.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

Definition 1, equation (2.1), and item 2 on page 4 define the rank as the dimension of the rational span of all subsequences n ↦ a(2^e n + j). The exponent e ranges over the naturals, j ranges over Fin(2^e), and n ranges over the naturals. The case e = 0 and j = 0 includes the original sequence. Terms are cast from the integers into the rationals before taking the span.

**Theorem 1.3 (A sequence satisfying the recurrence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/KernelRank.cast_b_arxivDingRecurrence`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/KernelRank.cast_b_arxivDingRecurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

The natural-valued construction b, cast termwise into the integers, satisfies the stated recurrence. Strong induction on the index proves that any integer-valued solution agrees with it. For odd indices greater than one, both permitted argument indices are strictly smaller than the output index.

**Theorem 1.4 (The quadratic rank law).**

$$\forall r \in \mathbb{N},\; 1 \le r \Rightarrow \left(\forall a \in IntegerSequence,\; ArxivDingRecurrence\left(r, a\right) \Rightarrow \left(FiniteDimensional\left(S\left(a\right)\right) \land dim\left(S\left(a\right)\right) = r^{2} + 3 \cdot r + 3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/KernelRank.ding_q4_arxiv` (`✓ std3`). ∎

*Resolves.* `Problems/ding-2026-dual-indicator-kernel-rank` (proved) by `D5/S1/Recurrence/DingDualIndicator/KernelRank.ding_q4_arxiv`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ding-2026-dual-indicator-kernel-rank","declaration_gid":"D5/S1/Recurrence/DingDualIndicator/KernelRank.ding_q4_arxiv","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

Write S(a) for arxivKernel2Span(a). For every natural r at least one and every integer sequence satisfying ArxivDingRecurrence(r,a), S(a) is finite-dimensional and has rational dimension r² + 3r + 3. Existence and uniqueness identify a with Ding’s b at m = 2^r. This settles Question 4 over its full exponent range.

Each binary word of length e describes the suffix offset j, and every j smaller than 2^e has a word of that length. Leading zeroes within the suffix and the empty suffix are allowed. Evaluating each suffix-output functional on all lifted actual states produces the corresponding kernel sequence. The lifted states span the whole direct sum, so evaluation is injective on the span of the suffix functionals.

The suffix-output kernel calculation gives nullity r − 1. Rank-nullity subtracts this from the lifted state's dimension r² + 4r + 2.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/KernelRank.ArxivDingRecurrence`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/KernelRank.arxivKernel2Span`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/KernelRank.cast_b_arxivDingRecurrence`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/KernelRank.ding_q4_arxiv`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/SuffixOutput](SuffixOutput.md)
