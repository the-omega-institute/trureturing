# Replacing ones by twos in Zhang’s Question 5

## Abstract

Two optimal representations of eleven give different complexity behavior under replacement.

Zhang asks on page 11 whether replacing every literal one by two in a restricted optimal expression always preserves the minimum leaf count. The same expression tree is evaluated at two. The minimum for each resulting value is taken over all expressions using twos.

**Definition 1.1 (Restricted optimal representations).**

$$\forall n \in \operatorname{Nat},\; \forall e \in \operatorname{Expr},\; \operatorname{Admissible}\left(n, e\right) \Leftrightarrow (\operatorname{value}\left(1, e\right) = n \land \left(\operatorname{Expr}.\operatorname{leaves}\left(e\right) = \operatorname{complexity}\left(1, n\right) \land \operatorname{respectsAdditiveBlockLimit}\left(e\right) = \operatorname{true}\right))$$

*Formalization.* `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.Admissible` (`✓ std3`).

*Citation.* Pengcheng Zhang (2024). *The 2-complexity of even positive integers*. DOI: [10.48550/arXiv.2411.19364](https://doi.org/10.48550/arXiv.2411.19364). URL: <https://arxiv.org/abs/2411.19364v1>.

*Commentary.*

An expression for n evaluates to n at base one and has the unrestricted minimum number of leaves. In each block of connected addition nodes, at most three summands are literal ones. Multiplication separates additive blocks.

**Definition 1.2 (The equality asked in Question 5).**

$$\operatorname{claim} \Leftrightarrow (\forall n \in \operatorname{Nat},\; \forall e \in \operatorname{Expr},\; 0 < n \Rightarrow \left(\operatorname{Admissible}\left(n, e\right) \Rightarrow \operatorname{complexity}\left(2, (\operatorname{value}\left(2, e\right))\right) = \operatorname{complexity}\left(1, n\right)\right))$$

*Formalization.* `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.claim` (`✓ std3`).

*Citation.* Pengcheng Zhang (2024). *The 2-complexity of even positive integers*. DOI: [10.48550/arXiv.2411.19364](https://doi.org/10.48550/arXiv.2411.19364). URL: <https://arxiv.org/abs/2411.19364v1>.

*Commentary.*

The proposed equality quantifies over every positive natural number and every admissible expression for it. The base-two complexity of the replacement value would have to equal the base-one complexity of the original number.

**Theorem 1.3 (Two exact witnesses at eleven).**

$$\operatorname{Admissible}\left(11, \operatorname{violatingExpr}\right) \land \left(\operatorname{Admissible}\left(11, \operatorname{preservingExpr}\right) \land \left(\operatorname{value}\left(2, \operatorname{violatingExpr}\right) = 40 \land \left(\operatorname{value}\left(2, \operatorname{preservingExpr}\right) = 74 \land \left(\operatorname{complexity}\left(1, 11\right) = 8 \land \left(\operatorname{complexity}\left(2, (\operatorname{value}\left(2, \operatorname{violatingExpr}\right))\right) = 6 \land \operatorname{complexity}\left(2, (\operatorname{value}\left(2, \operatorname{preservingExpr}\right))\right) = 8\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.both_behaviors_at_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pengcheng Zhang (2024). *The 2-complexity of even positive integers*. DOI: [10.48550/arXiv.2411.19364](https://doi.org/10.48550/arXiv.2411.19364). URL: <https://arxiv.org/abs/2411.19364v1>.

*Commentary.*

Both expressions use eight ones and meet the additive-block restriction. The expression (1+1+1)(1+1+1)+(1+1) gives 40 after replacement, whose base-two complexity is six. The expression (1+1)((1+1)(1+1)+1)+1 gives 74, whose base-two complexity is eight. The exact spectra certify the three minima by testing attainable values at each leaf count through the first hit. Positive subexpression values permit pruning above 74. At this same integer, the choice of expression determines whether equality holds.

**Theorem 1.4 (Strict refutation of the universal equality).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.question5_refuted` (`✓ std3`). ∎

*Resolves.* `Problems/zhang-2024-l-complexity-question-5` (refuted) by `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.question5_refuted`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"zhang-2024-l-complexity-question-5","declaration_gid":"D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.question5_refuted","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pengcheng Zhang (2024). *The 2-complexity of even positive integers*. DOI: [10.48550/arXiv.2411.19364](https://doi.org/10.48550/arXiv.2411.19364). URL: <https://arxiv.org/abs/2411.19364v1>.

*Commentary.*

The first witness is admissible at eleven, and its replacement has minimum leaf count six, strictly below the original minimum of eight. The pair of witnesses gives a partial answer to the paper’s follow-up.

## References

- Truth anchor: `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.Admissible`
- Truth anchor: `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.both_behaviors_at_eleven`
- Truth anchor: `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.claim`
- Truth anchor: `D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.question5_refuted`
- Dependency: [D5/S3/Arith/Congruence/ZhangLComplexityEventualStability](../ZhangLComplexityEventualStability.md)
