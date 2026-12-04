# Wan’s Vanishing Character-Sum Counts at Each Degree

## Abstract

A normalized balanced-composition coefficient determines every cumulative and exact-degree count.

**Definition 1.1 (Balanced prime-field composition).**

$$\forall p \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall a \in \operatorname{ZMod}\left(p\right),\; p \ne 0 \implies \operatorname{balanced}\left(p, n, a\right) = \operatorname{div}\left(n, p\right)$$

*Formalization.* `D5/S3/CharacterSums/WanDegreeCounts.balancedComposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daqing Wan (2026). *Higher Kloosterman Sums in Finite Semi-Simple Algebras*. DOI: [10.48550/arXiv.2611.37138](https://doi.org/10.48550/arXiv.2611.37138). URL: <https://arxiv.org/pdf/2611.37138v1#page=11>.

*Commentary.*

The exponent at each prime-field symbol is the natural-number quotient of the word length by p.

**Definition 1.2 (Reflected dual word).**

$$\forall p \in \mathbb{N},\; \forall F \in Type,\; \forall r \in \mathbb{N},\; \forall u \in F \to \operatorname{ZMod}\left(p\right),\; (\operatorname{prime}\left(p\right)) \land (\operatorname{finiteFieldOfCharacteristic}\left(F, p\right)) \implies \operatorname{reflectedWord}\left(p, F, r, u\right) \iff (r < \operatorname{last}\left(F\right) \implies \forall j \in \mathbb{N},\; \neg (j \in \operatorname{dualLabels}\left(\operatorname{ZMod}\left(p\right), F, r\right)) \implies \operatorname{coeff}\left(\operatorname{interpolate}\left(\operatorname{embed}\left(\operatorname{ZMod}\left(p\right), F, u\right)\right), j\right) = 0) \land (\operatorname{last}\left(F\right) \le r \implies u = 0)$$

*Formalization.* `D5/S3/CharacterSums/WanDegreeCounts.ReflectedWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Philippe Delsarte (1975). *On Subfield Subcodes of Modified Reed-Solomon Codes (Corresp.)*. DOI: [10.1109/TIT.1975.1055439](https://doi.org/10.1109/TIT.1975.1055439).

*Commentary.*

Below q−1, all coefficients of the embedded interpolant outside the reflected support vanish. At and above q−1 the only reflected word is zero.

**Definition 1.3 (Normalized balanced Fourier coefficient).**

$$\forall p \in \mathbb{N},\; \forall F \in Type,\; \forall E \in Type,\; \forall z \in E,\; \forall r \in \mathbb{N},\; (\operatorname{prime}\left(p\right)) \land (\operatorname{finiteFieldOfCharacteristic}\left(F, p\right)) \land (\operatorname{field}\left(E\right)) \implies \operatorname{U}\left(p, F, z, r\right) = p^{\operatorname{finrank}\left(\operatorname{ZMod}\left(p\right), F\right) \cdot (r + 1) - \operatorname{card}\left(\operatorname{orbitLabels}\left(\operatorname{ZMod}\left(p\right), F, r\right)\right)} \cdot \frac{\operatorname{coeff}\left(\sum_{u \mid \operatorname{reflectedWord}\left(p, F, r, u\right)} (\prod_{x \in F} (\sum_{a \in \operatorname{ZMod}\left(p\right)} (z^{\operatorname{val}\left(\operatorname{eval}\left(u, x\right) \cdot a\right)} \cdot \operatorname{variable}\left(a\right)))), \operatorname{balanced}\left(p, \operatorname{card}\left(F\right)\right)\right)}{p^{\operatorname{card}\left(F\right) - \operatorname{card}\left(\operatorname{orbitLabels}\left(\operatorname{ZMod}\left(p\right), F, r\right)\right)}}$$

*Formalization.* `D5/S3/CharacterSums/WanDegreeCounts.cumulativeFormula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Philippe Delsarte (1975). *On Subfield Subcodes of Modified Reed-Solomon Codes (Corresp.)*. DOI: [10.1109/TIT.1975.1055439](https://doi.org/10.1109/TIT.1975.1055439).

*Acknowledgement.* F. J. MacWilliams and N. J. A. Sloane (1977). *The Theory of Error-Correcting Codes*. URL: <https://archive.org/details/theoryoferrorcor00macw>.

*Commentary.*

Let q be the cardinality of F, m its extension degree over the prime field and d the number of supported labels. Extract the balanced composition coefficient from the Fourier sum over reflected words. Divide by the dual size p^(q−d) and multiply by the lift count p^(m(r+1)−d).

**Theorem 1.4 (Cumulative and exact-degree vanishing counts).**

$$\forall p \in \mathbb{N},\; \forall F \in Type,\; \forall E \in Type,\; \forall psi \in \operatorname{addChar}\left(\operatorname{ZMod}\left(p\right), E\right),\; (\operatorname{prime}\left(p\right)) \land (\operatorname{finiteFieldOfCharacteristic}\left(F, p\right)) \land (\operatorname{charZeroField}\left(E\right)) \land (psi \ne 1) \implies (\forall r \in \mathbb{N},\; \operatorname{card}\left(\{f \mid (f \in \operatorname{polynomials}\left(F\right)) \land (\operatorname{degree}\left(f\right) \le r) \land (\sum_{x \in F} (\operatorname{eval}\left(psi, \operatorname{trace}\left(\operatorname{ZMod}\left(p\right), F, \operatorname{eval}\left(f, x\right)\right)\right)) = 0)\}\right) = \operatorname{U}\left(p, F, \operatorname{eval}\left(psi, 1\right), r\right)) \land ((\operatorname{card}\left(\{f \mid (f \in \operatorname{polynomials}\left(F\right)) \land (\operatorname{degree}\left(f\right) = 0) \land (\sum_{x \in F} (\operatorname{eval}\left(psi, \operatorname{trace}\left(\operatorname{ZMod}\left(p\right), F, \operatorname{eval}\left(f, x\right)\right)\right)) = 0)\}\right) = 0) \land (\operatorname{U}\left(p, F, \operatorname{eval}\left(psi, 1\right), 0\right) = 0)) \land (\forall r \in \mathbb{N},\; \operatorname{card}\left(\{f \mid (f \in \operatorname{polynomials}\left(F\right)) \land (\operatorname{degree}\left(f\right) = (r + 1)) \land (\sum_{x \in F} (\operatorname{eval}\left(psi, \operatorname{trace}\left(\operatorname{ZMod}\left(p\right), F, \operatorname{eval}\left(f, x\right)\right)\right)) = 0)\}\right) = \operatorname{U}\left(p, F, \operatorname{eval}\left(psi, 1\right), (r + 1)\right) - \operatorname{U}\left(p, F, \operatorname{eval}\left(psi, 1\right), r\right)) \land (\operatorname{U}\left(p, F, \operatorname{eval}\left(psi, 1\right), \operatorname{card}\left(F\right) - 1\right) = \operatorname{div}\left(\operatorname{card}\left(F\right), p\right)^{\operatorname{card}\left(F\right)} \cdot \operatorname{multinomial}\left(\operatorname{ZMod}\left(p\right), \operatorname{div}\left(\operatorname{card}\left(F\right), p\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/WanDegreeCounts.problem_5_2` (`✓ std3`). ∎

*Resolves.* `Problems/wan-2026-vanishing-character-sum-degree-counts` (proved) by `D5/S3/CharacterSums/WanDegreeCounts.problem_5_2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wan-2026-vanishing-character-sum-degree-counts","declaration_gid":"D5/S3/CharacterSums/WanDegreeCounts.problem_5_2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Daqing Wan (2026). *Higher Kloosterman Sums in Finite Semi-Simple Algebras*. DOI: [10.48550/arXiv.2611.37138](https://doi.org/10.48550/arXiv.2611.37138). URL: <https://arxiv.org/pdf/2611.37138v1#page=11>.

*Acknowledgement.* Philippe Delsarte (1975). *On Subfield Subcodes of Modified Reed-Solomon Codes (Corresp.)*. DOI: [10.1109/TIT.1975.1055439](https://doi.org/10.1109/TIT.1975.1055439).

*Acknowledgement.* F. J. MacWilliams and N. J. A. Sloane (1977). *The Theory of Error-Correcting Codes*. URL: <https://archive.org/details/theoryoferrorcor00macw>.

*Commentary.*

Use the absolute trace to the prime field and a nontrivial prime-field additive character. The counts refer to polynomial degree before evaluation, with cardinalities cast into the character field for the cumulative and positive-degree equalities. Balance of trace multiplicities is equivalent to vanishing. Each balanced trace word has the same number of polynomial lifts. Separating degrees at most r from degree r+1 gives the exact positive-degree counts. At the last cutoff the sole dual word gives the multinomial in (5.1). For the published range, use the zero clause at degree zero and the successor clause at the predecessor of each positive degree. The finite coefficient expression can have exponentially many dual summands.

## References

- Truth anchor: `D5/S3/CharacterSums/WanDegreeCounts.ReflectedWord`
- Truth anchor: `D5/S3/CharacterSums/WanDegreeCounts.balancedComposition`
- Truth anchor: `D5/S3/CharacterSums/WanDegreeCounts.cumulativeFormula`
- Truth anchor: `D5/S3/CharacterSums/WanDegreeCounts.problem_5_2`
- Dependency: [D5/S3/CharacterSums/CompleteWeightEnumerator](CompleteWeightEnumerator.md)
- Dependency: [D5/S3/CharacterSums/TraceEvaluationCode](TraceEvaluationCode.md)
