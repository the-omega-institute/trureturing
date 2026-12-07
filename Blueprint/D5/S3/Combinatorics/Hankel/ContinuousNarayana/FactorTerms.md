# Monomial contributions to bordered Jacobi factors

## Abstract

Monomial contributions to the shifted bordered factors of the output matrix.

**Definition 1.1 (A monomial contribution).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.Contribution`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.Contribution` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

A pair (d,w) consists of a natural degree d and a real scalar w. It represents w·X^d in ℝ[X].

**Definition 1.2 (Evaluate a contribution list).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Evaluate a finite list by summing its represented monomials. The empty list evaluates to zero and repeated entries contribute with their multiplicity.

**Definition 1.3 (Multiply two lists).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mulTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mulTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Take one occurrence from each list, add their degrees, and multiply their scalars. Keep one entry per ordered pair of occurrences. An empty input gives an empty product list, and [(0,1)] acts as the unit.

**Theorem 1.4 (Evaluation of concatenation).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_append`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Evaluation of the concatenation of any two lists is the sum of their evaluations.

**Theorem 1.5 (Evaluation of list multiplication).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Evaluation of the list product is the product of the two evaluations for arbitrary real scalars.

**Theorem 1.6 (Membership in a list product).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mem_mulTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mem_mulTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

A pair t occurs in the product exactly when t = (d + e,w·v) for some (d,w) in the first list and (e,v) in the second list.

**Definition 1.7 (Concatenate over a finite set).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.sumTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.sumTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For a finite set s of indices and a list assignment f, concatenate f(i) for i in s. Separate indices that produce equal entries contribute separate occurrences.

**Theorem 1.8 (Evaluation of a finite concatenation).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The concatenated list evaluates to the sum of the evaluations of f(i) over i in s.

**Theorem 1.9 (Membership in a finite concatenation).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mem_sumTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mem_sumTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

An entry occurs in the concatenation exactly when it occurs in f(i) for some i in s.

**Definition 1.10 (Peeling on Jacobi indices).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.peelFactorTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.peelFactorTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For two increasing natural index tuples of length k, the empty pair of tuples has list [(0,1)]. When the first row x is below the first column y in index order (x < y), delete both if y = x + 1 and return the empty list if y > x + 1. When x > y, delete both and multiply by [(1,b(x))] if x = y + 1, and return the empty list if x > y + 1. When x = y, multiply the supplied list for the maximal common initial consecutive run by the list obtained from the remaining tuples.

**Theorem 1.11 (Evaluation of a peeled Jacobi minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.eval_peelFactorTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.eval_peelFactorTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For arbitrary real b, assume the supplied list for every start s and length n evaluates to the Jacobi continuant on vertices s through s + n − 1. Then the peeled list evaluates to the oriented Jacobi minor for every pair of increasing natural tuples of common length k.

**Definition 1.12 (Peeling a shifted bordered factor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.borderedFactorTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.borderedFactorTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For p in Fin M and increasing tuples in {0,…,M}, put o = M − (p + 1). Delete matched first indices below o in the identity block. An unmatched leading index below o gives the empty list. Once both selections are in the border, a selected row o requires column o and removes that pair. If row o is absent, retain all remaining columns, including o when selected. Translate the remaining row indices by subtracting o + 1 and the column indices by subtracting o, then apply the Jacobi peeling rules. Empty selections give [(0,1)].

**Theorem 1.13 (Evaluation of a bordered factor minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.eval_borderedFactorTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.eval_borderedFactorTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every real weight sequence b and every p in Fin M, supplying interval lists that evaluate to all Jacobi continuants makes the bordered list evaluate to the minor of the corresponding shifted factor.

**Theorem 1.14 (Termwise nonnegativity in a bordered factor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.borderedFactorTerms_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.borderedFactorTerms_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Assume b(h) ≥ 0 at each positive h and every entry of every supplied interval list has nonnegative scalar. Then every entry in the bordered list has nonnegative scalar. This requires neither strict positivity nor a condition at h = 0.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.Contribution`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.borderedFactorTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.borderedFactorTerms_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_append`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_mul`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.evalTerms_sum`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.eval_borderedFactorTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.eval_peelFactorTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mem_mulTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mem_sumTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.mulTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.peelFactorTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms.sumTerms`
- Dependency: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling](MinorPeeling.md)
- Dependency: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors](OutputMinors.md)
