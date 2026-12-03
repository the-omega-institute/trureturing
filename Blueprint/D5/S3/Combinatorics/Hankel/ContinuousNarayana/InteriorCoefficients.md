# Coefficients of continuous Narayana Hankel minors

## Abstract

Determinant-free sums of nonnegative scalar contributions to all shifted Narayana Hankel minor coefficients.

Let θ ≥ 0, let r be a natural tail offset, and write b(h) = ρ(θ,r + h) at h ≥ 1. The variable X represents the variable t of Zeng's arXiv:2610.19548v3. The output below is a list of pairs (d,w) with a natural degree d and a real scalar w. Concatenation adds choices and multiplication adds degrees and multiplies scalars over all pairs of occurrences.

**Definition 1.1 (Reference and defect choices on an interval).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.intervalTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.intervalTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Use the reference weights a(h) = ρ(θ,h) for θ < 1 and a(h) = 1 for θ ≥ 1. Write (θ)_d for the rising factorial, with (θ)_0 = 1. The reference list for length n has one pair (d,e(n,d)) for each 0 ≤ d ≤ n. At θ = 0 the scalar is one at d = 0 or d = n and zero elsewhere. For 0 < θ < 1 it is binom(n,d)·(θ)_d·(θ)_{n−d}/(θ)_n, and for θ ≥ 1 it is one. The reference table vanishes above n. An empty interval has the single pair (0,1). For an interval of length n + 1 at start s, include the reference list of length n + 1. Also choose a first edge h = s + i + 1 with 0 ≤ i < n. Multiply (1,a(i + 1) − b(h)) by the reference list of length i and the recursively generated list for start s + i + 2 and length n − i − 1. The reference index starts afresh at each new suffix. The selected edges have disjoint endpoints, since the recursion passes both endpoints of each chosen edge.

**Theorem 1.2 (Evaluation of the interval list).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_intervalTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_intervalTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every θ ≥ 0 and all natural r,s,n, the list evaluates to the Jacobi tail continuant on the half-open interval [s,s + n). The initial values are 1 and 1 + X. Telescoping at the first chosen edge gives the reference prefix and the strictly shorter tail interval.

**Definition 1.3 (Scalar choices for a single factor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.borderedTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.borderedTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For p in Fin M and increasing length-k selections in {0,…,M}, apply bordered factor peeling using b and the interval lists. Forced upper entries give the unit pair, forced lower entries at row x give (1,b(x)), and a rejected selection gives an empty list.

**Theorem 1.4 (Evaluation of one bordered factor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_borderedTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_borderedTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and each p in Fin M, this list evaluates to the minor of shifted bordered factor p on the two given increasing selections.

**Definition 1.5 (Scalar choices along an output chain).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.outputTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.outputTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For M ≥ 1 choose M − 1 intermediate k-element subsets of {0,…,M}, independently, between the two endpoint selections. Multiply the M bordered lists along the chain and concatenate over chains. For M = 0 take [(0,1)] on the admissible selections.

**Theorem 1.6 (Evaluation of the output list).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_outputTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_outputTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, every r and all increasing selections into Fin (M + 1), this list evaluates to the corresponding minor of the finite output matrix for b.

**Definition 1.7 (The moment of the Jacobi tail).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengTailMoment`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengTailMoment` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For natural r and n, take the (0,0) entry of the nth power on vertices 0,…,⌊n/2⌋ with the tail weights b. This is the finite representation of the moment in Zeng's equation (3.5). At r = 0, the weight definitions agree with those in hankelMoment_eq_zengRow, which identifies the moment with the original row polynomial for θ ≥ 0.

**Definition 1.8 (The raw Hankel minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For two strictly increasing natural tuples I,J of the same length k, write D for the determinant whose entry in position (i,j) is the tail moment of order I(i) + J(j). The paper uses k ≥ 1, and the definition also includes the size-zero determinant.

**Definition 1.9 (Removal of the monomial factor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.normalizedHankelMinor`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.normalizedHankelMinor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Let c = binom(k,2). Write F for the polynomial obtained by applying divX c times to D. Each divX shifts coefficients down by one and removes the constant coefficient. The factorization below gives the exact quotient in the range θ ≥ 0.

**Definition 1.10 (Finite search for the Hankel contributions).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.hankelTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.hankelTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Let U,V be the maxima of I,J, using zero for an empty tuple, and set M = max(U,V). Choose a k-element set K in {0,…,min(U,V)}. Its height pair has degree ∑_{h∈K} h and scalar ∏_{h∈K}∏_{a=1}^h b(a). Independently choose an output chain from I to K and from J to K in {0,…,M}. In each chain choose an entry from each bordered list, including a choice of edges and reference degrees at every interval occurrence. Add the height degree to all chosen degrees and multiply the height scalar by all chosen scalars. Keep each occurrence even if its resulting pair is repeated. Empty products give (0,1) and branches with no choices contribute zero.

**Theorem 1.11 (Monomial expansion of the raw minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor_terms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor_terms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, any natural r, and every pair of increasing natural tuples I,J of common length k, D equals the evaluation of hankelTerms. The height contraction uses the same height enumeration in both output minors.

**Definition 1.12 (Sum at a specified degree).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coefficientTerms`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coefficientTerms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For natural d, sum the scalar of every list occurrence whose degree is d. An unmatched degree has sum zero.

**Theorem 1.13 (Every raw coefficient).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coeff_zengHankelMinor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coeff_zengHankelMinor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 and every natural d, [X^d]D = ∑_{(e,w) in hankelTerms, e = d} w, with one summand per matching occurrence.

**Theorem 1.14 (Every normalized coefficient).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coeff_normalizedHankelMinor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coeff_normalizedHankelMinor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0, all natural r,k,j and any increasing I,J of length k, [X^j]F = [X^(j+c)]D = ∑_{(d,w) in hankelTerms, d = j + c} w, where c = binom(k,2). The normalized identity selects degree j + c in the same finite list. The formula applies at j = 0, at interior degrees, and at degrees beyond the polynomial's support. When k = 1 the shift is zero.

**Theorem 1.15 (Degree lower bound and termwise sign).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.hankelTerms_degree_and_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.hankelTerms_degree_and_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For θ ≥ 0 every pair (d,w) in the Hankel list satisfies d ≥ binom(k,2) and w ≥ 0. The increasing heights bound their sum below by 0 + ⋯ + (k − 1). Every scalar is a product of positive tail edge weights, nonnegative reference coefficients and nonnegative differences a(h − u) − b(h) at a suffix start u < h. At θ = 1 all edge weights equal one and every defect scalar vanishes. At θ = 0 the endpoint reference branch covers n = 0 as well.

**Theorem 1.16 (Exact monomial factorization).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor_eq_X_pow_mul_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor_eq_X_pow_mul_normalized` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Zeng's Theorem 4.1, equation (4.1), gives D = X^c·F for increasing endpoints of length k ≥ 1 under positive weights and coefficientwise total positivity of the Jacobi matrix. This includes the Gegenbauer weights and their associated Jacobi tails. For θ ≥ 0 and every natural r, the finite Lean proof uses the lower bound c on degrees in hankelTerms to show that all coefficients below c vanish. Applying divX c times therefore gives the exact quotient. The statement also includes the empty minor at k = 0, where c = 0 and D = F = 1.

At r = 0, use the explicit row P_n(X) from Zeng's equations (1.1)–(1.2) and (3.2). With (a)_j the rising factorial, P_n(X) is the sum over 0 ≤ d ≤ n of binom(n,d)·(θ+1)_n·X^d / ((θ+1)_d·(θ+1)_{n−d}). The edge sequences tailRho(θ,0) and narayanaTailWeights(θ,0) are definitionally equal. Apply hankelMoment_eq_zengRow to n = I(i) + J(j) in every matrix entry. The determinant of the explicit rows is then D, so its degree-d coefficient is coefficientTerms d on hankelTerms at r = 0. Removing X^c from the same determinant gives degree-j coefficient coefficientTerms (j + c) on that list, by coeff_normalizedHankelMinor and zengHankelMinor_eq_X_pow_mul_normalized. This applies to every θ ≥ 0, including θ = 0 and θ = 1. For r > 0 use the associated Jacobi moment of equation (3.5).

For the Gegenbauer sequence and its associated Jacobi tails with weights b(h) = ρ(θ,r + h), the §9 question concerns the interior degrees of the normalized minors. For k ≥ 1 these are the natural degrees strictly between zero and ∑ I + ∑ J − 2c, the top degree from Theorem 4.1. The same scalar search applies in each of those degrees.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.borderedTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coeff_normalizedHankelMinor`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coeff_zengHankelMinor`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.coefficientTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_borderedTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_intervalTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.eval_outputTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.hankelTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.hankelTerms_degree_and_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.intervalTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.normalizedHankelMinor`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.outputTerms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor_eq_X_pow_mul_normalized`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengHankelMinor_terms`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.zengTailMoment`
- Dependency: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/FactorTerms](FactorTerms.md)
- Dependency: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects](IntervalDefects.md)
- Dependency: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights](ReferenceWeights.md)
