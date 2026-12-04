# Affine scaled Arndt compositions

## Abstract

Exact enumeration of affine scaled Arndt compositions.

**Definition 1.1 (The source count).**

Lean statement: `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count`

*Formalization.* `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Brian Hopkins and Augustine Munagi (2025). *Scaled Arndt Compositions*. DOI: [10.48550/arXiv.2509.20521](https://doi.org/10.48550/arXiv.2509.20521). URL: <https://arxiv.org/pdf/2509.20521v1#page=4>.

*Commentary.*

Fix positive integers s and t and an integer k. Let A(n) count ordered lists of positive parts of total weight n. Starting at the left, every complete pair (a,b) satisfies sa > tb + k. Any final singleton is unrestricted apart from positivity. This is the strict comparison of Hopkins and Munagi's Section 3. The scales need not be coprime.

**Theorem 1.2 (Weight zero).**

$$A\left(0\right)=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Brian Hopkins and Augustine Munagi (2025). *Scaled Arndt Compositions*. DOI: [10.48550/arXiv.2509.20521](https://doi.org/10.48550/arXiv.2509.20521). URL: <https://arxiv.org/pdf/2509.20521v1#page=4>.

*Commentary.*

The empty list is the unique composition of weight zero for every natural s and t and every integer k.

**Theorem 1.3 (The first-pair recurrence).**

$$A\left(n\right)=1+\sum_{w=2}^{n} p\left(w\right)\,A\left(n-w\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Brian Hopkins and Augustine Munagi (2025). *Scaled Arndt Compositions*. DOI: [10.48550/arXiv.2509.20521](https://doi.org/10.48550/arXiv.2509.20521). URL: <https://arxiv.org/pdf/2509.20521v1#page=4>.

*Commentary.*

For positive s, t and n, the singleton (n) gives the term 1. For a first pair of weight w, write a = w − b. The admissible second parts run from 1 through p(w) = max(0, min(w − 1, floor((sw − k − 1)/(s + t)))). Each first pair leaves a composition of weight n − w obeying the original condition.

**Theorem 1.4 (The exact rational coefficient).**

$$A\left(n\right)=[x^{n}]\,\frac{1-x^{L}}{(1-x^{L})(1-\sum_{j=1}^{B+1} x^{j})-\sum_{r=1}^{s} x^{d\left(r\right)}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_eq_coefficient` (`✓ std3`). ∎

*Resolves.* `Problems/hopkins-munagi-2025-affine-scaled-arndt-compositions` (proved) by `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_eq_coefficient`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hopkins-munagi-2025-affine-scaled-arndt-compositions","declaration_gid":"D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_eq_coefficient","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brian Hopkins and Augustine Munagi (2025). *Scaled Arndt Compositions*. DOI: [10.48550/arXiv.2509.20521](https://doi.org/10.48550/arXiv.2509.20521). URL: <https://arxiv.org/pdf/2509.20521v1#page=4>.

*Commentary.*

This uniform enumeration answers the question in Section 3, page 4, of Scaled Arndt Compositions. It includes every coprime pair of positive scales from that question and extends to all positive scales. The strict comparison is applied to complete pairs from the left, with any positive last singleton. Weight zero counts the empty list once.

The formula holds for positive s and t, every signed integer k, and every natural n. Here L = s + t and B = max(0, floor((s − k − 1)/t)). For 1 ≤ r ≤ s, put b = B + r and d(r) = b + floor((tb + k)/s) + 1. The denominator has constant coefficient 1, so the quotient is defined in the formal power series ring over the integers.

For each positive second part b, let m(b) = max(1, floor((tb + k)/s) + 1). Replace the pair (a,b) by a − m(b) copies of 1 followed by b + m(b). A terminal singleton c becomes c copies of 1. The marker b + m(b) is greater than 1 and strictly increasing in b, so the marker and the length of its preceding run recover the pair. The empty list maps to itself.

The allowed parts are 1 through B + 1 and the disjoint progressions d(r) + qL for q ≥ 0. For 1 ≤ b ≤ B the least permitted first part is 1. Above B the integer floor governs the least first part, and increasing b by s increases its marker by L. Taking sequences of allowed parts and summing the geometric progressions gives the quotient.

Hopkins and Munagi's Section 2 treats k = 0 by a residue-class bijection. Hopkins and Tangboonduangjit treat signed shifts at s = t = 1. The clipped initial interval and the shifted progression starts give a single formula with arbitrary positive scales and signed shift.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count`
- Truth anchor: `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_eq_coefficient`
- Truth anchor: `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_recurrence`
- Truth anchor: `D5/S3/Combinatorics/Compositions/AffineScaledArndt.count_zero`
