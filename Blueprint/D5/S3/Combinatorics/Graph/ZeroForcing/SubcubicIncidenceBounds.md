# Incidence lower bounds

## Abstract

Counting two-edge overlaps bounds the number of successful triples.

**Theorem 1.1 (Eligible-pair incidence bound).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.eligible_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.eligible_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n be the ambient order, q the eligible-pair count, t the productive-triple count, and x the component contribution at rank three. For n at least nine, (n−9)q + 4t ≤ x. An eligible edge has at least n−4 successful extensions. Productive pairs give an extra 3t incidences in total. The eligible degree is at most six, so the sum of two-edge overlaps is at most 5q. The t productive triangles restore one term each in inclusion–exclusion.

**Theorem 1.2 (Productive-pair incidence bound).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.productive_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.productive_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let s be the number of pairs contained in productive triples. For n at least five, (n−12)s + 13t ≤ x + (12−n)s with natural subtraction. At a vertex the number r of productive triples is at most three, and its productive degree d satisfies r ≤ d ≤ 2r. The number of two-edge overlaps there is at most 4d−3r, giving a total of at most 8s−9t. Counting the extra 3t incidences and restoring the t productive triangles gives the bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.eligible_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicIncidenceBounds.productive_lower_bound`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicComponentCounts](SubcubicComponentCounts.md)
