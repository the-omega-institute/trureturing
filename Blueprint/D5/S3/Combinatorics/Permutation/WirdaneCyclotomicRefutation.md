# Wirdane's cyclotomic Catalan conjecture

## Abstract

The diagonal at row two and order three refutes Wirdane's cyclotomic Catalan conjecture.

**Definition 1.1 (The conjectured diagonal identity).**

Lean statement: `D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.claim` (`✓ std3`).

*Citation.* Wirdane Youssouf (2026). *Combinatorial study of the q-Catalan triangle and its generalizations*. DOI: [10.48550/arXiv.2605.14682](https://doi.org/10.48550/arXiv.2605.14682). URL: <https://arxiv.org/abs/2605.14682v1>.

*Commentary.*

For all natural n and μ such that μ divides n + 1, the claim equates the cyclotomic diagonal entry with the binomial coefficient choosing (n + 1)/μ from n + 1, divided by μ. Section 6 sets every residue variable to ω = exp(2πi/μ). The divisor condition implies μ is positive.

At k = n, the cumulative family of Definition 3.1 consists of all 312-avoiding permutations of size n. An occurrence has increasing indices whose first value is largest and second value is smallest. Definitions 6.1 and 6.2 group inversions by the residue of their larger value. Lean uses one-based values for this residue and indexes the same classes by 0 through μ − 1, where 0 represents μ. The common specialization gives each permutation the weight ω raised to its total inversion count.

**Theorem 1.2 (Row two at order three refutes the identity).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/wirdane-2026-cyclotomic-catalan` (refuted) by `D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wirdane-2026-cyclotomic-catalan","declaration_gid":"D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Wirdane Youssouf (2026). *Combinatorial study of the q-Catalan triangle and its generalizations*. DOI: [10.48550/arXiv.2605.14682](https://doi.org/10.48550/arXiv.2605.14682). URL: <https://arxiv.org/abs/2605.14682v1>.

*Commentary.*

Take n = k = 2 and μ = 3, so μ divides n + 1. The identity 12 and the transposition 21 both avoid 312 and exhaust the family. They contribute 1 and ω respectively. The proposed value is the binomial coefficient choosing one from three, divided by three, which equals 1. The primitive cube root ω is nonzero, so the equality 1 + ω = 1 is impossible.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.result`
