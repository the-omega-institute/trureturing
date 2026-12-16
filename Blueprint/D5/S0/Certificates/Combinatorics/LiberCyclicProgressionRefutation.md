# Liber’s Conjecture 5.1 on cyclic progression steps

## Abstract

At (m, n, k) = (3, 2, 4), Liber's formula predicts gcd 2. Every step with that gcd repeats a residue among the eight positions.

**Definition 1.1 (Position in a cyclic progression).**

Lean statement: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.position`

*Formalization.* `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.position` (`✓ std3`).

*Citation.* Benjamin Liber (2025). *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*. URL: <https://arxiv.org/abs/2509.07926v2>.

*Commentary.*

Use Fin N as the residue representatives of ℤ/Nℤ and Fin ℓ as the indices 0 through ℓ−1. From a base t and step d, the position at i is the least nonnegative residue of t + id modulo N.

**Definition 1.2 (A step representing a progression set).**

Lean statement: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.Represents`

*Formalization.* `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.Represents` (`✓ std3`).

*Citation.* Benjamin Liber (2025). *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*. URL: <https://arxiv.org/abs/2509.07926v2>.

*Commentary.*

A positive natural d represents a set A at length ℓ if some base makes the position map injective and its range exactly A. Section 1.1 defines a progression as a set of ℓ distinct elements and permits different bases and steps for the same set.

**Definition 1.3 (The least positive common difference).**

Lean statement: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.IsLeastStep`

*Formalization.* `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.IsLeastStep` (`✓ std3`).

*Citation.* Benjamin Liber (2025). *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*. URL: <https://arxiv.org/abs/2509.07926v2>.

*Commentary.*

The chosen d represents A and satisfies d ≤ e for every positive e representing A, with the base allowed to vary. A positive representing step reduces to a nonzero residue modulo N since there are at least three distinct positions. Reversing the indices realizes the complementary step N−d for a step 0 < d < N, and N/2 for even N would repeat at index 2. The minimum over all positive representing steps therefore agrees with the smallest positive step below N/2 in §1.1.

**Definition 1.4 (The set of gcd values).**

Lean statement: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.gcds`

*Formalization.* `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.gcds` (`✓ std3`).

*Citation.* Benjamin Liber (2025). *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*. URL: <https://arxiv.org/abs/2509.07926v2>.

*Commentary.*

Section 1.3 defines D(N, ℓ) as the possible gcd(d, ℓ) for the common differences of ℓ-term cyclic progressions modulo N. Here d is the least positive step for its progression set, as in §1.1. Membership in gcds(N, ℓ) requires such a set and step.

**Definition 1.5 (The literal Conjecture 5.1).**

Lean statement: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.claim`

*Formalization.* `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.claim` (`✓ std3`).

*Citation.* Benjamin Liber (2025). *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*. URL: <https://arxiv.org/abs/2509.07926v2>.

*Commentary.*

Section 5, p. 12 states "Conjecture 5.1. D(mk, nk) = {1 ≤ g ≤ m : g | nk}." The preceding paragraph sets m, n and k to positive integers with m > n and nk ≥ 3. The closed proposition claim universally quantifies over these parameters and asserts equality of the two sets of natural numbers. On the right, g divides the length nk.

**Theorem 1.6 (The collision at indices 0 and 6).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/liber-2025-cyclic-progression-conjecture-5-1` (refuted) by `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"liber-2025-cyclic-progression-conjecture-5-1","declaration_gid":"D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Benjamin Liber (2025). *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*. URL: <https://arxiv.org/abs/2509.07926v2>.

*Commentary.*

The admissible triple (3, 2, 4) gives modulus 12 and length 8. The proposed set contains 2 since 1 ≤ 2 ≤ 3 and 2 divides 8. If a step d has gcd(d, 8) = 2, then d = 2q for some natural q, so 6d = 12q. For every base, indices 0 and 6 are distinct members of Fin 8 and give the same residue modulo 12. This defeats injectivity for every such step, including a least positive step. The forward direction of Liber’s Lemma 2.2, credited there to Berglund, gives the same period bound.

The target is the equality in Conjecture 5.1. Section 5 presents it as a step toward bounding b(mk, nk) and studying the corresponding chromatic and independence numbers. Liber says that this extension would not enhance the bounds on Wc(k, r). Those bounds and a general formula for D(mk, nk) fall outside this result.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.IsLeastStep`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.Represents`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.gcds`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.position`
- Truth anchor: `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result`
