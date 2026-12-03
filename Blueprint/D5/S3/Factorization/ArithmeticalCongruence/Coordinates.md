# Prime Coordinates in Singular Arithmetical Congruence Monoids

## Abstract

A bounded prime coordinate controls atom counts, and entire grids of atoms occur in single powers.

For positive integers a and b with a² ≡ a (mod b), the monoid M(a,b) consists of 1 and the integers y > 1 with y ≡ a (mod b). Write d = gcd(a,b) and c = b/d. Singularity means d > 1. The congruence condition is independent of the positive representative chosen for a. The complementary modulus c may be 1.

**Definition 1.1 (Nonunits).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.Nonunit`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.Nonunit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A natural y is a nonunit exactly when y > 1 and y ≡ a (mod b).

**Definition 1.2 (Atoms).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.Atom`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.Atom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A nonunit u is an atom if there are no nonunits y and z in the same monoid with u = yz.

**Lemma 1.3 (The two coprime modulus factors).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.singular_split`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.singular_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive a and b and an idempotent residue a modulo b, d and c are coprime and a ≡ 1 (mod c).

**Lemma 1.4 (Membership in congruence coordinates).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.nonunit_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.nonunit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When d > 1, the original nonunit predicate is equivalent to y > 0, d dividing y, and y ≡ 1 (mod c). This is the membership criterion in Baginski, Chapman, and Schaeffer, Theorem 2.1. It also transfers the definition of atom to these coordinates.

**Lemma 1.5 (The nonunit cofactor criterion).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.nonunit_of_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.nonunit_of_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If y and yz are nonunits and d divides z, then z is a nonunit. The residue of y is one modulo c, so yz and z have the same residue there. This is the quotient principle used in Baginski, Chapman, and Schaeffer, Corollary 2.2.

**Lemma 1.6 (One period for all supported primes).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.supported_prime_period`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.supported_prime_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed nonunit x, every prime of d divides x. Every prime p dividing x is coprime to c, so p raised to the positive period L = φ(c) is one modulo c.

**Lemma 1.7 (A required coordinate stays bounded).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.atom_bounded_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.atom_bounded_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every atom u and every positive period L satisfying dᴸ ≡ 1 (mod c), some prime p of d satisfies vₚ(u) < (L + 1)vₚ(d). If all required valuations met those thresholds, dᴸ could be extracted with a cofactor still divisible by d and congruent to one modulo c. This would split u into two nonunits of the original monoid.

**Theorem 1.8 (Counting atoms in the bounded coordinates).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.card_supported_atoms_le`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.card_supported_atoms_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let r count the distinct primes of x and use L = φ(c). For every natural T, any finite set of atoms supported on the primes of x whose total prime multiplicity is at most T has cardinality at most (T + 1) to the power r − 1 times the sum of (L + 1)vₚ(d) over the primes p of d. For each possible bounded coordinate p, its allowed valuation and the r − 1 remaining valuations determine the atom. The estimate sums these bounds over the required primes and allows overlaps.

**Theorem 1.9 (A whole grid in one power).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.simultaneous_atom_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.simultaneous_atom_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Spencer Chapman, Eli B. Dugan, Shadi Gaskari, Emi Lycan, Sarah Mendoza De La Cruz, Christopher O’Neill, and Vadim Ponomarenko (2024). *Some asymptotic results on p-lengths of factorizations for numerical semigroups and arithmetical congruence monoids*. DOI: [10.48550/arXiv.2411.17010](https://doi.org/10.48550/arXiv.2411.17010). URL: <https://arxiv.org/abs/2411.17010v1>.

*Commentary.*

Suppose d > 1, x > 1, d divides x, x ≡ 1 (mod c), and L > 0 is a common period of the primes of x modulo c. With r the number of those primes, there is D > 0 such that for all n and positive T with D Tʳ ≤ n, a set of T to the power r − 1 distinct atoms has product which, multiplied by one nonunit z, equals xⁿ. Here the nonunits are the integers above one divisible by d and congruent to one modulo c. The proof minimizes one required valuation among supported nonunits, then shifts every other coordinate independently in steps of L. The fixed positive minimum prevents splitting, and the valuations distinguish the shifts. The product budget reserves d for z and preserves its residue. Factoring z therefore realizes all grid atoms together in the original monoid. The grid has one atom when r = 1.

**Lemma 1.10 (From grid size and prime budget to the power bounds).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.support_power_bounds_of_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.support_power_bounds_of_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive r and D, suppose K(n) is at least T to the power r − 1 whenever T > 0 and D Tʳ ≤ n. Suppose also that for every n and T there is a heavy count H with K(n) ≤ C times (T + 1) to the power r − 1 plus H and TH ≤ nW. Then positive C₁, C₂ and N give n to the power r − 1 ≤ C₁ K(n)ʳ and K(n)ʳ ≤ C₂ times n to the power r − 1 for every n ≥ N. For r > 1 the proof takes the largest feasible grid width. For r = 1 it chooses a threshold above the whole prime budget to obtain a constant upper bound.

For a fixed nonunit x in a singular monoid, card_supported_atoms_le bounds the number of distinct atoms in a factorization of xⁿ whose total prime multiplicity is at most T. Each such atom divides xⁿ, so its prime divisors lie among those of x. For the lower estimate, supported_prime_period supplies L = φ(c) for simultaneous_atom_grid, which places a whole grid in xⁿ when T > 0 and D Tʳ ≤ n. The criterion nonunit_iff identifies the grid atoms and the nonunit cofactor in the original monoid. Factoring the cofactor then gives a factorization containing the whole grid.

## References

- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.Atom`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.Nonunit`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.atom_bounded_coordinate`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.card_supported_atoms_le`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.nonunit_iff`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.nonunit_of_mul`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.simultaneous_atom_grid`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.singular_split`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.support_power_bounds_of_grid`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/Coordinates.supported_prime_period`
