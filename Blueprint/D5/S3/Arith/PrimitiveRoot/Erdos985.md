# Erdős #985

## Abstract

Prime primitive roots below every odd prime

**Theorem 1.1 (The large-prime range).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985_large_prime`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985_large_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be prime and p≥5000000. For every nonprincipal complex Dirichlet character modulo p whose order divides the radical of p−1, assume its LFunction has no zero at s with Re(s)>1/2 and |Im(s)|≤4sqrt(p). There is a prime q<p of order p−1 modulo p.

A nonprincipal character modulo a prime has conductor p. DirichletTriangleBound.characterTriangle_prime_bound bounds the norm of the triangular sum by (165458/111375)sqrt(p)log(p)−1/p. Taking the absolute real part and applying DirichletTrianglePerron.characterTriangle_nat supplies the nonprincipal input to SieveThresholdUnconditional. PrincipalTriangleLower.principal_smoothedCharacterSum_large supplies the unconditional principal lower bound (23/50)p.

**Theorem 1.2 (The finite-height implication).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985_of_GRH`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985_of_GRH` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the preceding finite-height zero exclusion for primes p≥5000000. Then every prime p≠2 has a prime primitive root below p. SmallPrimes.FiniteRangeExtended supplies 3≤p<5000000 from literal certificates checked by the Lean kernel. Positive slots use Lucas order tests with certified prime factors; composite slots exhibit a nontrivial divisor. The odd-slot coverage has no omitted interval.

**Theorem 1.3 (Every odd prime has a smaller prime primitive root).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985` (`✓ std3`). ∎

*Citation.* K. McGown, E. Treviño, T. Trudgian (2016). *Resolving Grosswald's conjecture on GRH*. DOI: [10.7169/facm/2016.55.2.5](https://doi.org/10.7169/facm/2016.55.2.5). URL: <https://doi.org/10.7169/facm/2016.55.2.5>.

*Commentary.*

McGown, Treviño and Trudgian, Theorem 1, prove on GRH that every prime p>2791 has a prime primitive root below sqrt(p)−2; with a check of the smaller odd primes this gives the same conclusion. The proof here uses the weaker explicit threshold p≥5000000 and kernel-checked certificates below it.

An earlier unconditional Lean proof is available in lixiang90/jsp-818-prime-primitive-roots as JSP818.erdos_985. The formal-conjectures project records Erdős #985 as solved in google-deepmind/formal-conjectures pull request 8111. The present argument uses the same Dirichlet GRH, explicit sieve and finite-certificate route; its contribution is a separate checked implementation of the complete theorem.

For every natural prime p other than 2, there is a natural prime q<p with orderOf(q : ZMod p)=p−1. The exclusion p≠2 is necessary: there is no prime below 2. The endpoint p=3 is attained by q=2, so the bound q<p cannot uniformly be replaced by q≤p−2.

The imported Zeros.GRH entry supplies LFunction_ne_zero_of_half_lt_re: for every nonzero modulus and complex Dirichlet character, Re(s)>1/2 and (χ≠1 or s≠1) imply χ.LFunction(s)≠0. Its proof is Levent Alpöge's, as ported in that module. Applying it to nonprincipal characters discharges every zero-exclusion premise of erdos985_of_GRH.

The large-prime sieve uses the triangular sum at x=p and extracts a prime in its support q<p. The finite-range checker also exports q<p, although its literal witnesses can be smaller. A quantitative bound from a shorter triangular sum would require new estimates; a uniform bound on the finite witnesses would require propagating that bound through the checker and its certificates. Neither is part of these interfaces. IsPrimitiveRoot(q : ZMod p)(p−1) is equivalent to the stated order equality by IsPrimitiveRoot.orderOf and IsPrimitiveRoot.eq_orderOf.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985_large_prime`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/Erdos985.erdos985_of_GRH`
- Dependency: [D5/S3/Arith/PrimitiveRoot/PrincipalTriangleLower](PrincipalTriangleLower.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SieveThresholdUnconditional](SieveThresholdUnconditional.md)
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/FiniteRangeExtended](SmallPrimes/FiniteRangeExtended.md)
- Dependency: [D5/S3/CharacterSums/DirichletTriangleBound](../../CharacterSums/DirichletTriangleBound.md)
- Dependency: [D5/S3/CharacterSums/DirichletTrianglePerron](../../CharacterSums/DirichletTrianglePerron.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal](../../Weil/Mertens/IntegratedExplicit/Triangular/Principal.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
