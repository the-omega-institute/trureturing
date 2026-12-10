# Exact Periods of Cyclic Finite Chains

## Abstract

Exact least-period and orbit counts on the valid periodic restriction of cyclic finite chains.

For a positive tick h, each returning configuration has a unique least period d dividing h. Retaining the configuration together with d gives an equivalence with the disjoint union of the exact-period fibers. Thus the fixed-iterate counts are the divisor sums of the exact-period counts.

If F(t) is the fixed-iterate count, the exact-period count N(h) is the sum of μ(h/d)F(d) over the divisors d of h, evaluated in the integers. The orbit quotient identifies configurations with the same forward cycle. Each cycle of least period h has precisely h phases, so its contribution to N(h) is h and the quotient has cardinality N(h)/h.

**Theorem 1.1 (Order-preserving edges).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.even_exact_period_count`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.even_exact_period_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k sites and r equilibrium labels, substitute F(t) = r^gcd(k,t). The integer sum counts labeled configurations of least period h and equals h times the number of their orbits.

**Theorem 1.2 (A single reversing seam).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.odd_exact_period_count`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.odd_exact_period_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For r periodic labels, set g = gcd(2k,t). When g divides k, F(t) is one for odd r and zero for even r. Otherwise F(t) is r^(g/2). The same integer sum counts labeled configurations of least period h and equals h times the number of their orbits.

For Boolean identity and negation edges, r = 2 and the odd-parity midpoint contribution vanishes. The least-period and orbit counts specialize to the Boolean circuit formulas of Demongeot, Noual and Sené, Combinatorics of Boolean automata circuits dynamics, DOI 10.1016/j.dam.2011.11.005, as summarized in Theorem 4 of arXiv:2204.10686.

## References

- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.even_exact_period_count`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.odd_exact_period_count`
- Dependency: [D5/S1/Dynamics/PeriodicOrbits/OrbitCounting](../Dynamics/PeriodicOrbits/OrbitCounting.md)
- Dependency: [D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts](CyclicFiniteChainOrbitCounts.md)
