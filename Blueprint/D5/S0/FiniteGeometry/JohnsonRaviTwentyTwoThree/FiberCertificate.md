# Joint occupancy bounds for twenty-three shifts

## Abstract

Joint occupancy bounds for twenty-three shifts

**Theorem 1.1 (The unique partial occupancy at large residues).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate.large_joint_unique`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate.large_joint_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let 10 ≤ r ≤ 13 and take a marked row (s, r, q, f, allowed). For a finite index set I suppose every indexed occupancy triple lies in allowed, the sum of their sizes modulo 27 equals r, and their summed spreads equal f. Exactly one indexed fiber is partial. Its size is r, or 67 when r = 13. Every other indexed fiber has size 0 or 81. The nonzero residue forces a partial fiber, and marked-row membership makes any partial fiber consume the entire spread budget f, which forces uniqueness.

**Theorem 1.2 (Allowed slice occupancies in a marked row).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate.marked_from_aggregate`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate.marked_from_aggregate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let s be one of 7, 9, 11, 13, 15, 17 and let (s, r, q, f, allowed) be a marked row. Suppose the occupancy residues sum to r modulo 27, the spreads sum to f ≤ 8, and the local horizontal bounds sum to at most H. Require the prefix budget H ≤ (s − 1)q and the strict-violation budget H + (23 − s)q + 2 ≤ deficit23(r). For any selected j in I whose slice sizes satisfy a(j) ≤ b(j) ≤ c(j), the triple (a(j), b(j), c(j)) belongs to allowed.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate.large_joint_unique`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate.marked_from_aggregate`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate](../JohnsonRaviTwentyOneCertificate.md)
