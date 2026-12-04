# Cyclic bar evaluation and change of period

## Abstract

Cyclic bar evaluation on third group cohomology with fixed trivial coefficients.

Let M be an additive commutative group, used as the same trivial integer representation for every group. For a three-cochain f define E(f,g,n) as the sum of f(g,g raised to j,g) over 0 <= j < n. Degenerate terms are retained. The differential is the unnormalized inhomogeneous bar differential used by Mathlib. In degree two it is dB(a,b,c) = B(b,c) - B(ab,c) + B(a,bc) - B(a,b).

**Theorem 1.1 (Repeating a period multiplies the cochain sum).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_repeat`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any group D, any three-cochain f with values in M, and g raised to n equal to one, E(f,g,k*n) = k times E(f,g,n) for every natural k. Partitioning the index range into successive blocks of length n gives identical summands in each block. Both n = 0 and k = 0 are included. Neither a cocycle identity nor exact order n is required.

**Theorem 1.2 (The repeated-period formula under a homomorphism).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_pullback_repeat`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_pullback_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If q from J to D is a group homomorphism sending x to g, then the pullback cochain f(q(a),q(b),q(c)) has length-k*n evaluation at x equal to k times E(f,g,n), whenever g raised to n is one. At the cochain level there is no source-period hypothesis.

**Theorem 1.3 (Independence of an arbitrary two-coboundary).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_eq_of_coboundary_difference`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_eq_of_coboundary_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If f minus f' equals dB pointwise, and g raised to n is one, then E(f,g,n) = E(f',g,n). The bar telescoping identity in CentralInflationObstruction gives the endpoint expression B(g,g raised to n) - B(g raised to n,g) + B(1,g) - B(g,1), which vanishes. No normalization of B is assumed.

**Theorem 1.4 (An explicit representative for every n-torsion value).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.carry_realizes_torsion_and_pullback`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.carry_realizes_torsion_and_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n > 1 and n times v = 0 in M. The additive map from ZMod n to M sending one to v transports the existing carry cocycle w(1) to a normalized three-cocycle on the multiplicative form of ZMod n. Its length-n evaluation at the residue-one generator is v. For every homomorphism q sending x to this generator, the pulled back cochain has length-k*n evaluation k times v. This uses CyclicCarryThreeCocycle.w_cocycle and sum_w.

**Theorem 1.5 (The readout annihilates the actual boundary map).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cocycleReadout_boundaries`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cocycleReadout_boundaries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For g raised to n = 1, the composition from Mathlib's incoming degree-three boundary object to cocycles and then to the bar readout is the zero morphism. The xPrevIso and comp_d₂₃_eq comparisons identify every incoming boundary with an explicit two-coboundary, whose readout vanishes by the comparison theorem.

**Theorem 1.6 (A concrete morphism on actual third cohomology).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_π`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_π` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any g raised to n equal to one, cyclicH3Readout is an integer linear morphism from Mathlib's third cohomology of the trivial representation on M to M. On the class of a cocycle z it equals the sum of iCocycles(z) evaluated on the vectors (g,g raised to j,g) for j < n. It is constructed by descending the cochain sum through the homology projection. The comparison comp_d₂₃_eq identifies Mathlib's differential with the same bar coboundary, and telescoping proves that boundaries are killed.

**Theorem 1.7 (The actual pullback has multiplier k).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_map`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let q from J to D send x to g, assume g raised to n = 1 and x raised to k*n = 1. For every c in H3(D,M), evaluation of the actual Mathlib pullback groupCohomology.map(q,id)(c) at x over length k*n equals k times cyclicH3Readout(g,n)(c). The coefficient map is the identity on the fixed group M. Surjectivity of the cocycle-to-cohomology projection reduces the claim to the concrete cochain formula; cyclesMap_i and π_map compare that formula with Mathlib's pullback. Neither group needs to be cyclic or abelian.

**Theorem 1.8 (The carry representative determines an actual cohomology class).**

Lean statement: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_realizes_torsion`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_realizes_torsion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n > 1 and every v in M with n times v = 0, the transported carry representative defines an actual Mathlib degree-three cocycle z. Its class has length-n readout v at the residue-one generator. If q sends x to that generator and x raised to k*n = 1, the actual pullback class has length-k*n readout k times v. The construction expands Mathlib's degree-three differential, checks the five-term cocycle equation in the same convention, and applies the cocyclesMk constructor. This realizes every n-torsion value; it does not identify the kernel of the readout.

These statements give a cochain convention and a pullback multiplier for cyclic anomaly readouts. A classification of all third cohomology classes requires a separate injectivity theorem, and identifying a Monster 3B anomaly requires a concrete group and class bridge together with its cyclic marking. Those conclusions are not asserted here.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.carry_realizes_torsion_and_pullback`
- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cocycleReadout_boundaries`
- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_eq_of_coboundary_difference`
- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_pullback_repeat`
- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicEvaluation_repeat`
- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_map`
- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_realizes_torsion`
- Truth anchor: `D5/S3/HomologicalAlgebra/CyclicBarNaturality.cyclicH3Readout_π`
- Dependency: [D5/S3/FiniteGroups/Cyclic/CyclicCarryThreeCocycle](../FiniteGroups/Cyclic/CyclicCarryThreeCocycle.md)
- Dependency: [D5/S3/HomologicalAlgebra/CentralInflationObstruction](CentralInflationObstruction.md)
