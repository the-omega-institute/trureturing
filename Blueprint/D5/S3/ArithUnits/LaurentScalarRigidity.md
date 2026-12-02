# Rigidity of Laurent scalar actions

## Abstract

Commutation with a quartic scalar determines commutation with the Laurent generator.

**Theorem 1.1 (Commutation with the Laurent generator).**

Lean statement: `D5/S3/ArithUnits/LaurentScalarRigidity.map_T_one_smul`

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/LaurentScalarRigidity.map_T_one_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pham The Nhan (2026). *Infinite lower triangular matrices that are similar to their inverses but are not products of two involutions*. DOI: [10.48550/arxiv.2611.31887](https://doi.org/10.48550/arxiv.2611.31887). URL: <https://arxiv.org/abs/2611.31887v1>.

*Commentary.*

Let F be a field, L its Laurent polynomial ring with generator x, and S an F-linear endomorphism of any coordinate product of copies of L. Let a, b, c lie in F with X³ + cX² + bX + a irreducible. If S commutes with multiplication by x⁴ + cx³ + bx² + ax, then it commutes with multiplication by x. For each input vector and output coordinate, the images of all integral powers of x satisfy a bilateral quartic recurrence. Four consecutive values determine a sequence in both directions, so the inverse shift is integral on the module of these sequences. Reversing its monic annihilator gives an annihilator of the forward shift with constant coefficient one. The cubic factor of the forward relation is irreducible over the fraction field by specialization at x = 0. Its constant coefficient is a nonunit in L. Thus it cannot divide the reversed annihilator, and clearing denominators in a Bézout identity removes the cubic from the forward relation.

## References

- Truth anchor: `D5/S3/ArithUnits/LaurentScalarRigidity.map_T_one_smul`
