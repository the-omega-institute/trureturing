# Even relabellings determine the full commutant

## Abstract

Four corner labels and two marked copies on one eight-address register.

**Theorem 1.1 (One-register invariance under even permutations).**

$$\operatorname{CommutesWithEvenRelabellings}\left(A\right) \Leftrightarrow \operatorname{CommutesWithAllRelabellings}\left(A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/AlternatingAddressCommutant.alternating_commutes_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An address consists of a copy index and one of four corners. Each permutation relabels the corners in both copies and preserves the index. For a rational matrix A on the eight addresses, commuting with all even relabellings is equivalent to commuting with all 24 relabellings.

A matrix entry involves at most two distinct corners. Given an odd permutation, exchange two unused corners before applying it. The resulting even permutation agrees on both corners of the chosen entry. Thus invariance under even permutations determines every entry after any relabelling. The reverse implication follows by restricting to even permutations.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/AlternatingAddressCommutant.alternating_commutes_iff`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants](ConeAddressCommutants.md)
