# The affine orbit of zero over the two-element field

## Abstract

Finite affine orbit surjectivity over the two-element field.

**Theorem 1.1 (A stabilizer witness for every nonzero functional).**

Lean statement: `D5/S3/FiniteGroups/GeneralizedCayley/FiniteAffineOrbit.surjective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GeneralizedCayley/FiniteAffineOrbit.surjective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a finite group, V a finite vector space over the two-element field, T a linear action of G on V, and b a left cocycle satisfying b(gh)=b(g)+T(g)b(h) for all g,h. The map b is surjective exactly when for every nonzero linear functional ℓ on V there is g in G such that ℓ(T(g)v)=ℓ(v) for every v and ℓ(b(g))=1.

For each g the affine fixed-point equation is (1-T(g))v=b(g). Its fiber cardinality equals the sum of signs of evaluation at b(g) over the annihilator of the range of 1-T(g). Rank-nullity proves the equality in a nonempty fiber. In an empty fiber a separating functional reverses all signs under translation. Burnside's lemma and interchange of the finite sums express the number of affine orbits times the group order as a sum indexed by the dual space. The contribution of each functional is either zero or the size of its linear stabilizer, by sign-reversing translation in that stabilizer. The zero functional contributes the group order. Consequently the orbit count is one exactly when every nonzero functional has a sign-reversing stabilizer element. The orbit of zero consists of the values of b.

## References

- Truth anchor: `D5/S3/FiniteGroups/GeneralizedCayley/FiniteAffineOrbit.surjective_iff`
