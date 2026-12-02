# One reflection for a family of paired vectors

## Abstract

For paired vectors xᵢ,yᵢ in a real or complex inner-product space, let D be the span of their differences and M the common perpendicular of their sums. A line N spanned by a candidate normal gives the prescribed reflection exactly when D is contained in N and N in M.

**Theorem 1.1 (Compatible normal lines).**

$$D \le N \le M$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProjectionRange/SimultaneousReflection.simultaneous_reflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given any family xᵢ,yᵢ and a vector n, let N=span(n), D=span{xᵢ−yᵢ}, and M=span{xᵢ+yᵢ}⊥. Reflection in N⊥ sends every xᵢ to yᵢ if and only if D⊆N⊆M. A common normal exists exactly when D is contained in the span of a single vector and D⊆M. The zero normal gives the identity.

If some xⱼ differs from yⱼ and a common normal exists, one can use n=xⱼ−yⱼ. All other successful normals span that same line. If every pair is stationary, the successful normals are precisely the vectors in M. For an empty family every normal works.

Reflection fixes the component in N⊥ and negates the component in N. For one pair it must therefore fix the sum xᵢ+yᵢ and negate the difference xᵢ−yᵢ. Adding these two eigenvector equations recovers the prescribed mapping. Requiring both conditions at every index gives the inclusions.

A stationary pair can obstruct a common reflection. For a nonzero real vector e, the prescription e↦−e forces N=span(e). Adding e↦e forces e to be perpendicular to N, contradicting positivity of its squared norm.

## References

- Truth anchor: `D5/S3/Geometry/ProjectionRange/SimultaneousReflection.simultaneous_reflection`
