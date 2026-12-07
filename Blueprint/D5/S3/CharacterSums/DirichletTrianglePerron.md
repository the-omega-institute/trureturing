# The analytic sum and the primitive-root sieve

## Abstract

Integer endpoints of triangular character sums

For every natural p and complex Dirichlet character χ modulo p, the analytic sum Sχ(x) is the sum of Λ(n)χ(n)(1−n/x) over 1≤n≤floor(x). The character sieve instead uses the strict range n<p. Their equality at x=p retains every Mangoldt prime power, and requires neither primitivity nor a nonprincipal character.

**Theorem 1.1 (Agreement with the character sieve at integer endpoints).**

$$\forall p \in \mathbb{N},\; \forall chi \in \operatorname{DirichletCharacter}\left(\mathbb{C}, p\right),\; \operatorname{characterTriangle}\left(chi, p\right) = \operatorname{smoothedCharacterSum}\left(p, chi\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTrianglePerron.characterTriangle_nat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural p and character χ modulo p, Sχ(p) equals smoothedCharacterSum p χ. The latter sums over n<p. The term at n=0 vanishes because Λ(0)=0. For p>0, the term at n=p has zero triangular weight. For p=0, both original sums are empty.

## References

- Truth anchor: `D5/S3/CharacterSums/DirichletTrianglePerron.characterTriangle_nat`
- Dependency: [D5/S3/Arith/PrimitiveRoot/CharacterSieve](../Arith/PrimitiveRoot/CharacterSieve.md)
- Dependency: [D5/S3/CharacterSums/DirichletTriangleExplicit](DirichletTriangleExplicit.md)
