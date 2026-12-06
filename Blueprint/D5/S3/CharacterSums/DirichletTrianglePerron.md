# Triangular smoothing of the Mangoldt coefficients

## Abstract

Perron formulas for triangular character sums

For a complex Dirichlet character χ modulo q, define Sχ(x) as the sum of Λ(n)χ(n)(1−n/x) over 1 ≤ n ≤ floor(x). An entering integer has zero weight. Write hχ(s) for the logarithmic derivative of L(s,χ). Principal characters and imprimitive characters are included. Let Kχ(x,c,t) be −hχ(c+it)x^(c+it)/((c+it)(c+1+it)).

**Theorem 1.1 (Absolute convergence on every vertical line to the right of one).**

$$\operatorname{Integrable}\left(\operatorname{Kchi}\left(x, c\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTrianglePerron.trianglePerronIntegrand_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q>0, x≥0 and c>1, Kχ(x,c,·) is integrable on the whole real line. Use the absolutely convergent coefficient series on Re(s)=c. The norm of each Dirichlet term is independent of the imaginary part. The integrable smoothed Perron kernel makes the term norm integrals summable. Division by x changes the linear smoothing to triangular smoothing and preserves integrability.

**Theorem 1.2 (The classical Perron formula with triangular weight).**

$$\operatorname{Schi}\left(x\right) = \frac{1}{2 \cdot \pi} \cdot \int_{-\infty}^{\infty} \operatorname{Kchi}\left(x, c, t\right) dt$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTrianglePerron.characterTriangle_perron` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q>0, x≥0 and c>1, Sχ(x) equals (2π)⁻¹ times the integral of Kχ(x,c,t) over the real line. This is the triangular form of the classical smoothed Perron formula. Apply the existing general L-series formula to χ(n)Λ(n), then divide by x and use x^(s+1)=x x^s. The positive endpoint allows this division and the complex power identity. The result includes 0≤x≤1 and the line c=2. At x=0 the kernel and the finite sum both vanish. The separate integrability statement supplies absolute convergence of the displayed integral.

**Theorem 1.3 (Agreement with the character sieve at integer endpoints).**

$$\operatorname{Schi}\left(p\right) = \operatorname{Mchi}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTrianglePerron.characterTriangle_nat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural p and character χ modulo p, Sχ(p) equals smoothedCharacterSum p χ. The latter sums over n<p. The term at n=0 vanishes because Λ(0)=0, and the term at n=p vanishes because its triangular weight is zero. The equality includes p=0.

## References

- Truth anchor: `D5/S3/CharacterSums/DirichletTrianglePerron.characterTriangle_nat`
- Truth anchor: `D5/S3/CharacterSums/DirichletTrianglePerron.characterTriangle_perron`
- Truth anchor: `D5/S3/CharacterSums/DirichletTrianglePerron.trianglePerronIntegrand_integrable`
- Dependency: [D5/S3/Arith/PrimitiveRoot/CharacterSieve](../Arith/PrimitiveRoot/CharacterSieve.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/WeightedStieltjes/Integral](../Weil/Mertens/Cryptids/WeightedStieltjes/Integral.md)
