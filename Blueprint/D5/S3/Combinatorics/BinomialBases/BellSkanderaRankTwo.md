# The rank-two bound for real-rooted polynomials

## Abstract

The rank-two Kruskal–Katona bound for real-rooted integer polynomials.

**Theorem 1.1 (The cubic coefficient threshold).**

$$c_{3}\leq C\left(a, 3\right)+C\left(b, 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/BellSkanderaRankTwo.coeff_three_le_rankTwo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lili Mu and Volkmar Welker (2026). *On a question about real-rooted polynomials and f-polynomials of simplicial complexes*. DOI: [10.1016/j.aam.2026.103041](https://doi.org/10.1016/j.aam.2026.103041). URL: <https://arxiv.org/pdf/2503.24076v2#page=7>.

*Commentary.*

Let f be a polynomial of degree d with constant coefficient 1, positive integer coefficients through degree d, and all roots real. Write c₂ = choose(a, 2) + b with 0 ≤ b < a. The conclusion holds for any such digits. Here C(u,v) denotes the binomial coefficient. In degrees below three the cubic coefficient is zero.

For d ≥ 3, reverse the polynomial, negate its roots λⱼ, and count them with multiplicity. Vieta identifies their elementary symmetric sums with the coefficients of f. Newton's inequalities give log-concavity of cⱼ/choose(d, j). A decrease below one would persist to the leading coefficient, which is at least one. Thus d ≤ a. The first adjacent inequality gives n = c₁ ≥ a and forces n ≥ a + 1 if b > 0.

The next adjacent Newton inequality gives 3(d − 1)n c₃ ≤ 2(d − 2)c₂². Use d ≤ a to replace (d − 2)/(d − 1) by (a − 2)/(a − 1). For b = 0 the resulting bound is choose(a, 3). For n ≥ a + 2 and a = 3 it is at most 5/3, so c₃ ≤ 1. For a ≥ 4, put A₀ = choose(a, 2) and B₀ = choose(a, 3). Cauchy–Schwarz applied to A₀ + b = (A₀ + 1/2) + (b − 1/2) bounds (B₀ + choose(b, 2))/(A₀ + b)² below by (B₀ − 1/8)/(A₀² + A₀ + 2B₀). This lower bound is at least 2(a − 2)/(3(a − 1)(a + 2)).

At n = a + 1, put r = a − b, δ = n − d and yⱼ = λⱼ − 1. For the power sums pₖ of the λⱼ, Newton's identities give p₂ = n + 2r and p₃ − n = 3(c₃ − choose(n, 3) + nr). The sum of the yⱼ² is S = 2r − δ, and p₃ − n = 6r − δ plus the sum of the yⱼ³. Each yⱼ ≤ √S, so the signed cube sum is at most S√S. Since δ ≥ 1 and r ≥ 1, this is at most (2r − 1)(r + 2)/2. Subtracting this majorant from 3r(r − 1)/2 + 4 gives ((r − 3)² + 1)/2 > 0.

Consequently the power sums satisfy $p_{3}-n<\frac{3r(r+3)}{2}+3$. Both p₃ − n and 3r(r + 3)/2 are integer multiples of three. The strict inequality permits rounding to the latter value. Dividing that inequality by three and using the Newton identity gives c₃ ≤ choose(n, 3) − r(2a − r − 1)/2, which equals the stated bound.

The first c₂ colex edges are a clique on a vertices and b edges incident to the next vertex. Their triangles are exactly the first choose(a, 3) + choose(b, 2) colex triples. The bound places the first c₃ colex triples in this graph. Deleting vertex 1 from each of these triples that contains it gives distinct edges avoiding vertex 1. Counting these two families by their binomial blocks gives h₂ ≤ g₂ in Mu and Welker's recursive decomposition.

## References

- Truth anchor: `D5/S3/Combinatorics/BinomialBases/BellSkanderaRankTwo.coeff_three_le_rankTwo`
- Dependency: [D5/S3/Analytic/RealRootedCoefficientNewton](../../Analytic/RealRootedCoefficientNewton.md)
