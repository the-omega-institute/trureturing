# Even-Radius Class-Boundary Probes

## Abstract

At a gap-class boundary, the suffix score equals the continuous count-hull minimum exactly when that boundary is optimal for all even radii.

**Theorem 1.1 (Exact even-radius criterion and finite separation bound).**

$$\begin{aligned}\forall d, k, L, R, e, D, k \le D \land \operatorname{Reachable}\left(D\right) \Rightarrow\\\exists n, m, g, beta, \operatorname{Classes}\left(n, m, g, e, beta\right) \land \exists q, \operatorname{MinCost}\left(q, C\right) \land \exists u, \operatorname{SuffixMinima}\left(u\right)\\\land (\exists j \le n, \operatorname{Largest}\left(j, S\right))\\\land (\forall a \le n, (\forall r, \operatorname{Even}\left(r\right) \Rightarrow \operatorname{Step}\left(r, a, r\operatorname{S}\left(a\right)\right))\\\land ((\forall r, \operatorname{Even}\left(r\right) \Rightarrow \operatorname{P}\left(r\right) = r\operatorname{S}\left(a\right)) \Leftrightarrow \delta = \operatorname{S}\left(a\right))\\\land (\forall r, k < r(\delta-\operatorname{S}\left(a\right)) \Rightarrow r\operatorname{S}\left(a\right) < \operatorname{P}\left(r\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/EvenClassBoundaryFill.class_boundary_even_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix natural margins L and R in the wall-free rectangular whole-source model. Reachable(D) means that at least one feasible original direction exists for the prescribed nearest distance D. Assume Reachable(D) and D at least the number k of bilateral axes. The supplied axis numbering e is arbitrary. Classes(n,m,g,e,beta) supplies the class-position bijection beta in that numbering, strictly increasing gaps g, positive class sizes m, and pointwise gap matching. The proof sorts by gap internally and composes the resulting class map back into e.

The count hull C is the convex hull of nonnegative integer vectors p with p(j) at most m(j) and weighted count sum at least the capacity threshold at height 2D minus the base capacity. MinCost(q,C) says q belongs to C and minimizes the sum of the absolute signed class totals 2q(j) minus m(j). Put delta equal to that sum. SuffixMinima(u) means that for each boundary j from 0 through n, the least number of positives in the suffix from j onward is u(j) and is attained. S(j) is twice u(j) minus the number of axes in that suffix. Largest(a,S) says a is a boundary from 0 through n maximizing S.

Step(r,a,v) gives an actual probe on the fine grid of width r+1 with minimum feasible-sign score v. Its aligned coordinates are zero before class a and r from class a onward. Since the doubled centered coordinates have the parity of r, this witness is asserted for even r. P(r) is the largest minimum feasible-sign score on the entire original grid.

For a step probe its real linear score depends only on signed class totals. Projection to C transports the suffix lower bound. Lifting an integer count attaining u(a) gives equality, because the minimum of a linear functional on the direction hull equals the minimum on its generators. The same projection and lift identify delta with the attained minimum L1 norm of the direction hull.

The real hull gives P(r) at most r times delta. The exact doubled tick identity and the uniform timing estimate give P(r) at least r times delta minus k. At equality of delta and S(a) the realized even-radius step meets the upper bound. At every natural radius r with r times the difference between delta and S(a) greater than k, P(r) strictly exceeds the scalar r times S(a). At even radii that scalar is the attained step score. If delta exceeds S(a), the strict gap holds for all sufficiently large even radii, so optimality at every even radius forces equality of the coefficients.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/EvenClassBoundaryFill.class_boundary_even_criterion`
- Dependency: [D5/S3/Combinatorics/Polycubes/ClassCountFillRate](ClassCountFillRate.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/CommonSuffixFill](CommonSuffixFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryFillShift](ComplementaryFillShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ConvexFillRate](ConvexFillRate.md)
