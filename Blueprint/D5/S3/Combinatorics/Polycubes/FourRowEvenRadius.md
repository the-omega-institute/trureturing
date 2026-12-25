# Four-Row Rounding at Even Radius

## Abstract

At even radius the loss for a rectangular score with at most four covering rows is zero or one.

**Theorem 1.1 (Exact even-radius alternatives).**

$$\begin{aligned}\operatorname{Cover}\left(M, D\right) \land \operatorname{Even}\left(r\right) \Rightarrow \operatorname{Reachable}\left(D\right) \land (\exists x, \operatorname{MaxVertex}\left(x\right))\\\land (\forall x, \operatorname{MaxVertex}\left(x\right) \Rightarrow \exists z, \operatorname{Coordinates}\left(x, z\right) \land ((\operatorname{Score}\left(x\right)=P \land \operatorname{AllEven}\left(z\right))\\\lor (\operatorname{Score}\left(x\right)=P+1 \land \operatorname{ThreeOddInterior}\left(x, z\right))))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FourRowEvenRadius.rectangle_even_radius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a rectangle at natural distance D and even natural radius r. Number its bilateral axes by a finite index set. A cover M consists of one to four feasible positive sets, and every feasible positive set contains one of them. Each mixed pattern is a nonempty proper subset of the cover, so at most fourteen can occur with four rows.

Use one coordinate for each mixed pattern, with the aggregate coordinate bounds, the membership signs and the unanimous endpoint contributions. Reachable says the original sign family is nonempty. MaxVertex says x is an extreme point maximizing the score in this real polyhedron. Its score is Score(x), P is the original grid optimum and Coordinates(x,z) identifies the mixed coordinates with an integer vector z.

AllEven means all entries of z are even. ThreeOddInterior means exactly three coordinates are strictly interior and all three are odd, with every remaining coordinate at an even endpoint. One of these alternatives holds at each maximizing vertex.

Subtract the common unanimous offset from the score and halve the score and mixed coordinates. The transformed box has integer endpoints, signed rows and zero offsets. The half-integral vertex result gives an integral branch and an odd-half branch. Doubling back makes the first branch a legal even grid vector. Exact membership compression extends it to the original grid, so the loss is zero.

In the odd-half branch, the real optimum minus the unanimous offset is odd. The offset is even. The original grid optimum is even because the exact integer threshold test expresses it using even aggregate coordinates and signed rows. The four-row bound puts their nonnegative difference at most two, and odd parity forces one.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FourRowEvenRadius.rectangle_even_radius`
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowParityFill](FourRowParityFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowVertex](FourRowVertex.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
