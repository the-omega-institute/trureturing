# Squared transport tables in shared endpoint frames

## Abstract

The detector records Q(A), the nine entrywise squares of a real three-dimensional transport matrix A. If F and G are proper input and output mountings, the observed transport is G⁻¹AF. At heights n=0,1 let Dₙ and Bₙ denote the direct and two-leg transports. Their difference of squared tables is Eₙ(F,G)=Q(G⁻¹BₙF)−Q(G⁻¹DₙF). A vanishing residual at both heights means the two paths produce exactly the same detector readings in the same mounting.

**Theorem 1.1 (The ambiguity of a single orthogonal table).**

$$\forall A,B \in O(3), Q(B)=Q(A) \iff \exists U,V \in S: B=UAV$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/TransportTableSigns.squared_table_iff_endpoint_signs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here S consists of diagonal three-by-three matrices with diagonal entries ±1. For each pair of rows the three entrywise products sum to zero. Their absolute values fix the three products up to a common sign. Two rows with overlapping supports share at least two columns, since one shared nonzero entry cannot have zero dot product. If all three row pairs overlap, a common column makes their signs consistent. Otherwise the unconstrained pair can be assigned the missing relative sign. Each corrected column then agrees up to its independent sign, including when a component vanishes. Omega Unification §3.4.1.1 derives this ambiguity by complementary minors and support rectangles. See https://github.com/the-omega-institute/trureturing-books/blob/291c9ec539229aa9dd8672466da2cb14bff20226/books/omega-unification/en/ch03-s04-poisson-preparations-and-clock-readouts.md#L867.

For proper rotations the two sign matrices have equal determinant. Negating both in odd dimension makes both proper when necessary. A proper diagonal sign matrix is the identity or the half-turn about one coordinate axis. If the relative twist has square different from the identity, both ends require half-turns.

For the two-height criterion, H comprises the following hypotheses. At each height (Dₙ⁻¹Bₙ)²≠1, Dₙ=MₙSₙ⁻¹ and Bₙ=MₙSₙ, with proper rotations Mₙ and Sₙ. The half-angle matrix Sₙ fixes the first coordinate and acts on its perpendicular plane by the block with rows (cₙ,−zₙ) and (zₙ,cₙ), The block belongs to SO(3), so its tangent row has cₙ²+zₙ²=1. The nondegenerate relative twist forces zₙ≠0. Put R=M₀⁻¹M₁. Every unit tangent vector v satisfies vᵀRv≠0. Its tangent block has rows (1−2(X²+Z²), 2(YZ−sX)) and (2(YZ+sX), 1−2(X²+Y²)). These four relations suffice, in particular for quaternion coordinates (s,X,Y,Z) of R.

**Theorem 1.2 (The two-height mounting criterion when the tangent-plane quadratic form has no unit zero).**

$$H \implies ((\exists F,G \in SO(3): E_{0}(F,G)=E_{1}(F,G)=0) \iff \lvert2sX\rvert \le Y^{2}+Z^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/TransportTableSigns.shared_mounting_quaternion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Writing H(v)=2vvᵀ−I for the half-turn about a unit axis v, the half-angle factorization gives H(Mₙᵀw)=SₙH(v)Sₙ. Tracing this identity forces 4zₙ²v₁²=0. Thus the input line is tangent and Mₙ sends it to the selected output line. The columns selected from one proper mounting are equal lines or orthogonal. Nonvanishing vᵀRv rules out one equal pair at one endpoint with an orthogonal pair at the other. Two orthogonal tangent directions and their orthogonal images can be completed by cross products to two actual proper frames.

In tangent coordinates (u,v) and (−v,u), output orthogonality is a binary quadratic. Its discriminant is 4[(Y²+Z²)²−(2sX)²]. A real homogeneous quadratic has a nonzero null direction exactly at nonnegative discriminant, including a double root. A shared mounting exists at equality.

For a detector illustration take S at each height with (c,z)=(3/5,4/5), M₀=I and M₁ rotating the tangent plane with cosine 7/25 and sine 24/25. The midpoint quaternion (4/5,3/5,0,0) violates the inequality, so every mounting distinguishes at least one height, while the unmounted first-height tables agree. With M₀=M₁=I, the same two half-angle matrices give identical squared tables at both heights in the identity mounting. The nonvanishing condition also covers negative tangent forms. For quaternion (3/5,4/5,0,0) the form equals −7/25 on every unit tangent vector. The observed experiment is described at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7302879263.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TransportTableSigns.shared_mounting_quaternion_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TransportTableSigns.squared_table_iff_endpoint_signs`
