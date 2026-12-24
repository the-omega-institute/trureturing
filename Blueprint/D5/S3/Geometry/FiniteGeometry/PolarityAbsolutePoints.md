# Absolute points of polarities of finite projective planes

## Abstract

A polarity of a projective plane of order n has n+1 absolute points when n is not a square, and s^2+1+2ks with 0 <= 2k <= s^2-s when n = s^2.

**Theorem 1.1 (The number of absolute points).**

$$\begin{aligned}&\forall (P L:Type) [\operatorname{Membership}\left(P, L\right)] [\operatorname{ProjectivePlane}\left(P, L\right)] [\operatorname{Finite}\left(P\right)] (\varphi:P\to L),\\&(\forall p q:P, p\in \varphi(q)\implies q\in \varphi(p))\implies\\&(\neg \operatorname{IsSquare}\left(\operatorname{order}\left(P, L\right)\right)\implies \operatorname{card}\left(\{p:P\mid p\in \varphi(p)\}\right)=\operatorname{order}\left(P, L\right)+1) \land\\&\forall s:\mathbb{N}, \operatorname{order}\left(P, L\right)=s^2\implies \exists k:\mathbb{N},\\&\quad \operatorname{card}\left(\{p:P\mid p\in \varphi(p)\}\right)=s^2+1+2ks \land 2k+s\leq s^2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints.absolute_point_count` (`✓ std3`). ∎

*Citation.* Reinhold Baer (1946). *Polarities in finite projective planes*. DOI: [10.1090/S0002-9904-1946-08506-7](https://doi.org/10.1090/S0002-9904-1946-08506-7).

*Commentary.*

Let phi assign a line to every point so that p lies on phi(q) only if q lies on phi(p). A point is absolute when it lies on its own line. The theorem lists the possible numbers of absolute points in terms of the order n of the plane. In particular there are at least n+1 of them and at most n*sqrt(n)+1, and their number is 1 modulo every prime divisor of n.

Symmetry alone makes phi injective. If phi(p)=phi(q) with p and q distinct, every point r of that line has phi(r) equal to the line m joining p and q. For any point x, the line phi(x) meets phi(p) in some r, so x lies on phi(r)=m, and m would contain every point. A plane with finitely many points has finitely many lines, so phi is a bijection.

Let A be the matrix with entry 1 at (p,q) when p lies on phi(q) and 0 otherwise, and let J be the all-one matrix. Two distinct lines meet in one point and every line has n+1 points, so A*A = n*I+J, while A*J = J*A = (n+1)*J. With s a square root of n, adding a suitable multiple of J to A gives a matrix B with B*B = n*I. Then (I+B/s)/2 is idempotent, its trace is its rank, and the trace of A equals n+1+2ks for an integer k. The trace of A is the number a of absolute points. If n is not a square then s is irrational, which forces k=0.

For n=s^2 it remains to bound k. The number a is not zero, since otherwise s would divide 1. On a line phi(z) that is not absolute, sending p to the common point of phi(p) and phi(z) is an involution whose fixed points are the absolute points on the line, so the number of these has the parity of n+1. An absolute line carries only one absolute point. For even n every line therefore carries an absolute point, and counting along the n+1 lines through a point that is not absolute gives a >= n+1. For odd n the n further lines through an absolute point each carry a second one, which again gives a >= n+1. Hence k >= 0.

For the upper bound, let x(z) be the number of absolute points on phi(z). Over the n^2+n+1-a lines that are not absolute, the sum of x is a*n and the sum of its squares is a*(a+n-1). The Cauchy--Schwarz inequality gives (a-1)^2 <= n^3, that is 2k+s <= s^2.

The hypotheses are needed. Every finite projective plane has a bijection from its points to its lines with no point on its own line, so symmetry cannot be dropped. For the triangle, whose three lines have two points each, sending a vertex to the opposite side is symmetric without absolute points, so the defining configuration of a projective plane cannot be dropped. The real projective plane with orthogonality has a symmetric map without absolute points, so finiteness cannot be dropped. These three examples are checked in the Lean source.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints.absolute_point_count`
