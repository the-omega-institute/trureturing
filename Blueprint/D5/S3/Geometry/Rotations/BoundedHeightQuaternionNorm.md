# Integer quaternion products without a common factor

## Abstract

Powers of a primitive integer quaternion acquire a common factor at the second power or never, and this gives the greatest norm of a product of quaternions of bounded height.

An integer quaternion q = w + x i + y j + z k is called primitive, written Prim(q), when the only common divisors of w, x, y and z are 1 and -1. Its real part is Re(q) = w and its norm is N(q) = w² + x² + y² + z². The zero quaternion is not primitive.

**Theorem 1.1 (When a power is primitive).**

$$\forall q\in \mathbb{H}(\mathbb{Z}), \forall n\in \mathbb{N}, (\operatorname{Prim}(q^{n}) \Leftrightarrow n=0 \lor (\operatorname{Prim}(q) \land (n=1 \lor \operatorname{gcd}(2\operatorname{Re}(q),N(q))=1)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/BoundedHeightQuaternionNorm.primitive_pow_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here gcd(2Re(q), N(q)) = 1 means that these two integers are coprime. For primitive q the following are therefore equivalent: every power of q is primitive; the square of q is primitive; 2Re(q) and N(q) are coprime. If they are not coprime, every power from the second on has a common factor.

The proof uses q² = 2Re(q) q - N(q). It gives, by induction, that q^(n+1) and (2Re(q))^n q have coordinates congruent modulo every divisor of N(q). Let p be a prime dividing N(q). If p divides 2Re(q), then p divides every coordinate of q² and hence of all higher powers. If p does not divide 2Re(q) and divides every coordinate of a power, it divides every coordinate of q. A prime that does not divide N(q) cannot divide every coordinate of a power, since its square would divide N(q)^n.

Primitivity alone does not suffice: the quaternion 1 + i is primitive, and its square is 2i. Here 2Re(q) = N(q) = 2.

**Theorem 1.2 (The greatest norm at bounded height).**

$$\begin{aligned}\forall M\in \mathbb{Z}, 2\leq M \Rightarrow \forall n\in \mathbb{N},\\\operatorname{Prim}(e(M)^{n}) \land N(e(M)^{n})=(4M^{2}-2M+1)^{n} \land\\(4M^{2}-2M+1)^{n}=\operatorname{max}\{N(q)\mid q\in \mathbb{H}(\mathbb{Z}), \operatorname{Prim}(q), \exists c\in \mathbb{Z}, \exists s:\{i\in \mathbb{N}\mid 1\leq i\leq n\}\to \mathbb{H}(\mathbb{Z}),\\(\forall i, \operatorname{Step}(M,s(i))) \land \prod_{i=1}^{n} s(i)=c q\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/BoundedHeightQuaternionNorm.isGreatest_normSq_reduced_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here e(M) is the quaternion M + M i + M j + (M - 1) k, and Step(M,s) says that s is primitive and that its four coordinates have absolute value at most M. The product of the s(i) is taken in the order i = 1, ..., n, and the empty product is 1. So the set consists of the norms of all primitive q that remain when the common factor c is removed from a product of n such steps.

For the upper bound, if M divided all four coordinates of a step, the step would not be primitive, because M is at least 2. So one coordinate has absolute value at most M - 1, and the norm of the step is at most 3M² + (M - 1)² = 4M² - 2M + 1. Norms multiply, so c² N(q) is at most the n-th power of this number, and c is not zero because no step is zero.

The bound is attained because e(M) loses nothing: twice its real part is 2M, its norm is 2M(2M - 1) + 1, and these are coprime. By the preceding theorem every power of e(M) is primitive, so its norm is not reduced.

The hypothesis that M is at least 2 is needed: for M = 1 the quaternion 1 + i + j + k is a step of norm 4, while 4M² - 2M + 1 = 3.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/BoundedHeightQuaternionNorm.isGreatest_normSq_reduced_product`
- Truth anchor: `D5/S3/Geometry/Rotations/BoundedHeightQuaternionNorm.primitive_pow_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/ShortIntegerProbes](../../Quantum/AURICOmega/ProjectiveDepth/ShortIntegerProbes.md)
