# Right factors of prime norm

## Abstract

A prime divides the norm of an integer quaternion exactly when the quaternion has a right factor of that norm with integer coordinates.

A quaternion is a sum $a+bi+cj+dk$, where $i^{2}=j^{2}=k^{2}=-1$ and $ij=k=-ji$. Its norm $\operatorname{N}(q)=a^{2}+b^{2}+c^{2}+d^{2}$ is multiplicative. The set $\mathbb{H}(\mathbb{Q})$ consists of the quaternions with rational coordinates and $\mathbb{H}(\mathbb{Z})$ of those with integer coordinates.

For ordinary integers a prime factor of the norm of a Gaussian integer need not be the norm of a factor. The norm of $3$ is $9$, but no Gaussian integer has norm $3$. Quaternions have enough elements to avoid this. By the theorem of Lagrange every natural number is a sum of four squares, so every prime is the norm of an integer quaternion.

**Theorem 1.1 (Prime factors of the norm are norms of right factors).**

$$\begin{aligned}&\forall (l : \mathbb{N})(z : \mathbb{H}(\mathbb{Z})),\;\operatorname{prime}(l) \Rightarrow\\&\quad (l \mid \operatorname{N}(z) \Leftrightarrow (\exists (y, w : \mathbb{H}(\mathbb{Z})),\;\operatorname{N}(w)=l \land z=yw))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* António Machiavelo, Luís Roçadas (2026). *Some connections between the arithmetic and the geometry of Lipschitz integers*. DOI: [10.1353/mpr.2026.a991766](https://doi.org/10.1353/mpr.2026.a991766). URL: <https://arxiv.org/abs/1201.5817>.

*Acknowledgement.* Lee M. Goswick, Emil W. Kiss, Gábor Moussong, Nándor Simányi (2012). *Sums of squares and orthogonal integral vectors*. DOI: [10.1016/j.jnt.2011.07.001](https://doi.org/10.1016/j.jnt.2011.07.001). URL: <https://arxiv.org/abs/0806.3943v2>.

*Commentary.*

For an odd prime that does not divide $z$ this is a theorem of Pall, On the arithmetic of quaternions, Theorem 1. The statement here includes the prime $2$ and the primes that divide $z$.

For $z=1+2i+2j+2k$ and $l=13$ one can take $w=z$ and $y=1$. For $z=3$ and $l=3$ the factorisation $3=(1-i-j)(1+i+j)$ has the right factor $1+i+j$ of norm $3$.

Both factors have integer coordinates. In the larger ring of quaternions whose coordinates are all integers or all halves of odd integers the statement is a classical consequence of division with remainder. It is Lemma 2.5 of Goswick, Kiss, Moussong and Simányi, Sums of squares and orthogonal integral vectors, for a prime that does not divide $z$.

Modulo $l$ the quaternion $z$ acts as a singular matrix. Counting the integer quaternions with small coordinates gives two different ones with the same product with $z$ modulo $l$. Their difference $x$ satisfies $zx=ly$ with an integer quaternion $y$, and its norm is $l$, $2l$ or $3l$. Factors of norm $2$ and $3$ are then split off by congruences, and a quaternion of norm $l$ remains.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff`
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration](AxisGeneration.md)
- Dependency: [D5/S3/Geometry/Rotations/RationalAxisProducts/ProjectiveQuaternions](ProjectiveQuaternions.md)
