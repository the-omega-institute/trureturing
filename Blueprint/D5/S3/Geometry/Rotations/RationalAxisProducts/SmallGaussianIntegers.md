# Residues as quotients of small Gaussian integers

## Abstract

Modulo a prime for which the residue of -1 is a square, every nonzero residue is a quotient of a Gaussian integer by its conjugate, where the norm of the integer has only smaller prime factors.

Let $p$ be a prime number for which $-1$ has a square root $s$ among the residues modulo $p$. These are the prime $2$ and the primes that leave remainder $1$ on division by $4$. A Gaussian integer $A+Bi$ is sent to the residue $A+Bs$ and its conjugate $A-Bi$ to $A-Bs$. The product of the two residues is $A^{2}+B^{2}$ modulo $p$.

Every nonzero residue $t$ is a quotient $(A+Bs)/(A-Bs)$ for some integers $A$ and $B$, because the two factors can be prescribed separately. It is less clear how small $A^{2}+B^{2}$ can be made. The theorem says that all prime factors of $A^{2}+B^{2}$ can be kept below $p$, so a problem at the prime $p$ is passed on to smaller primes.

**Theorem 1.1 (Quotients of small Gaussian integers).**

$$\begin{aligned}&\forall (p : \mathbb{N})(s, t : \mathbb{Z}/p\mathbb{Z}),\\&\quad \operatorname{prime}(p) \land s^{2}=-1 \land t \neq 0 \Rightarrow\\&\quad \exists (A, B : \mathbb{Z}),\;A-Bs \neq 0 \land \frac{A+Bs}{A-Bs}=t\\&\quad \quad \land (\forall (l : \mathbb{N}),\;\operatorname{prime}(l) \land l \mid A^{2}+B^{2} \Rightarrow l<p \land l \operatorname{mod} 4 \neq 3)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers.exists_small_gaussian_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quotient is formed in the field $\mathbb{Z}/p\mathbb{Z}$. For $p=5$ and $s=2$ the pair $A=1$, $B=1$ gives $3/(-1)=2$ and has $A^{2}+B^{2}=2$. The powers of this quotient are the four nonzero residues modulo $5$, and they are represented by the powers of $1+i$ up to common factors.

The quotients obtained from integers with the stated property form a subgroup $D$ of the nonzero residues. Suppose that $t$ is not in $D$. The pairs $(A, B)$ with $A+Bs=t(A-Bs)$ form a planar lattice of area $p$. Its shortest nonzero vector satisfies $A^{2}+B^{2} \leq 2p/\sqrt{3}$. Since $t$ is not in $D$, the norm of this vector must be a prime larger than $p$ and smaller than $7p/6$.

At least half of the nonzero residues would then need such a prime, and each prime serves only a bounded number of residues. The interval contains too few integers that can be prime. Hence $D$ is the whole group. The primes $5$ and $13$ are treated by hand, and for $p=2$ the only nonzero residue is $1$.

The last condition excludes prime factors that leave remainder $3$. It holds because the vector is not a multiple of a smaller one, and a sum of two coprime squares has no such factor.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers.exists_small_gaussian_quotient`
