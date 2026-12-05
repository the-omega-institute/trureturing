# Root limits of the pendant theta evaluation

## Abstract

The positive-index difference-of-powers roots accumulate exactly on the equimodular locus and at minus one.

**Definition 1.1 (The complex evaluation).**

$$\forall (n: \mathbb{N}) (z: \mathbb{C}), \operatorname{rootValue}\left(n, z\right)=z^{2}(1+z)^{2}((1+z)^{2n}-(1+2z)^{n})$$

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.rootValue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The evaluation is defined for every natural n and complex z, with both powers in the difference taken at natural exponents.

**Theorem 1.2 (Every positive-index root belongs to the locus).**

$$\forall (n: \mathbb{N}) (z: \mathbb{C}), 0<n \Rightarrow \operatorname{rootValue}\left(n, z\right)=0 \Rightarrow z=-1 \lor \left\lVert 1+z \right\rVert^{2}=\left\lVert 1+2z \right\rVert$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.root_mem_locus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factors outside the difference account for the roots 0 and −1. The point 0 already satisfies the equimodular equality. At any other root the difference of powers vanishes. Taking moduli gives equal nth powers of two nonnegative real numbers, which are equal because n is positive.

**Theorem 1.3 (Limits of positive-index roots).**

$$\begin{aligned}\forall (z: \mathbb{C}) (m: \mathbb{N} \to \mathbb{N}) (r: \mathbb{N} \to \mathbb{C}),\\(\forall (k: \mathbb{N}), 0<m\left(k\right)) \Rightarrow (\forall (k: \mathbb{N}), \operatorname{rootValue}\left(m\left(k\right), r\left(k\right)\right)=0) \Rightarrow \operatorname{Tendsto}\left(r, atTop, \operatorname{nhds}\left(z\right)\right) \Rightarrow z=-1 \lor \left\lVert 1+z \right\rVert^{2}=\left\lVert 1+2z \right\rVert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.limit_mem_locus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equimodular equality defines a closed subset of the complex plane by continuity of both moduli. Its union with the singleton {−1} is closed. Each term is in the union by the positive-index inclusion, so the complex limit lies there as well. The indices only need to be positive at each term.

**Theorem 1.4 (A convergent root sequence at every successive index).**

$$\forall (z: \mathbb{C}), \left\lVert 1+z \right\rVert^{2}=\left\lVert 1+2z \right\rVert \Rightarrow \exists (r: \mathbb{N} \to \mathbb{C}), (\forall (k: \mathbb{N}), \operatorname{rootValue}\left(k+1, r\left(k\right)\right)=0) \land \operatorname{Tendsto}\left(r, atTop, \operatorname{nhds}\left(z\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.locus_root_sequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The point 0 is approached by the constant zero sequence. At any other point z on the equimodular locus, the quotient w = (1 + z)²/(1 + 2z) is defined, has modulus one and differs from 1. Choose uₖ converging to w with uₖ raised to k + 1 equal to 1. Writing c = z + 1 − w gives c² = w(w − 1), which is nonzero. The principal complex square root of uₖ(uₖ − 1)/c² tends to 1. Adding uₖ − 1 to c times that square root gives r(k), which tends to z and satisfies (1 + r(k))² = uₖ(1 + 2r(k)). Raising this relation to k + 1 makes the difference of powers vanish.

**Theorem 1.5 (The full finite root-limit set).**

$$\begin{aligned}\forall (z: \mathbb{C}),\\(\exists (m: \mathbb{N} \to \mathbb{N}) (r: \mathbb{N} \to \mathbb{C}), \operatorname{StrictMono}\left(m\right) \land\\(\forall (k: \mathbb{N}), 0<m\left(k\right)) \land (\forall (k: \mathbb{N}), \operatorname{rootValue}\left(m\left(k\right), r\left(k\right)\right)=0) \land \operatorname{Tendsto}\left(r, atTop, \operatorname{nhds}\left(z\right)\right)) \iff z=-1 \lor \left\lVert 1+z \right\rVert^{2}=\left\lVert 1+2z \right\rVert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.root_limits_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every convergent sequence of roots at strictly increasing positive indices has its limit in the stated union. Conversely, use the indices k + 1 throughout. At −1 take the constant sequence −1. At each point satisfying the equimodular equality, take the sequence furnished for the successive positive indices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.limit_mem_locus`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.locus_root_sequence`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.rootValue`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.root_limits_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/RootLimits.root_mem_locus`
