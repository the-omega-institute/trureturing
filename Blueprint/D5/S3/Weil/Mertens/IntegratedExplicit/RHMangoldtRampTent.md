# Exact midpoint response of a normalized ramp

## Abstract

A weighted midpoint excess has an exact local response for each ramp.

**Theorem 1.1 (Exact weighted midpoint excess).**

$$\forall p \in \mathbb{R},\; \forall q \in \mathbb{R},\; \forall y \in \mathbb{R},\; \forall x \in \mathbb{R},\; \operatorname{E}\left(p, q, x, y\right) = \operatorname{T}\left(p, q, y, x\right) + \operatorname{max}\left(0 - \operatorname{max}\left(p \cdot x - q \cdot y, p \cdot y - q \cdot x\right), 0\right) + \operatorname{max}\left(0 - \left(p + q\right), 0\right) \cdot \operatorname{abs}\left(x - y\right) \land \left(\left(\forall z \in \mathbb{R},\; \operatorname{E}\left(p, q, z, y\right) = \operatorname{T}\left(p, q, y, z\right)\right) \Leftrightarrow \left(0 \le p \land \left(0 \le q \land 0 \le (p - q) \cdot y\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent.ramp_midpoint_excess_and_uniform_domain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary real p, q, y and x, write A=px−qy, B=py−qx, s=p+q and z=x−y. Write u₊=max(u,0) and T(p,q,y,x)=min(A,B)₊. The excess E(p,q,x,y) is A₊+(−B)₊−s z₊. Its pointwise difference from T is the sum (−max(A,B))₊ + (−s)₊ |z|.

For fixed p,q,y the excess equals the tent at every real observation exactly when p and q are nonnegative and (p−q)y≥0. At x=y both affine values equal (p−q)y. To the right the first has slope p, and to the left the second has slope −q. A negative p or q eventually violates the equality on its respective half-line. Conversely the three inequalities keep the appropriate affine value nonnegative on each half-line. For p=1,q=2,y=−1 the identity holds for every x and both sides equal one at x=−1.

At a single x the nonnegative corrections vanish exactly when max(A,B)≥0 and either s≥0 or x=y. For p=2,q=1,y=1 the excess is zero at x=1/2 and x=2, and equals one at x=1.

For a positive integer n, the normalized ramp in MangoldtCriticalGap, using the weight from CompleteMangoldtLaplace, has the form Λ(n) max(exp(t/2)/n − exp(−t/2), 0). Here Λ is the von Mangoldt function. Take p = exp(|h|/2), q = exp(−|h|/2), x = exp(t/2)/n and y = exp(−t/2). After multiplication by Λ(n), the identity gives the contribution of n to the weighted midpoint excess. The two affine terms in the minimum are positive exactly when exp(t−|h|) < n < exp(t+|h|). The weighted contribution is positive precisely for prime powers in this open interval and vanishes at either endpoint. For h = 0 the interval is empty and every contribution vanishes.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent.ramp_midpoint_excess_and_uniform_domain`
