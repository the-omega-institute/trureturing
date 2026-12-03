# Normalized cumulant prefix obstruction

## Abstract

Prefix collisions obstruct every pairwise inverse exponent above one sixth for nonzero real asymmetry.

The observations C3 through C6 and their injectivity classification are those of NormalizedCumulantInjectivity. The coordinates range over all real separation and variance-difference pairs, including both signs of the nonzero parameter and a=±1.

**Theorem 1.1 (Prefix collisions and a sixth-order obstruction).**

$$\forall (a : \mathbb{R}), (a \neq 0) \to (\forall (rho : \mathbb{R}), (0 < rho) \to (\forall (alpha : \mathbb{R}), (\frac{1}{6} < alpha) \to (\forall (C : \mathbb{R}), (0 < C) \to (\exists (d : \mathbb{R}), \exists (e : \mathbb{R}), \exists (\delta : \mathbb{R}), \exists (gamma : \mathbb{R}), (\operatorname{abs}\left(d\right) < rho) \land ((\operatorname{abs}\left(e\right) < rho) \land ((\operatorname{abs}\left(\delta\right) < rho) \land ((\operatorname{abs}\left(gamma\right) < rho) \land ((d \neq e) \land ((\left(C_{3}\right)\left(a, d, \delta\right) = \left(C_{3}\right)\left(a, e, gamma\right)) \land ((\left(C_{4}\right)\left(a, d, \delta\right) = \left(C_{4}\right)\left(a, e, gamma\right)) \land ((\left(C_{5}\right)\left(a, d, \delta\right) = \left(C_{5}\right)\left(a, e, gamma\right)) \land ((0 < \operatorname{abs}\left(\left(C_{6}\right)\left(a, d, \delta\right) - \left(C_{6}\right)\left(a, e, gamma\right)\right)) \land (C \cdot (\operatorname{abs}\left(\left(C_{6}\right)\left(a, d, \delta\right) - \left(C_{6}\right)\left(a, e, gamma\right)\right))^{alpha} < \operatorname{abs}\left(d - e\right))))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/NormalizedCumulantPrefixObstruction.prefix_sixth_order_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real a≠0, every radius rho>0, every real exponent alpha>1/6, and every C>0, there are real d,e,delta,gamma whose four absolute values are strictly below rho, with d≠e, equal C3, C4, C5 observations, and a strictly positive sixth discrepancy kappa. These same inputs satisfy C kappa^alpha<|d−e|. The real power has a strictly positive base. Both signs of a and a=±1 are included.

The theorem prefix_collision supplies real d0,e0,delta0,gamma0 with separation difference two and identical C3,C4,C5. If their sixth observations also coincided, phi_injective_iff would force d0=e0. Thus kappa0=|C6(a,d0,delta0)−C6(a,e0,gamma0)| is strictly positive.

Let beta=6alpha−1>0, M=1+|d0|+|e0|+|delta0|+|gamma0|, b=(C kappa0^alpha)⁻¹, and t=min(1/2,rho/(2M),b^(1/beta))>0. Use the common scaling d=td0, e=te0, delta=t²delta0, gamma=t²gamma0. The weighted identities Cj(a,tx,t²y)=t^j Cj(a,x,y) preserve the prefix equalities and give the sixth absolute discrepancy t⁶kappa0. Since t²≤t and tM≤rho/2, all four scaled coordinates have absolute value at most rho/2<rho. Moreover t^beta≤b, so C(t⁶kappa0)^alpha=t(C kappa0^alpha t^beta)≤t<2t=|d−e|. This is a pairwise obstruction for the explicit real polynomial map. A matching upper estimate, positive-variance mixture realization, density or divergence bound, and statistical rate require separate conclusions.

## References

- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantPrefixObstruction.prefix_sixth_order_obstruction`
- Dependency: [D5/S3/Analytic/Probability/NormalizedCumulantInjectivity](NormalizedCumulantInjectivity.md)
