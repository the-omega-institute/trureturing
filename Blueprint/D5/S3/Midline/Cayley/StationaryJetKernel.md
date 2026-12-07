# The exact stationary-jet fiber

## Abstract

The stationary numerator determines an exact local fiber modulo a root-power ideal without a regular-node assumption.

**Theorem 1.1 (All stationary jets and all zero orders).**

Lean statement: `D5/S3/Midline/Cayley/StationaryJetKernel.stationary_ideal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Midline/Cayley/StationaryJetKernel.stationary_ideal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a field of characteristic zero, let P be a nonzero polynomial over K, let H be any polynomial, and let ell be a natural number. Write m for the multiplicity of zero as a root of P, and set s=(ell+1)-m using natural subtraction. Then X to the power ell divides H'P-HP' if and only if there is a scalar c in K such that X to the power s divides H-cP. The exponent is max(ell+1-m,0); subtracting before adding one would give a different statement when m exceeds ell. There is no nonvanishing assumption on P at zero.

Choose c to be the coefficient of H at degree m divided by the nonzero coefficient of P at that degree. The difference D=H-cP has zero coefficient at degree m. If D is nonzero, its order d differs from m. Factor D=X to the power d times A and P=X to the power m times B, where both A and B have nonzero constant coefficient. Multiplying the stationary numerator by X gives X to the power d+m times ((d-m)AB+X(A'B-AB')). Characteristic zero makes d-m nonzero in K. The final factor therefore has nonzero constant coefficient, and the stationary numerator has order exactly d+m-1. Its divisibility by X to the power ell is precisely the required inequality s<=d. The zero difference is immediate.

Conversely, subtracting any constant multiple of P leaves H'P-HP' unchanged. If X to the power s divides this difference and X to the power m divides P, differentiation reduces each available root power by at most one. Since ell+1<=s+m, each of the two products in the stationary numerator is divisible by X to the power ell. This also covers s=0, m=0 and ell=0 without assigning an order to the zero polynomial.

The field and characteristic assumptions have distinct roles. Over the integers, P=2 and H=1 at ell=0 would require a scalar c with 1=2c. In positive characteristic p, P=1 and H=X to the power p have zero stationary numerator, but no scalar c makes H-c divisible by X to the power p+1. The nonzero denominator hypothesis is also needed: for P=0 and H=1 the left side always holds while the right side fails.

At a regular node, m=0 and the criterion reads H=cP modulo X to the power ell+1. For two nonvanishing denominator polynomials P and Q, put H=Q-P. The difference of their logarithmic derivatives is (H'P-HP')/(PQ); the denominator is a local unit. Thus the criterion describes the complete ambiguity in consecutive ordinary resolvent-trace jets. At a singular node it is an algebraic statement about the stationary numerator; the ordinary resolvent is undefined there. Translation replaces zero by an arbitrary node and X by the corresponding linear factor.

Fix a natural degree bound d and keep the coefficients of P at degrees d and above fixed. The local fiber gives the following exact application: every H of degree below d with X to the power ell dividing H'P-HP' is zero if and only if d<=s and either d<=m or some coefficient of P at an index j with d<=j<s is nonzero. Both the degree restriction and the displayed coefficient interval are essential. This statement allows d=0 and ell=0 and does not require P to be regular at zero.

For necessity, if s<d, the nonzero monomial H=X to the power s is permitted and lies in the stationary fiber with c=0. Next assume d<=s, m<d and every coefficient of P from degree d through s-1 vanishes. Let T be the truncation of P to degrees below d. Its coefficient at m is nonzero, and T-P is divisible by X to the power s, so T is a second explicit nonzero ambiguity. Conversely, if d<=s, the congruence H=cP fixes every coefficient of H below d. When d<=m these coefficients vanish. When a nonzero coefficient of P occurs at some d<=j<s, the zero coefficient of H at j forces c=0. Either condition therefore forces H=0. The degree-zero bound admits only H=0. Outside the nonzero-denominator theorem, P=0 makes every stationary numerator zero, so bounded injectivity holds exactly at d=0.

For P nonzero and 0<d<=degree P, let q be the first index at or above d with nonzero coefficient of P. The least observation count ell is d+m-1 when d<=m, and q+m when m<d. In the first branch the criterion is s>=d; in the second it is s>q. At every smaller count one of the explicit ambiguities survives. If P is nonzero and degree P<d, the nonzero perturbation H=P survives at every count. Thus the first visible fixed coefficient, in addition to the root multiplicity, determines the sharp threshold.

For a finite Hermitian operator G, use P(t)=det(tI+G), with one unit of weight for each eigenvalue copy. A perturbation H=Q-P of degree below d preserves all determinant coefficients at degrees d and above. At a real node a where both P and Q are nonzero, translate t=a+u. The difference of their logarithmic derivatives has stationary numerator H'P-HP' and the local-unit denominator PQ. Thus ell consecutive ordinary resolvent-trace jets, of derivative orders zero through ell-1, agree exactly when this numerator is divisible by u to the power ell. For G positive semidefinite and a>0, all coefficients of the translated P through its degree are strictly positive. Hence m=0 and q=d, and exactly d jets suffice for 1<=d<=dim G in the unrestricted polynomial class. Realization of a competing polynomial by another positive operator is an additional condition.

For monic P and Q of degree n>=2 with the same trace coefficient tau, their difference has degree below d=n-1. At the trace-centroid node a=-tau/n the translated coefficient at n-1 is zero, while the coefficient at n is one. At a regular centroid the least count is n. At a singular centroid with m<n-1 it is n+m, and the observations are algebraic stationary coefficients because the ordinary resolvent is undefined. The only remaining centered monic case is P(a+u)=u to the power n; its multiplicity is m=n and its least count is 2n-2, from the other branch. This endpoint cannot be assigned the formula n+m.

The criterion is compatible with the metric conversion in the finite theta Gram dictionary. If the target metric changes by a positive factor and the determinant polynomials transform as Pnew(u)=rho to the power minus n times Pold(rho u), use the same transformation for H. Every coefficient at degree j gains the factor rho to the power j-n. Root orders, coefficient gaps and root-power divisibility are preserved, so both the stationary fiber and the sharp minimum count are transported at corresponding nodes. In the finite Gram setting with the source metric fixed and Gnew=Gold/rho for rho>0, take anew=aold/rho. Then Pnew(anew+u)=rho to the power minus n times Pold(aold+rho times u), and the ordinary resolvent derivative of order k at anew is rho to the power k+1 times its old reading at aold. The p-adic gauge bounds and homogeneous Taylor jets of the definite unitary theta kernels remain different observations from these complex Hilbert resolvent jets. The result supplies a finite polynomial reconstruction relation; it identifies no arithmetic zeta divisor, no limiting spectral operator, and no independent proof of RH.

## References

- Truth anchor: `D5/S3/Midline/Cayley/StationaryJetKernel.stationary_ideal_iff`
