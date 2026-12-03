# Uniform relative retention

## Abstract

Local progress and a contracting defect give one explicit positive relative lower bound for every natural horizon.

Let 0<a<=1, 0<h<=1, 0<=q<1, tau<=1 and K>=0. Choose a real m and a natural M with 1<M*m. This inequality already implies m>0. Set C=a^(M+1)*h*exp(-K*sqrt(1-tau)/(a*(1-sqrt(q)))). The same C works for all admissible real sequences H and t.

**Theorem 1.1 (Lower bound after entry).**

$$\forall a:\mathbb{R}, \forall q:\mathbb{R}, \forall tau:\mathbb{R}, \forall K:\mathbb{R}, \forall H:\mathbb{N}\to\mathbb{R}, \forall t:\mathbb{N}\to\mathbb{R}, (\left(\left(\left(\left(\left(\left(\left(0<a \land 0\leq q<1\right) \land tau\leq 1\right) \land 0\leq K\right) \land \forall n:\mathbb{N}, 0<\operatorname{H}\left(n\right)\right) \land \forall n:\mathbb{N}, a \operatorname{H}\left(n\right)\leq \operatorname{H}\left(n+1\right)\right) \land \forall n:\mathbb{N}, tau\leq \operatorname{t}\left(n\right) \Rightarrow 1-\operatorname{t}\left(n+1\right)\leq q(1-\operatorname{t}\left(n\right))\right) \land \forall n:\mathbb{N}, tau\leq \operatorname{t}\left(n\right) \Rightarrow \operatorname{H}\left(n\right)-\operatorname{H}\left(n+1\right)\leq K \sqrt{1-\operatorname{t}\left(n\right)} \operatorname{H}\left(n\right)\right) \land tau\leq \operatorname{t}\left(0\right)) \Rightarrow \forall n:\mathbb{N}, \operatorname{H}\left(0\right) \exp(\frac{-K \sqrt{1-tau}}{a(1-\sqrt{q})})\leq \operatorname{H}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/UniformRelativeRetention.tail_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0, 0<=q<1, tau<=1 and K>=0, suppose every H(n)>0, a*H(n)<=H(n+1), and t(0)>=tau. Whenever t(n)>=tau assume 1-t(n+1)<=q*(1-t(n)) and H(n)-H(n+1)<=K*sqrt(1-t(n))*H(n). Then H(0)*exp(-K*sqrt(1-tau)/(a*(1-sqrt(q))))<=H(n) for every n. Defect contraction preserves t>=tau, including overshoots. The square-root defects are bounded by a geometric sequence, and discrete Gronwall applied to reciprocal heights gives the estimate.

**Theorem 1.2 (An explicit coefficient independent of the entrance time).**

$$\forall a:\mathbb{R}, \forall h:\mathbb{R}, \forall q:\mathbb{R}, \forall tau:\mathbb{R}, \forall K:\mathbb{R}, \forall m:\mathbb{R}, \forall M:\mathbb{N}, \forall C:\mathbb{R}, C=a^{M+1} h \exp(\frac{-K \sqrt{1-tau}}{a(1-\sqrt{q})}) \Rightarrow \left((\left(\left(\left(\left(0<a\leq 1 \land 0<h\leq 1\right) \land 0\leq q<1\right) \land tau\leq 1\right) \land 0\leq K\right) \land 1<M m) \Rightarrow (0<C\leq 1 \land \forall H:\mathbb{N}\to\mathbb{R}, \forall t:\mathbb{N}\to\mathbb{R}, (\left(\left(\left(\left(0<\operatorname{H}\left(0\right)\leq 1 \land \forall n:\mathbb{N}, a \operatorname{H}\left(n\right)\leq \operatorname{H}\left(n+1\right)\leq \operatorname{H}\left(n\right)\right) \land \forall n:\mathbb{N}, \operatorname{H}\left(n\right)\leq h \Rightarrow 0\leq \operatorname{t}\left(n\right)\right) \land \forall n:\mathbb{N}, (\operatorname{H}\left(n\right)\leq h \land \operatorname{t}\left(n\right)<tau) \Rightarrow \operatorname{t}\left(n\right)+m\leq \operatorname{t}\left(n+1\right)\right) \land \forall n:\mathbb{N}, (\operatorname{H}\left(n\right)\leq h \land tau\leq \operatorname{t}\left(n\right)) \Rightarrow 1-\operatorname{t}\left(n+1\right)\leq q(1-\operatorname{t}\left(n\right))\right) \land \forall n:\mathbb{N}, (\operatorname{H}\left(n\right)\leq h \land tau\leq \operatorname{t}\left(n\right)) \Rightarrow \operatorname{H}\left(n\right)-\operatorname{H}\left(n+1\right)\leq K \sqrt{1-\operatorname{t}\left(n\right)} \operatorname{H}\left(n\right)) \Rightarrow \forall n:\mathbb{N}, C \operatorname{H}\left(0\right)\leq \operatorname{H}\left(n\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/UniformRelativeRetention.uniform_relative_retention` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume 0<H(0)<=1 and a*H(n)<=H(n+1)<=H(n). Only inside H(n)<=h is the progress variable required to be nonnegative. In that region, t increases by at least m while t<tau. Once t>=tau, the defect satisfies 1-t(n+1)<=q*(1-t(n)), and the relative height loss is at most K*sqrt(1-t(n)). The conclusion is 0<C<=1 and C*H(0)<=H(n) at every natural n.

Positivity of every H(n) follows from the one-step lower bound. In the small-height region, avoiding t>=tau for M steps would give t(M)>=M*m>1>=tau. Thus the contracting region is reached within M steps. The sum of square-root defects after entry is bounded by sqrt(1-tau)/(1-sqrt(q)). Applying the discrete Gronwall inequality to the reciprocal heights gives the exponential factor in C. The preceding at most M steps contribute the factor a^M.

The first entrance into H<=h may occur arbitrarily late. If it occurs after time zero, the preceding height exceeds h and the next height is at least a*h. Since H(0)<=1, this transfers the local estimate with the additional relative factor a*h. If the initial height is already small, the local estimate is stronger; before any entrance the height itself supplies the claimed bound.

No global upper bound on t is assumed. The standard real square root is zero on negative arguments, so overshoots beyond one remain in scope. The boundary cases q=0, tau=1 and a=1 are included. Applications to matrix iterations must separately establish these scalar hypotheses for their actual state trajectories.

## References

- Truth anchor: `D5/S1/Dynamics/UniformRelativeRetention.tail_lower`
- Truth anchor: `D5/S1/Dynamics/UniformRelativeRetention.uniform_relative_retention`
