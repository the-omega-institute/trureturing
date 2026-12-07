# Weighted relative retention

## Abstract

Quadratic loss before a threshold and a contracting defect afterwards give a uniform relative lower bound.

**Theorem 1.1 (Retention without a common entry time).**

$$\forall a:\mathbb{R}, \forall h:\mathbb{R}, \forall gamma:\mathbb{R}, \forall q:\mathbb{R}, \forall tau:\mathbb{R}, \forall L:\mathbb{R}, \forall K:\mathbb{R}, \forall S:\mathbb{R}, \forall C:\mathbb{R}, (S=\frac{L tau^{2}}{1-(gamma^{-1})^{2}}+\frac{K \sqrt{1-tau}}{1-\sqrt{q}} \land C=a h \exp(\frac{-S}{a})) \Rightarrow \left((\left(\left(\left(\left(\left(0<a\leq 1 \land 0<h\leq 1\right) \land 1<gamma\right) \land 0\leq q<1\right) \land tau\leq 1\right) \land 0\leq L\right) \land 0\leq K) \Rightarrow (0<C\leq 1 \land \forall H:\mathbb{N}\to\mathbb{R}, \forall t:\mathbb{N}\to\mathbb{R}, (\left(\left(\left(\left(\left(0<\operatorname{H}\left(0\right)\leq 1 \land \forall n:\mathbb{N}, a \operatorname{H}\left(n\right)\leq \operatorname{H}\left(n+1\right)\leq \operatorname{H}\left(n\right)\right) \land \forall n:\mathbb{N}, \operatorname{H}\left(n\right)\leq h \Rightarrow 0\leq \operatorname{t}\left(n\right)\right) \land \forall n:\mathbb{N}, (\operatorname{H}\left(n\right)\leq h \land \operatorname{t}\left(n\right)<tau) \Rightarrow gamma \operatorname{t}\left(n\right)\leq \operatorname{t}\left(n+1\right)\right) \land \forall n:\mathbb{N}, (\operatorname{H}\left(n\right)\leq h \land \operatorname{t}\left(n\right)<tau) \Rightarrow \operatorname{H}\left(n\right)-\operatorname{H}\left(n+1\right)\leq L \operatorname{t}\left(n\right)^{2} \operatorname{H}\left(n\right)\right) \land \forall n:\mathbb{N}, (\operatorname{H}\left(n\right)\leq h \land tau\leq \operatorname{t}\left(n\right)) \Rightarrow 1-\operatorname{t}\left(n+1\right)\leq q(1-\operatorname{t}\left(n\right))\right) \land \forall n:\mathbb{N}, (\operatorname{H}\left(n\right)\leq h \land tau\leq \operatorname{t}\left(n\right)) \Rightarrow \operatorname{H}\left(n\right)-\operatorname{H}\left(n+1\right)\leq K \sqrt{1-\operatorname{t}\left(n\right)} \operatorname{H}\left(n\right)) \Rightarrow \forall n:\mathbb{N}, C \operatorname{H}\left(0\right)\leq \operatorname{H}\left(n\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/WeightedRelativeRetention.uniform_relative_retention` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let 0<a<=1, 0<h<=1, gamma>1, 0<=q<1, tau<=1 and L,K>=0. Set S=L*tau^2/(1-(gamma^(-1))^2)+K*sqrt(1-tau)/(1-sqrt(q)), and C=a*h*exp(-S/a). The coefficient satisfies 0<C<=1.

For arbitrary real sequences H and t assume 0<H(0)<=1 and a*H(n)<=H(n+1)<=H(n) globally. Only when H(n)<=h require t(n)>=0. There, while t(n)<tau, require gamma*t(n)<=t(n+1) and H(n)-H(n+1)<=L*t(n)^2*H(n). At or above tau require 1-t(n+1)<=q*(1-t(n)) and H(n)-H(n+1)<=K*sqrt(1-t(n))*H(n). Then C*H(0)<=H(n) for every natural n.

Put r=1/gamma. For a prefix ending at k before entry, induction gives sum_(j<=k) t(j)^2<=t(k)^2/(1-r^2): each preceding square is at most r^2 times the following square. A nonempty stopped prefix has 0<=t(k)<tau at its last index, supplying the nonnegativity of tau needed to compare their squares. An empty prefix has zero energy for every tau. Hence every stopped prefix has quadratic energy at most tau^2/(1-r^2), independently of its length and of the next value's overshoot.

Every height is positive. Write c(n)=(H(n)-H(n+1))/(a*H(n)). The one-step floor implies 1/H(n+1)<=(1+c(n))/H(n). Discrete Gronwall and the stopped quadratic estimate bound reciprocal growth before entry by exp(L*tau^2/(a*(1-r^2))). After entry, UniformRelativeRetention.tail_lower gives the factor exp(-K*sqrt(1-tau)/(a*(1-sqrt(q)))). For each finite horizon, either entry has already occurred and these two factors multiply, or the entire prefix remains below tau and its bound alone suffices.

At the first entrance j into H<=h, either j=0 or the preceding height exceeds h and H(j)>=a*h. The condition H(0)<=1 transfers the local bound with the relative factor a*h. Before that crossing, H(n)>h already implies the asserted estimate.

Angular entry need never occur: identically zero progress remains below any positive tau, and its quadratic-loss premise forces zero height loss on the strip. If tau<=0, nonnegative progress is already at or above tau throughout the strip. If the heights never enter H<=h, the bound before that crossing applies at every horizon.

There is no assumed common entry time, positive uniform floor on t(0), upper bound on t, or convergence premise. Real square root is zero on negative arguments, so overshoots beyond one are included. The endpoints q=0, tau=1, a=1, zero progress and zero loss coefficients remain in scope. A matrix application must separately verify these scalar inequalities for its actual trajectories; the scalar conclusion alone does not establish that correspondence.

## References

- Truth anchor: `D5/S1/Dynamics/WeightedRelativeRetention.uniform_relative_retention`
- Dependency: [D5/S1/Dynamics/UniformRelativeRetention](UniformRelativeRetention.md)
