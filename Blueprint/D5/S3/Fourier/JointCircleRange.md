# Joint Circle Coboundary Range and Minimum Energy

## Abstract

Actual simultaneous circle coboundaries have an exact weighted Fourier range and a unique minimum-energy solution.

**Theorem 1.1 (Exact range, unique minimum, energy and coefficients).**

$$\forall u \in \operatorname{Universe}\left(\right),\; \forall J \in \operatorname{FiniteType}\left(u\right),\; \forall theta \in J \to \mathbb{R},\; \forall g \in H,\; ((\exists f \in J \to H,\; \operatorname{L}\left(theta, f\right) = g) \Leftrightarrow \left((\forall n \in \mathbb{Z},\; (\operatorname{s}\left(n\right) = 0) \Rightarrow (\operatorname{coeff}\left(g, n\right) = 0)) \land (\operatorname{Summable}\left(n:\mathbb{Z}\mapsto\operatorname{w}\left(theta, g, n\right)\right))\right)) \land (((\forall n \in \mathbb{Z},\; (\operatorname{s}\left(n\right) = 0) \Rightarrow (\operatorname{coeff}\left(g, n\right) = 0)) \land (\operatorname{Summable}\left(n:\mathbb{Z}\mapsto\operatorname{w}\left(theta, g, n\right)\right))) \Rightarrow ((\exists f \in J \to H,\; ((\operatorname{L}\left(theta, f\right) = g) \land (\forall k \in J \to H,\; (\operatorname{L}\left(theta, k\right) = g) \Rightarrow (\operatorname{E}\left(f\right) \le \operatorname{E}\left(k\right)))) \land (\forall h \in J \to H,\; ((\operatorname{L}\left(theta, h\right) = g) \land (\forall k \in J \to H,\; (\operatorname{L}\left(theta, k\right) = g) \Rightarrow (\operatorname{E}\left(h\right) \le \operatorname{E}\left(k\right)))) \Rightarrow (h = f))) \land (\forall f \in J \to H,\; ((\operatorname{L}\left(theta, f\right) = g) \land (\forall k \in J \to H,\; (\operatorname{L}\left(theta, k\right) = g) \Rightarrow (\operatorname{E}\left(f\right) \le \operatorname{E}\left(k\right)))) \Rightarrow ((\operatorname{E}\left(f\right) = \sum_{n\in\mathbb{Z}} \operatorname{w}\left(theta, g, n\right)) \land (\forall n \in \mathbb{Z},\; \forall j \in J,\; \operatorname{coeff}\left(\operatorname{f}\left(j\right), n\right) = \frac{\operatorname{conj}\left(\operatorname{a}\left(n, j\right)\right) \cdot \operatorname{coeff}\left(g, n\right)}{\operatorname{s}\left(n\right)})))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/JointCircleRange.joint_range_and_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Petković (2026). *Classification of some cohomologically C0-stable continuous group actions on metric spaces*. URL: <https://arxiv.org/abs/2607.11171v1>.

*Commentary.*

For each universe u, FiniteType(u) means an arbitrary type J in Type u with a Fintype instance; J may be empty. Put T = Real/Z = AddCircle(1), let mu be its Haar probability measure, and let H = L2(T,Complex;mu). Elements of H are almost-everywhere equivalence classes. The operator U(t) is the actual measure-preserving negative translation: U(t)h(x) = h(x-t mod 1) almost everywhere. Its Fourier multiplier is exp(-2 pi i n t), with this negative sign.

For h in H, coeff(h,n) is the normalized integral of exp(-2 pi i n x)h(x) against mu. It is exactly the coordinate of h in Mathlib's circle Hilbert basis, whose representation is an onto linear isometry to square-summable sequences. Thus Parseval has no extra period or measure factor: norm(h)^2 = sum_n norm(coeff(h,n))^2.

Fix any theta:J->Real and any g:H. Write a(n,j) = exp(-2 pi i n theta(j))-1 and s(n) = sum_j norm(a(n,j))^2. In the formula, L(theta,f) = sum_j (U(theta(j))(f(j))-f(j)), E(f) = sum_j norm(f(j))^2, and w(theta,g,n) = norm(coeff(g,n))^2/s(n). The sum in L acts on one global family f:J->H. Both real and complex division by zero are zero.

The range condition is the conjunction: every integer n with s(n)=0 has coeff(g,n)=0, and the real sequence n mapped to w(theta,g,n) is summable over all integers. A minimum is a family f with L(theta,f)=g such that, for every k:J->H with L(theta,k)=g, E(f)<=E(k). The displayed uniqueness compares all families with that property. The final readout applies to every minimum-energy family.

There is no irrationality, nonresonance or lower bound on s, and no frequency or support cutoff. At common resonance every a(n,j) vanishes; the range condition forces coeff(g,n)=0 and the minimizing coefficients are zero. In particular this includes frequency zero. For empty J, L and E vanish, the range condition is equivalent to g=0, and the unique empty family is the minimum whenever a solution exists. General solution families need not be unique and have no imposed normalization.

At a fixed frequency the row equation is sum_j a(n,j)x(j)=coeff(g,n). Its least-norm vector is b(j,n)=conj(a(n,j))*coeff(g,n)/s(n). Orthogonality gives sum_j norm(x(j))^2 = w(theta,g,n) + sum_j norm(x(j)-b(j,n))^2, including the zero row. For a solution, summing this bound and using Parseval proves necessity. Conversely, each sequence b(j,.) has square-sum bounded by the summable weights. The inverse Hilbert-basis representation constructs all f(j) at once. Their actual coefficients solve every row; injectivity of the representation then gives the actual joint equation and the exact energy.

For this constructed family r, Parseval sums the row orthogonality identity to E(f)=E(r)+E(f-r) for every actual solution f. Nonnegativity makes r a minimum. Any other minimum has E(f-r)=0, so every component equals r's component in H. This proves uniqueness among all actual solutions attaining the minimum, and transfers the coefficient and energy formulas to every such minimum.

The analytical mechanism is known: Kais Ammari and Mourad Sini, Controllability of the 1D wave equation by point sources: outgoing states, circle rotations and small divisors, arXiv:2611.33568v1, Theorem 6.1 and equations (6.1)-(6.5), use the same row inverse and weighted range test for inner-source transfer functions. Their sigma(n)^2 corresponds to s(n). Their circle has period 2d and unnormalized Lebesgue energy, so their energy formula contains 2d; Haar probability on the unit circle gives the formula here. The present statement treats arbitrary complex targets and every finite index type, including empty J. The wave-state reduction, physical controls, real-valued reconstruction, and closed-range classification are outside this theorem.

The open anchor is Boris Petkovic, arXiv:2607.11171v1, Conjecture 7.5 (conj:SDC): a commuting smooth orientation-preserving circle action with at least one irrational rotation number is cohomologically smooth-stable exactly when its rotation vector is simultaneously Diophantine. The source establishes sufficiency and identifies the remaining non-SDC, non-linearizable case. This L2 range theorem concerns a sum of separate transfer functions. A compatible smooth cocycle instead requires one common transfer solving every generator equation. Passing to that problem requires the compatibility-to-common-transfer bridge, smooth regularity and Frechet estimates, and a justified transport through any nonlinear or singular conjugacy. Those conclusions are not established here; no resolution or novelty claim is made.

## References

- Truth anchor: `D5/S3/Fourier/JointCircleRange.joint_range_and_minimum`
