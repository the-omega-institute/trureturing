# A Gram kernel from a finite packet of zeta zeros

Assume the classical Riemann hypothesis in Mathlib's formulation. For a nontrivial zero $\rho$, the centered value $\rho-1/2$ has zero real part. Its exponential $p_\rho(t)=\exp(t(\rho-1/2))$ at real time therefore satisfies $p_\rho(s-t)=\overline{p_\rho(t)}p_\rho(s)$.

Consider a finite list of zeros $\rho_j$, real weights $w_j$, real observation times $t_i$ and complex coefficients $c_i$. The kernel $K(u)=\sum_j w_jp_{\rho_j}(u)$ has the exact quadratic form

$$
\sum_{i,k}\overline{c_i}c_k K(t_k-t_i)
=\sum_j w_j\left|\sum_i c_i p_{\rho_j}(t_i)\right|^2.
$$

The identity follows by substituting the time-difference formula and interchanging finite sums. It permits signed weights and repetitions among both the times and the zeros. For nonnegative weights its right side is real and nonnegative, yielding a positive semidefinite Gram matrix at every finite sampling of times. The construction uses the specified finite packet and makes the dependence on RH explicit.

This conditional result belongs in the certificate plane under sections 1.3–1.4 of the repository specification. Its mathematical input is the imported proposition `RiemannHypothesis`, supplied as an ordinary theorem parameter. The kernel verifies the implication from that input, with only the standard Lean axioms.
