# When equally spaced phase samples are strictly positive

Take a finite packet of nontrivial zeta zeros `z_j` with nonnegative weights `w_j` and choose a real sampling step `h`. Under classical RH the one-step nodes $q_j=\exp(h(z_j-1/2))$ have unit modulus. On the grid $0,h,\dots,(N-1)h$, the response of coefficients $c_k$ to the $j$th zero is $P(q_j)$, where $P(X)=\sum_{k=0}^{N-1} c_k X^k$. The weighted energy is therefore

$$E(P)=\sum_j w_j |P(q_j)|^2.$$

Let $S$ contain the **distinct** nodes with positive weight. The energy vanishes exactly when $P$ vanishes on $S$. Consequently every nonzero coefficient vector has positive energy if and only if $|S|\ge N$. Indeed, a nonzero polynomial of degree below $N$ has fewer than $N$ distinct roots. Conversely, when $|S|<N$, the monic polynomial $\prod_{q\in S}(X-q)$ is an explicit null vector. The empty product handles an empty active packet.

For example, two positive-weight zeros can still produce just one node $q$ if their ordinates differ by an integer multiple of $2\pi/h$ for $h\ne0$. At two observation times the coefficients $(-q,1)$ then give zero response to both zeros. The active-node count handles this aliasing, repeated zeros and zero weights within one criterion. The polynomial argument applies to arbitrary finite complex nodes. RH makes the centered zeta nodes lie on the unit circle.

The final certificate takes the classical Mathlib proposition `RiemannHypothesis` as an explicit input. The unit-circle statement uses that input. The weighted polynomial criterion and its converse apply independently to complex nodes.
