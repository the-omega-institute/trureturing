# A low-energy direction for a cluster of phases

For a packet of complex nodes $q_j$ with nonnegative weights $w_j$ and total weight $W$, suppose every node lies within distance $d$ of a unit complex number $a$. Use the coefficients of the polynomial $P(X)=(X-a)^m$ as the weights of $m+1$ equally spaced samples at times $0,h,\ldots,mh$. A one-step phase $q_j$ contributes $q_j^k$ at the $k$th sample. This filter has squared response bounded by $W d^{2m}$ over the packet, since $|P(q_j)|=|q_j-a|^m$.

Its squared coefficient norm is $\sum_{k=0}^m {m\choose k}^2={2m\choose m}$, because the powers of $-a$ have modulus one. Dividing by this exact norm bounds the energy of a unit coefficient vector by $W d^{2m}/{2m\choose m}$.

For three time samples, a cluster containing arbitrarily many distinct nodes within distance $1/10$ of a common unit phase has a unit coefficient vector of energy at most $W/60000$. The estimate measures how small the energy can be even when enough distinct active nodes give strict positivity. Applied to critical-line zeta sampling, the nodes are the one-step exponential phases. A small common cluster is an additional hypothesis on that chosen packet and time step.

For centered nontrivial zeta zeros, classical RH makes the exponential over one time step a unit phase. Distinct ordinates can give the same sampled phase. When at least $m+1$ distinct phases carry positive weight, the root bound for degree-$m$ polynomials makes the displayed energy strictly positive.
