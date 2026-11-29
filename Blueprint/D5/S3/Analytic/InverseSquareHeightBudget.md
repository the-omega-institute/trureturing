# Squared-height budget and inverse-square tail response

On a finite set of positive heights write $W=\sum_i p_i$, $A=\sum_i p_i h_i^2$ and $B=\sum_i p_i/h_i^2$, with $p_i\ge0$. Cauchy–Schwarz gives $AB\ge W^2$. With $W>0$, equality holds exactly when every positive-weight height equals $\sqrt{A/W}$. Equal heights attain the lower bound for every positive prescribed mass and budget.

The dispersion identity
$$A(AB-W^2)=\sum_i p_i(A/h_i-W h_i)^2$$
quantifies the failure of equality. If the squared residual is at least $\delta>0$ on a subset $T$, its mass is at most $A(AB-W^2)/\delta$. The finite set can be any selected tail of a larger dictionary. For zero total mass all three sums vanish.

For heights $1,2$ with weights $1/2,1/2$, the budget is $5/2$, the response is $5/8$, and the product exceeds $W^2$ by $9/16$. This bound uses the stated finite mass and budget. An inference about a clock or a growing tail also needs those quantities for the same weights and selected heights.

The real bound uses Mathlib’s finite-sum Cauchy–Schwarz theorem. In strict OmegaMath v0.2.1, `Omega.LagrangeSchur.lagrange_gram` expresses the determinant as a sum of squared minors on a finite coordinate sequence. Its integer and finite-rational Cauchy–Schwarz specializations use those native coordinate types. The arbitrary real weights and the inverse-height dispersion formula here use Mathlib’s real numbers.
