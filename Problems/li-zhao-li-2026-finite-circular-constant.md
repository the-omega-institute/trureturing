---
slug: li-zhao-li-2026-finite-circular-constant
bibkey: lizhaoli2026circularjordan
doi: 10.48550/arXiv.2611.29266
url: https://arxiv.org/abs/2611.29266v1
triage: theorem
motivation_gids:
  - D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.circularConstant_eq
---

# Li–Zhao–Li §11(4) on complex sup-norm spaces

## Problem

Li, Zhao and Li ask in §11(4) to compute the finite upper constants $C_{\mathrm{NJ}}^{[m]}(\ell_\infty^n)$ in the region $n<m$. Here $m,n$ are integers with $m\ge2$ and $1\le n<m$. Equip $\mathbb C^n$ with $\|x\|_\infty=\max_{0\le j<n}|x_j|$ and put $\omega_m=\exp(2\pi i/m)$. The quantity in Eq. (3.1) is

$$
Q_m(x,y)=\frac{m^{-1}\sum_{k=0}^{m-1}\|x+\omega_m^k y\|_\infty^2}
                    {\|x\|_\infty^2+\|y\|_\infty^2},
\qquad C_{\mathrm{NJ}}^{[m]}(\ell_\infty^n)=\sup_{(x,y)\ne(0,0)}Q_m(x,y).
$$

[Equation (3.1)](https://arxiv.org/pdf/2611.29266v1#page=6) · [Section 11(4)](https://arxiv.org/pdf/2611.29266v1#page=29)

## Motivation

A finite set of phases turns pointwise maximization over coordinates into a partition of the phase indices. The sizes of those parts and the moduli of their root sums control the resulting upper constant.

## Gap

Theorem 3.4 bounds the approximation error to the continuous-phase constant by $(1+\sqrt2)\pi/(2m)$. The question asks for the finite value at each allowed pair $(m,n)$. [Theorem 3.4](https://arxiv.org/pdf/2611.29266v1#page=8) · [Issue #38105](https://github.com/the-omega-institute/trureturing/issues/38105)

## Route

Let $\alpha=\pi/m$ and $g(s)=\sin(s\alpha)/\sin\alpha$. The sum of a cyclic block of $s$ roots starting at $a$ is $\exp(i(2a+s-1)\alpha)g(s)$. To bound an arbitrary sum of the same size, rotate the projection direction to the argument of that sum. A consecutive block of the given size can be chosen whose points have projection at least $\cos(s\alpha)$ and whose complement has projection at most this value. Comparing the two equal-sized set differences bounds the arbitrary projected sum by the block modulus. Empty and full subsets give zero.

For $q=m\mathbin{\mathrm{div}}n$ and $r=m\bmod n$, let $T=(n-r)g(q)+rg(q+1)$. The discrete differences of $g$ decrease on the integer range from $0$ to $m$. For $n>1$, the line through $(q,g(q))$ and $(q+1,g(q+1))$ bounds $g$ at every integer in that range. Summing over $n$ parts whose sizes add to $m$ bounds their profile total by $T$. For $n=1$ the sole part has size $m$.

For any $x,y$, assign each phase to a coordinate attaining the sup norm. If a coordinate's phase set has size $s$ and root sum $S$, its contribution is $s(|x_j|^2+|y_j|^2)+2\operatorname{Re}(\overline{x_j}y_j S)$. With $a=\|x\|_\infty$ and $b=\|y\|_\infty$, the total is at most $m(a^2+b^2)+2abT\le(m+T)(a^2+b^2)$.

Partition the phases into contiguous blocks with starts $a_j=jq+\min(j,r)$ and lengths $s_j=q+1$ for $j<r$ and $s_j=q$ otherwise. The pair
$$x_j=1,\qquad y_j=\exp\bigl(-i(2a_j+s_j-1)\alpha\bigr)$$
has both sup norms equal to one. The contribution of the $j$th coordinate on its assigned block is $2s_j+2g(s_j)$. Taking the sup norms produces a total at least $2m+2T$, which matches the upper bound.

## Falsifier

A pair with a larger quotient, or a strict shortfall of the displayed pair, would contradict the corresponding bound or attainment statement.

## Evidence

For every pair of integers $m\ge2$ and $n\ge1$, the exact formula, attained by the pair above, is

$$
C_{\mathrm{NJ}}^{[m]}(\ell_\infty^n)=
1+\frac{(n-r)\sin(q\pi/m)+r\sin((q+1)\pi/m)}{m\sin(\pi/m)}.
$$

The formal carrier is $\mathrm{Fin}(n)\to\mathbb C$ with Mathlib's finite product norm. Pairs with one zero component are included. The declarations `circularConstant_eq`, `extremal_norms` and `extremal_quotient` give the supremum, the two unit norms and the attained quotient. [Lean source](../D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.lean)

## Triage

**Proved.** Specializing the formula to $n<m$ answers §11(4). The phase-block inequality controls each coordinate, while discrete concavity gives the optimal allocation of block sizes. The explicit pair attains the bound with this allocation.

**Proved, one-coordinate endpoint.** At $n=1$ the formula gives $1$ since $q=m$, $r=0$ and $\sin\pi=0$.

**Proved, known range.** For $n=m$, $(q,r)=(1,0)$. For $n>m$, $(q,r)=(0,m)$. In both cases the sine numerator is $m\sin(\pi/m)$, so the formula gives the known value $2$. The triangle-inequality bound in the proof of Theorem 3.2 is attained in this range by assigning one coordinate to each phase. [Theorem 3.2](https://arxiv.org/pdf/2611.29266v1#page=7) · [Statement amendment](https://github.com/the-omega-institute/trureturing/issues/38105#issuecomment-7335166651)

## ASSUMED-UNVERIFIED

Literature coverage beyond the versioned source and the searches recorded on issue #38105 remains incomplete. [Issue #38105](https://github.com/the-omega-institute/trureturing/issues/38105)
