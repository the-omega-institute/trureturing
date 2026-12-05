---
slug: przybylski-2026-golden-inclusion-length
bibkey: przybylski2026golden
doi: 10.48550/arXiv.2611.00973
url: https://arxiv.org/html/2611.00973v3#Thmquestion3
triage: theorem
motivation_gids:
  - D5/S1/Phase/Basic
  - D5/S1/Phase/ThreeGap/Main
---

# Przybylski’s normalized almost-period inclusion length

## Problem

Section 8.8, Question 3 asks whether $\lim_{\varepsilon\downarrow0}\varepsilon L(\varepsilon)$ exists at scale $u=1$, and for its value if it exists. Put $\varphi=(1+\sqrt5)/2$ and

$$
C(t)=\cos(2\pi t)+2\cos(2\pi\varphi t)+2\cos(2\pi\varphi^2t)+\cos(2\pi\varphi^3t).
$$

For $\varepsilon>0$, Definition 2.9 and the definition before Proposition 6.11 give

$$
E_\varepsilon=\{\tau\in\mathbb R:\ \sup_{t\in\mathbb R}|C(t+\tau)-C(t)|\le\varepsilon\},\qquad
L(\varepsilon)=\inf\{\ell>0:\ \forall a\in\mathbb R,\ [a,a+\ell]\cap E_\varepsilon\ne\varnothing\}.
$$

Time, translations, and interval endpoints range over all reals. The weak inequality and closed intervals are part of the target. [Question 3](https://arxiv.org/html/2611.00973v3#Thmquestion3) · [Definition 2.9](https://arxiv.org/html/2611.00973v3#S2.Thmlemma9) · [Proposition 6.11](https://arxiv.org/html/2611.00973v3#S6.Thmlemma11) · [Issue #36692](https://github.com/the-omega-institute/trureturing/issues/36692)

The right-hand limit does not exist. Write $F_0=0$, $F_1=1$, $F_{j+2}=F_{j+1}+F_j$. For the same attained minimum $\kappa>0$ defined below and every fixed $1<c<\varphi$, the positive tolerances $\varepsilon_j(c)$ decrease to zero and satisfy

$$
\varepsilon_j(c)=\frac{\kappa c}{2}\varphi^{-j},\qquad
L(\varepsilon_j(c))=F_{j+2}+O(\varepsilon_j(c)),\qquad
\lim_{j\to\infty}\varepsilon_j(c)L(\varepsilon_j(c))
=\frac{\kappa c\varphi^2}{2\sqrt5}.
$$

## Motivation

Proposition 6.11 bounds the order of growth by $L(\varepsilon)\asymp\varepsilon^{-1}$. An exact interval of rotation-window widths with constant integer return gap can resolve the normalized limit if the real-to-integer comparison preserves that interval under a quadratic change in width. The quantifiers over real shifts require both an almost period near each sufficiently accurate integer return and a bound on the rounded return error of every sufficiently small almost period. [Proposition 6.11](https://arxiv.org/html/2611.00973v3#S6.Thmlemma11)

## Gap

Lemma 6.3 gives relative density for trigonometric polynomials. Proposition 6.11 gives two-sided order bounds, and Proposition 6.8 gives precise error asymptotics for the shifts $F_n/u$. Question 3 concerns the optimal inclusion length of the entire real sublevel set. The proof below uses a local quadratic estimate for the torus displacement in every direction and compares the real closed-interval infimum with exact integer return gaps. [Lemma 6.3](https://arxiv.org/html/2611.00973v3#S6.Thmlemma3) · [Proposition 6.8](https://arxiv.org/html/2611.00973v3#S6.Thmlemma8) · [Proposition 6.11](https://arxiv.org/html/2611.00973v3#S6.Thmlemma11) · [Question 3](https://arxiv.org/html/2611.00973v3#Thmquestion3)

## Route

### The actual translation defect

Remark 6.7 represents the sum at positive scale $u$ by $C_S(t)=\Gamma(ut,\varphi ut)$. Its four-character formula on $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ is [Remark 6.7](https://arxiv.org/html/2611.00973v3#S6.Thmlemma7)

$$
\Gamma(x,y)=\cos(2\pi x)+2\cos(2\pi y)+2\cos(2\pi(x+y))+\cos(2\pi(x+2y)).
$$

At $u=1$, the identities $\varphi^2=1+\varphi$ and $\varphi^3=1+2\varphi$ give $C(t)=\Gamma(t,\varphi t)$. Lemma 6.6 proves real-line density for every positive scale. For $u=1$ and any fixed first coordinate $x$, the times $x+n$, $n\in\mathbb Z$, have second coordinates dense on the circle because $\varphi$ is irrational. Proposition 6.8 uses this density to evaluate the error for the Fibonacci shifts. Applying continuity to the translated difference gives the following equality at every real $\tau$. [Lemma 6.6](https://arxiv.org/html/2611.00973v3#S6.Thmlemma6) · [Proposition 6.8](https://arxiv.org/html/2611.00973v3#S6.Thmlemma8)

$$
\sup_{t\in\mathbb R}|C(t+\tau)-C(t)|=\Psi(\tau,\varphi\tau),\qquad
\Psi(h)=\max_{z\in\mathbb T^2}|\Gamma(z+h)-\Gamma(z)|.
$$

The product formula of Remark 6.7 is $\Gamma(x,y)=H(y,x+y)$ with $H(a,b)=8\cos^2(\pi a)\cos^2(\pi b)-2$. The maximum $6$ is attained only at the torus identity, since both cosine squares must be $1$. Thus $\Psi(h)=0$ exactly on $\mathbb Z^2$ when viewed on real lifts. Define $D(h)=\max_z|\nabla\Gamma(z)\cdot h|$. The leading coefficient in Proposition 6.8 gives $D(0,1)=6\sqrt3\,\pi$. For a bound in every direction, evaluate the derivatives of $H$ at $(1/4,0)$ and $(0,1/4)$. [Remark 6.7](https://arxiv.org/html/2611.00973v3#S6.Thmlemma7) · [Proposition 6.8](https://arxiv.org/html/2611.00973v3#S6.Thmlemma8)

$$
D(h)\ge 8\pi\max(|h_2|,\ |h_1+h_2|)\ge 4\pi\|h\|_\infty .
$$

Taking the supremum of absolute linear forms gives homogeneity and the triangle inequality. The gradient is bounded, so $D$ is continuous and bounded above by a constant times $\|h\|_\infty$. A bounded Hessian gives a uniform Taylor error $M\|h\|_\infty^2$. Applying $||a|-|b||\le |a-b|$ before taking suprema gives $|\Psi(h)-D(h)|\le M\|h\|_\infty^2$ for small lifts. Compactness and the zero set force every sufficiently small sublevel into a neighborhood of the integer lattice. Shrink the neighborhood so that $M\|h\|_\infty\le 2\pi$ for the representative there. Then $\Psi(h)\ge 2\pi\|h\|_\infty$, giving a uniform bound $A_0\varepsilon$ for such representatives.

### Two rotation windows

Define $\kappa=\min_{s\in\mathbb R} D(s,\varphi s+1)$ and let $s_*$ attain the minimum. Coercivity makes the objective tend to infinity as $|s|\to\infty$. The affine line excludes the origin, so its attained minimum is positive. Homogeneity gives $D(s,\varphi s+\delta)\ge\kappa|\delta|$, with equality at $s=s_*\delta$. For $\delta\ne0$ apply the minimizing inequality at $s/\delta$. At $\delta=0$ use $D\ge0$ and $D(0)=0$.

Let $N_\varepsilon=\{\operatorname{round}(\tau):\tau\in E_\varepsilon\}$ and $S_r=\{n\in\mathbb Z:\|n\varphi\|_{\mathbb R/\mathbb Z}\le r\}$. Take $\varepsilon>0$ sufficiently small throughout. For any $\tau\in E_\varepsilon$, choose integers $n,m$ with $(s,t)=(\tau-n,\varphi\tau-m)$ of norm at most $A_0\varepsilon$. Then $n$ is the unique nearest integer to $\tau$. Put $\delta=\varphi n-m=t-\varphi s$. Since $|\delta|\le(1+\varphi)A_0\varepsilon<1/2$, $|\delta|=\|n\varphi\|_{\mathbb R/\mathbb Z}$. The Taylor bound gives $\kappa|\delta|\le D(s,t)\le\varepsilon+MA_0^2\varepsilon^2$.

Conversely, take an integer $n$ with $\|n\varphi\|_{\mathbb R/\mathbb Z}\le\varepsilon/\kappa-B\varepsilon^2$, choose a nearest integer $m$ to $\varphi n$, and set $\delta=\varphi n-m$, $\tau=n+s_*\delta$. The lift of $(\tau,\varphi\tau)$ modulo $(n,m)$ is $\delta v$ with $v=(s_*,\varphi s_*+1)$. It has norm at most $\|v\|_\infty\varepsilon/\kappa$, and

$$
\Psi(\tau,\varphi\tau)
\le\kappa|\delta|+M\|v\|_\infty^2\delta^2
\le\varepsilon-\kappa B\varepsilon^2+M\|v\|_\infty^2\varepsilon^2/\kappa^2 .
$$

Choose a single $B>0$ with $\kappa B\ge M\max(A_0^2,\|v\|_\infty^2/\kappa^2)$. Shrink the tolerance range to make the inner radius positive, the outer radius below $1/2$, and the constructed shift less than $1/2$ from $n$. It follows that

$$
S_{\varepsilon/\kappa-B\varepsilon^2}\subseteq N_\varepsilon
\subseteq S_{\varepsilon/\kappa+B\varepsilon^2}.
$$

Rounding moves every almost period by at most $A_0\varepsilon$, and by definition each member of $N_\varepsilon$ has an almost period rounding to it. Hence their Hausdorff distance after embedding the integers in $\mathbb R$ is at most $A_0\varepsilon$. For a nonempty closed relatively dense set $S\subseteq\mathbb R$, its inclusion length $\mathcal L(S)$ is $2\sup_x\operatorname{dist}(x,S)$. Indeed, a closed interval of length $\ell$ centered at $x$ meets $S$ exactly when $\operatorname{dist}(x,S)\le\ell/2$, since $S$ attains the distance. The pointwise two-sided distance comparison yields $|L(\varepsilon)-\mathcal L(N_\varepsilon)|\le 2A_0\varepsilon$ whenever the two sets are relatively dense. Here $E_\varepsilon$ is closed by continuity of the defect and $N_\varepsilon\subseteq\mathbb Z$ is closed. Relative density follows from the positive inner window and the bounded displacement of its real witnesses.

### Exact integer gap

Write $\beta=\varphi^{-1}=\varphi-1$, $x_r=r\beta\bmod1$ and $P_N=\{x_0,\ldots,x_{N-1}\}$. For $k\ge3$, the longest gap of $P_N$ for $F_k\le N<F_{k+1}$ has length $\beta^{k-2}$. At $P_{F_k}$ there are $F_{k-1}$ long gaps of length $\beta^{k-2}$ and $F_{k-2}$ short gaps of length $\beta^{k-1}$. The long gaps have the points $x_0,\ldots,x_{F_{k-1}-1}$ as their left endpoints for odd $k$ and as their right endpoints for even $k$.

For $k=3$, $P_2=\{0,\beta\}$ has gaps $\beta,\beta^2$ and the long one starts at $0$. The identity $F_k\beta-F_{k-1}=(-1)^{k-1}\beta^k$ follows from the Fibonacci recurrence and $\beta+\beta^2=1$. Each of the next $F_{k-1}$ points is $x_{F_k+r}=x_r+(-1)^{k-1}\beta^k$ modulo one. Each splits a different old long gap from its specified endpoint into $\beta^{k-1}$ and $\beta^k$. Until the last split at least one old long gap remains. After all the splits, the $F_k$ gaps of length $\beta^{k-1}$ use the opposite old endpoints, one per old gap, and the $F_{k-1}$ gaps of length $\beta^k$ are the short gaps. This proves the induction, including the parity rule.

For a closed circular interval $I$ of full width $w$ with $\varphi^{-j}<w<\varphi^{1-j}$ and $j\ge2$, a block of $N$ consecutive integer times starting at $n$ meets $I$ exactly when $n\beta\bmod1$ lies in $\bigcup_{r=0}^{N-1}(I-r\beta)$. The maximum gap between the starting points of these translated arcs is the longest gap of $P_N$ by reflection and rotation. At $N=F_{j+2}$ that gap is $\varphi^{-j}<w$, so there is a return in every such block. At $N=F_{j+2}-1$ the gap is $\varphi^{1-j}>w$, leaving a nonempty open arc missed by the union. A dense integer orbit meets that arc. The missed block is bracketed by return times exactly $F_{j+2}$ apart because both its one-point extensions must meet $I$. Its midpoint is at distance $F_{j+2}/2$ from the integer return set. Every real interval of length $F_{j+2}$ contains a block of that many integers, so the inclusion length of this return set in $\mathbb R$ is exactly $F_{j+2}$. The application uses the image of $[-r,r]$ with full width $2r$ and $\varphi$ in place of $\beta$, which is the same circle rotation.

### Composition at positive tolerances

For fixed $1<c<\varphi$, the two full widths at $\varepsilon_j(c)$ are $c\varphi^{-j}\pm2B\varepsilon_j(c)^2$. The distances of the leading term from the two thresholds are $(c-1)\varphi^{-j}$ and $(\varphi-c)\varphi^{-j}$, while the perturbation is of order $\varphi^{-2j}$. Both strict gap hypotheses hold eventually. The inner and outer return sets therefore have the same inclusion length $F_{j+2}$. Monotonicity under set inclusion gives $\mathcal L(N_{\varepsilon_j})=F_{j+2}$, and the displacement bound gives $|L(\varepsilon_j)-F_{j+2}|\le2A_0\varepsilon_j$. Binet’s formula gives $\varphi^{-j}F_{j+2}\to\varphi^2/\sqrt5$. Multiplication by $\varepsilon_j$ makes the comparison error tend to zero and gives the displayed limit for $c$. The choices $c=5/4,3/2$ lie strictly between $1$ and $\varphi$ and give $5\kappa\varphi^2/(8\sqrt5)$ and $3\kappa\varphi^2/(4\sqrt5)$.

### Optional closed form for the transverse minimum

In the coordinates $A=h_2$ and $B'=h_1+h_2$, taking absolute tangents in the two factors of $H$ gives

$$
D(h)=16\pi\max_{r,s\ge0}\frac{|A|r+|B'|s}{(1+r^2)(1+s^2)}.
$$

The transverse constraint is $\varphi^2 A-\varphi B'=1$. Replacing the coordinates by $(|A|,-|B'|)$ and scaling down to the constraint cannot increase $D$. Thus minimize over $a=|A|\ge0$, $b=|B'|\ge0$, $\varphi a+b=1/\varphi$. Put $\rho=\sqrt{(\sqrt{17}-\sqrt5)/(6\varphi)}$, $r_0=\varphi\rho$, $s_0=\rho$. Then $r_0^2+s_0^2+3r_0^2s_0^2=1$ and $(1+r_0^2)(1+s_0^2)=(7+\sqrt{85})/9$. At $(r_0,s_0)$ the numerator is $\rho(\varphi a+b)=\rho/\varphi$, so $16\pi\rho/[\varphi(1+r_0^2)(1+s_0^2)]$ is a lower bound for all feasible $a,b$.

Take $a,b>0$ with $a/b=2r_0s_0/(1-r_0^2)$ and normalize by the constraint. The rational objective tends to zero at infinity and increases inward from either axis, so its maximum is interior. Its stationarity conditions are $a(1-r^2)=2brs$ and $b(1-s^2)=2ars$. They give $0<r,s<1$ and, for $u=r^2$, $(a/b)^2=4u/((1-u)(1+3u))$, strictly increasing on $(0,1)$. Then $s^2=(1-u)/(1+3u)$, giving a unique stationary point, which is $(r_0,s_0)$ by construction. Thus the pointwise lower bound is attained and the candidate closed form is

$$
\kappa=\frac{144\pi}{\varphi(7+\sqrt{85})}\sqrt{\frac{\sqrt{17}-\sqrt5}{6\varphi}}.
$$

The limit argument uses the attained positive minimum directly.

## Falsifier

For the gap argument, an integer block of $F_{j+2}$ consecutive times missing a closed window with the stated strict widths, or a smaller uniform covering block, would contradict the exact gap. For the comparison, a sequence of positive tolerances tending to zero with admissible shifts violating the outer inequality, or inner returns without an $O(\varepsilon)$ real witness, would defeat the derivation if it defeats the fixed constants.

## Evidence

- `golden_window_gap` gives the covered block and a pair of successive integer returns attaining its size for every window position under the strict full-width inequalities. Its proof uses consecutive Fibonacci displacements and Cassini’s determinant. The frozen `three_gap_card_le_three` provides general orbit-gap context. [GoldenOrbitGap.lean](../D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap.lean) · [ThreeGap/Main.lean](../D5/S1/Phase/ThreeGap/Main.lean)
- `transverse_window_sandwich` gives the positive attained minimum and both estimates for a continuous nonnegative lattice-periodic defect with zeros confined to the lattice and a coercive, norm-bounded seminorm approximation of quadratic accuracy on a positive-radius neighborhood. [TransverseWindow.lean](../D5/S3/Fourier/GoldenInclusion/TransverseWindow.lean)
- `translationError_eq_torusDisplacement`, `almostPeriods`, and `inclusionLength` implement the all-real source objects. `inclusionLengths_nonempty` establishes admissible lengths for all positive tolerances. The integer gap, generic analytic sandwich, and source translation module have targeted Lean and import checks with the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [CosineTranslation.lean](../D5/S3/Fourier/GoldenInclusion/CosineTranslation.lean)
- The concrete cosine module passed a direct single-threaded Lean check. It contains `cosineDefect_taylor_bound` with remainder bound $96\pi^2\|h\|_\infty^2$ and `cosine_transverse_window_sandwich` for the source’s all-real translation defect. [CosineLocalModel.lean](../D5/S3/Fourier/GoldenInclusion/CosineLocalModel.lean)
- In `NormalizedLimit.lean`, the private `inclusionLength_fibonacci_asymptotics` compares the real closed-interval infimum with the integer gap and applies Binet’s formula for every fixed $1<c<\varphi$. The public theorems `cosine_normalized_distinct_subsequence_limits` and `cosine_normalized_no_limit` passed a scoped Lean check. Both depend only on `propext`, `Classical.choice`, and `Quot.sound`. [NormalizedLimit.lean](../D5/S3/Fourier/GoldenInclusion/NormalizedLimit.lean)

## Triage

Lean-checked negative answer to Question 3 at $u=1$. Literature scope and the author’s companion archive are recorded in the bibliographic note. [Issue #36692](https://github.com/the-omega-institute/trureturing/issues/36692) · [Library note](../Library/Asymptotics/przybylski2026golden.md)

## ASSUMED-UNVERIFIED

The optional radical formula for $\kappa$ is a paper calculation without Lean verification.
