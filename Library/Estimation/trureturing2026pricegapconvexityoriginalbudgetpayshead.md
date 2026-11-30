---
bibkey: trureturing2026pricegapconvexityoriginalbudgetpayshead
authors: trureturing research synthesis
year: 2026
title: "The original budget pays the head above an auxiliary selected height"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#the-original-budget-pays-the-head-above-an-auxiliary-selected-height
claim: "Repository applications beginning with the original budget pays the head above an auxiliary selected height. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](trureturing2026pricegapconvexity.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#the-original-budget-pays-the-head-above-an-auxiliary-selected-height) records these sections in their original setting.

## The original budget pays the head above an auxiliary selected height

Keep HC1--HC3's actual source, all original windows and ties, fixed
$a$, outgoing weights $\delta_i$ and admissible upper heights $\tau_i$.
Use FH1/CP1's deterministic ceiling $\log B_i\le Y:=\mathsf Y_X$
with $Y\to\infty$ and $Y=O((\log X)^2)$. Write $M=M_X$,
$L=L_X$ and $b=\min_{i<m}B_i$. The original source gives
$b/\ell_X\to\infty$ and

$$
\frac{\sqrt{\ell_X}}{M_X}
=\sqrt{\frac d8}\frac{X^{\eta/2}}{\sqrt{\log X}}
\longrightarrow\infty.
$$

Here $\eta>0$ follows from the original $1-\Theta<\eta<1/2$.
Set $T^0_{B,X}=\sqrt B\,Y^2/M$. Uniformly over the actual cores,

$$
\frac{T^0_{B,X}}{\log^2B}\ge\frac{\sqrt b}{M}\longrightarrow\infty,
\qquad
\frac{T^0_{B,X}}{\sqrt B}=\frac{Y^2}{M}\longrightarrow0.
$$

Thus $\max\{51,\log^2 B\}<T^0_{B,X}<(\sqrt B-2)/4$
at one common source start. Directly apply the
[adopted CHJ selected-height theorem](../Analytic/cullyhugilljohnston2026truncation.md#exact-supplier-contract),
with its same $\alpha=1/2$, $\omega=1$ row and lower parameter
$T^0_{B,X}$. It supplies an individual auxiliary height with

$$
\widehat\tau_{B,X}\in[T^0_{B,X},2T^0_{B,X}],\qquad
\psi(B)=B-Z_B(\widehat\tau_{B,X})+\widehat e_B,
\qquad
|\widehat e_B|\le19.81\frac{M}{Y^2}\sqrt B.
\tag{BH1}
$$

The auxiliary cuts carry BH1's error contract. The original upper
heights retain HC1's $80\sqrt B$ contract and original admissibility
definition. Since $Y^2/M\to0$, every auxiliary cut is below every
original admissible upper height at a common source start. Each cut
is selected at its own actual core; no common height is required.

Both finite explicit formulas use the same weak $\psi(B)$. Their
full baseline cancels exactly, giving

$$
\frac{|Z_B(\tau_B)-Z_B(\widehat\tau_{B,X})|}{\sqrt B}
\le80+19.81\frac{M}{Y^2}.
\tag{BH2}
$$

All prime-power endpoints are retained in the two formulas. For
the degree-two part, reuse DH3's recorded coefficient bound and
the reciprocal-square zero count:

$$
|s_BF_B(\rho)|\le\frac{2\sqrt B}{\gamma^2},\qquad
\sum_{\gamma>T}\frac{m_\rho}{\gamma^2}
\ll\frac{\log(eT)}T\quad(T\ge4).
$$

Since $\widehat\tau_{B,X}\ge\sqrt B\,Y^2/M$ and
$\log(e\widehat\tau_{B,X})\ll Y$, these give

$$
\left|2s_B\operatorname{Re}
\sum_{\widehat\tau_{B,X}<\gamma\le\tau_B}
 m_\rho F_B(\rho)\right|
\ll\frac{\sqrt B\log(e\widehat\tau_{B,X})}
         {\widehat\tau_{B,X}}
\ll\frac{M}{Y}.
$$

Combine this with BH2 for the complete original coefficient
$c_{B,a}(\rho)=s_BF_B(\rho)-aB^{\rho-1/2}/\rho$.
The original positive weights then yield

$$
\boxed{
\sum_{i<m}\delta_i
\left|2\operatorname{Re}
\sum_{\widehat\tau_{B_i,X}<\gamma\le\tau_i}
 m_\rho c_{B_i,a}(\rho)\right|
\ll_a L_X\left(1+\frac{M_X}{\mathsf Y_X}\right)
=o(M_XL_X).}
\tag{BH3}
$$

This pays the actual complete upper slice across all zero real
parts, including $\Theta=1$, with the original upper masks and
all multiplicities. The degree-one contribution is bounded after
conjugate pairing through BH2; no termwise absolute bound for it
is used. Positivity of the residence weights introduces no
independence assumption.

The auxiliary cuts satisfy
$\widehat\tau_{B_i,X}/\tau_i\ll\mathsf Y_X^2/M_X\to0$
uniformly, while their minimum tends to infinity. Removing this
precise slice changes the original weighted head by $o(M_XL_X)$.
The remaining head still contains every fixed zero eventually.
its signed estimate is unproved. This is a paper parameter
application of the existing CHJ and coefficient suppliers,
without a new truncation theorem, literature-priority claim or
Lean certification. The full Robin comparison remains unproved.

## The published BHP count controls total local core occupation

Keep all original qualifying full windows, all maximizing ties and the
strict inventory from SM1--SM5. The additional supplier is the
[unnumbered concluding estimate in the BHP proof](../Scale/bakerharmanpintz2001primegaps.md#the-published-proofs-quantitative-forward-count),
printed p.562. Put $b_0=9/100$ and $\vartheta=21/40$. For all sufficiently
large real $x$, that published estimate gives
$\pi(x+x^\vartheta)-\pi(x)\ge b_0x^\vartheta/\log x$.
It is a lower count, not an asymptotic prime-count formula or a new sieve
theorem. The transfers below use this count directly.

### A lower increment of the same complete strict inventory

There is one finite real start such that, for all $v\ge u$ beyond it,

$$
\boxed{K(v)-K(u)\ge
b_0\bigl(v-u-1-v^\vartheta\bigr)_+.}
\tag{LO1}
$$

Here $z_+=\max(0,z)$. Equality $v=u$, and more generally $v-u\le1$,
is covered by monotonicity. For $v-u>1$, start at $x_0=u$ and set
$x_{j+1}=x_j+x_j^\vartheta$. Stop at the largest $n$ with
$x_n\le v-1$. This is a finite construction, and

$$
0\le v-1-x_n<x_n^\vartheta\le v^\vartheta.
$$

In each completed interval the actual primes have $\log q\ge\log x_j$,
so the cited count gives

$$
\sum_{x_j<q\le x_{j+1}}\log q
\ge\log x_j[\pi(x_{j+1})-\pi(x_j)]
\ge b_0x_j^\vartheta.
$$

These prime intervals are disjoint. Every such prime belongs to
$(u,v-1]$. The existing first-layer rule $q<a_{q,1}<q+1$ puts its
activation strictly in $(u,v)$, including when $q=v-1$. Its mass
therefore occurs in $K(v)-K(u)$ with the original strict endpoints.
Higher-layer and simultaneous activations remain in that complete
inventory and have nonnegative mass. Summing the displayed lower
bounds gives
$K(v)-K(u)\ge b_0(x_n-u)\ge b_0(v-u-1-v^\vartheta)$.
Combine this with monotonicity to obtain LO1. The allowance is at
BHP scale $v^{21/40}$; it has not been reduced to $\sqrt v$.

### Retain the total outgoing weight of a block of different cores

For every consecutive block $0\le r\le s<m$ in a sufficiently large
original full window, all-choice ordering gives $B_s\ge B_r$. Write
$b=B_s-B_r$ and $\tau=t_s-t_r$. The exact source relations are

$$
A_s-A_r=b+\tau,\qquad K(A_s)-K(A_r)=b.
$$

Using the weaker linear form of LO1 gives
$b\ge b_0(b+\tau-1-A_s^\vartheta)$, hence
$\tau\le(91/9)b+1+A_s^\vartheta$. The complete weight telescope is
$\sum_{i=r}^s\delta_i=t_{s+1}-t_r=\tau+\delta_s$. Consequently

$$
\boxed{\sum_{i=r}^s\delta_i
\le\frac{91}{9}(B_s-B_r)+1+A_s^\vartheta+\delta_s.}
\tag{LO2}
$$

This includes $r=s$. At $s=m-1$, $\delta_s$ uses precisely the original
terminal label $p_m$. The last outgoing weight is kept even when its
right endpoint has another core. LO2 requires no bound on the number
of distinct cores in the block.

Retain the same probability measure
$\nu_X=L_X^{-1}\sum_{i<m}\delta_i\boldsymbol\delta_{B_i}$ and let
$\mathfrak e_X=\max_{i<m}\delta_i$ denote the original label mesh,
distinct from the prime error $E(u)$. For every $y,h\ge0$,

$$
\boxed{L_X\nu_X([y,y+h])\le
\min\!\left\{L_X,\frac{91}{9}h+1+
(y+h+2\ell_X)^\vartheta+\mathfrak e_X\right\}.}
\tag{LO3}
$$

If the interval contains any actual clock, its indices form one
consecutive block by all-choice monotonicity. On that block,
$B_s-B_r\le h$, $A_s=B_s+t_s\le y+h+2\ell_X$ and
$\delta_s\le\mathfrak e_X$. Apply LO2 and the trivial total-weight
bound. An empty interval has zero weight. All actual $A_r$ tend to
infinity uniformly, so the common start is independent of $y,h$ and
of the tie assignment.

### Total occupation at the original head's spatial resolution

Let $B_{\min,X}=\min_{i<m}B_i$ and
$B_{\max,X}=\max_{i<m}B_i$. For fixed $D>0$, put

$$
I_{y,D}=\left[y,y\exp\!\left(\frac D{\sqrt y}\right)\right],
\qquad y\ge B_{\min,X}/2.
$$

Uniformly over all allowed ties, for sufficiently large original
windows,

$$
\boxed{\sup_{y\ge B_{\min,X}/2}\nu_X(I_{y,D})
\ll_D\frac{(B_{\max,X}+2\ell_X)^\vartheta+
1+\mathfrak e_X}{L_X}.}
\tag{LO4}
$$

A nonempty cell has $y\le B_{\max,X}$, and its length is at most
$2D\sqrt y$ beyond one common start. Apply LO2 to its actual block,
use $A_s\le B_{\max,X}+2\ell_X$, and absorb
$\sqrt{B_{\max,X}}$ into $B_{\max,X}^{21/40}$.
These cells have log-clock width $D/\sqrt y$, corresponding to the
original heights comparable to $\sqrt B$. No height or mask is changed.

In exactly the already paid SC4 region,

$$
\Theta<1,\qquad 1-\Theta<\eta<\frac12,
\qquad \eta\le\frac{1-\Theta}{1-\Theta+21/40},
$$

SC4 gives $B_{\max,X}^{21/40}=o(L_X)$ uniformly in the ties.
The existing $2\ell_X=o(B_{\max,X})$, $L_X\sim\ell_X$ and mesh
bound then give

$$
\boxed{\sup_{\text{allowed ties}}
\sup_{y\ge B_{\min,X}/2}\nu_X(I_{y,D})\longrightarrow0.}
\tag{LO5}
$$

The original supplied $\eta$ is unchanged, and SC4's equality case
remains included. Outside this region, and at $\Theta=1$, LO1--LO4
still apply but no vanishing assertion follows from these bounds.
LO5 controls the total normalized occupation of arbitrarily many
different cores in each cell, rather than only individual atom masses.
It does not provide phase balance, a bandwidth-weighted sampling
estimate or an upper bound for the original signed $G_a$-mean.

LO1--LO5 are source-specific paper applications of the published lower
count and existing inventory/source contracts. The prime estimate
belongs to BHP; no sieve improvement, literature-priority claim, new
Lean declaration or kernel-verification claim is made. The remaining
signed Robin estimate is unproved.

## The same lower count sharpens both retained stock costs

Keep the complete actual sources, all ties and the original fixed
parameters of CR40--CR47 and LO1--LO5. Write, for an actual label,

$$
A=B+t,\qquad D=B-K(B),\qquad
J=\int_{[B,A)}(v-B)\,dK(v).
$$

Fix $c>4$ and use CR40's constant $H_c$. Put
$h_c=H_c\sqrt B$, $e_B=b_0(1+A^\vartheta)$ and
$\mathfrak r_B=w(B)/w(A)$, with the same $b_0=9/100$ and
$\vartheta=21/40$. The symbol $e_B$ here is a lower-increment
allowance, not HC1's CHJ truncation error $e_B(T)$.

### Keep both envelopes on the same terminal layer interval

Translate the complete layer measure on $[B,A)$ to $\mu$ on $[0,t)$.
Its mass is $D$, and the existing finite layer identity is
$J=\int_0^t\mu([z,t))\,dz$. Since $t/B\to0$, eventually $t\le B/2$.
CR40's upper prefix bound and LO1's lower terminal bound give,
for $0\le z\le t$,

$$
\begin{aligned}
\mu([z,t))&\ge D-h_c-cz,\\
\mu([z,t))=K(A)-K(B+z)&\ge b_0(t-z)-e_B.
\end{aligned}
$$

The second line at $z=t$ is trivial; at every other $z$ it is the
weaker linear form of LO1. The intervals and strict endpoints are
those of the same actual inventory. Combining the bounds yields

$$
\mu([z,t))\ge b_0(t-z)
+[D-h_c-b_0t-(c-b_0)z]_+-e_B.
$$

CR40 also gives $D-h_c\le ct$, so the positive-part term has its
entire support in $[0,t]$. Integration gives

$$
\boxed{J\ge\frac{b_0t^2}{2}
+\frac{(D-h_c-b_0t)_+^2}{2(c-b_0)}-e_Bt.}
\tag{ST1}
$$

Now reuse both costs in CR41, $2J+(t-D)^2\le\mathfrak r_Bt^2$.
Substitution gives the actual-source constraint

$$
\boxed{b_0t^2+\frac{(D-h_c-b_0t)_+^2}{c-b_0}
+(t-D)^2\le\mathfrak r_Bt^2+2e_Bt.}
\tag{ST2}
$$

No separately optimal prefix and suffix measures are combined: both
envelopes constrain the same $\mu$, and both curvature costs belong
to the same legal integer competitor. Neither the witness height nor
the prime-power reserve is spent in this calculation. ST1--ST2 hold
beyond a common source start also when $\Theta=1$.

### A strictly smaller coefficient in the unchanged SC4 region

Assume precisely SC4's original fixed-parameter region, displayed
before LO5. Its uniform clock estimate and $t_i\ge\ell_X\sim L_X$
give

$$
\frac{e_{B_i}}{t_i}\to0,\qquad
\frac{h_c}{t_i}\to0,\qquad \mathfrak r_{B_i}\to1
$$

uniformly over all original labels and maximizing ties. LO1 also
gives $D_i/t_i\ge b_0-e_{B_i}/t_i$. CR41 bounds these ratios above
by $1+\sqrt{\mathfrak r_{B_i}}$, since $J\ge0$.

For any limiting ratio $z\ge b_0$, divide ST2 by $t^2$ to get

$$
b_0+\frac{(z-b_0)^2}{c-b_0}+(1-z)^2\le1,
$$

equivalently
$(c+1-b_0)z^2-2cz+cb_0\le0$. Its upper root is
$[c+\sqrt{c(1-b_0)(c-b_0)}]/(c+1-b_0)$.
Taking $c\downarrow4$ yields

$$
\boxed{b_0-o_X(1)\le\frac{D_i}{t_i}
\le\xi_*+o_X(1),\qquad
\xi_*=
\frac{4+\sqrt{4(1-b_0)(4-b_0)}}{5-b_0}
=\frac{400+2\sqrt{35581}}{491}.}
\tag{ST3}
$$

The uniform upper claim means that for every fixed $\varepsilon>0$
there is one common source start with $D_i/t_i\le\xi_*+\varepsilon$
for every original label and tie. First fix $c>4$ with its upper root
below $\xi_*+\varepsilon/2$, then use the uniform vanishing errors.
This does not assert a numerical start or an explicit convergence rate.

Here $\xi_*\approx1.58301<8/5$. Indeed the limiting quadratic at
$z=8/5$ is

$$
(5-b_0)\frac{64}{25}-8\frac85+4b_0
=\frac{36b_0}{25}>0,
$$

and $8/5$ is to the right of its vertex. Thus ST3 strictly improves
CR43's asymptotic stock coefficient in this parameter region.
It neither changes the original $\eta$ nor strengthens CR43 outside
SC4; there the finite allowance $e_Bt$ in ST2 is retained.

### Transfer the improved cost to the same local prime comparison

Reuse CR44's exact common-source identities

$$
E(B)=D+Q(B),\qquad
\psi(A)-\psi(B)-t=D-t+Q(B)-Q(A).
$$

The existing $Q(x)=O(\sqrt x)$ and $A/B\to1$ pay the endpoint
corrections. Hence in SC4, for every fixed $\varepsilon>0$ beyond
one common source start,

$$
\begin{aligned}
E(B_i)&\le(\xi_*+\varepsilon)t_i+O(\sqrt{B_i}),\\
\boxed{\sum_{i<m}\delta_i
\frac{\psi(A_i)-\psi(B_i)-t_i}{\sqrt{B_i}}
\le(\xi_*-1+\varepsilon)V_X^{\rm lag}+O(L_X).}
\end{aligned}
\tag{ST4}
$$

The lag weight is the original
$V_X^{\rm lag}=\sum_{i<m}\delta_it_i/\sqrt{B_i}$.
All original positive weights, their last outgoing endpoint and all
ties are retained. The coefficient $\xi_*-1\approx0.58301$ is
strictly below CR44's $3/5$ only under the stated SC4 condition.
The fixed comparison parameter $a$ has not been reselected.

ST1--ST4 apply the published BHP count and both existing competitor
costs to the same actual layer measure. They are paper applications,
without a new prime theorem, literature-priority or Lean-verification
claim. This stronger local $B$--$A$ comparison does not bound HC3's
future-deficit average minus $aE(B)$. The original signed-head upper
estimate with $C_0<d(1-\kappa)/16$ remains unproved.

## The existing uniform count pays a sharper local comparison on longer lags

The [Guth--Maynard supplier](../Analytic/guthmaynard2024largevalues.md#the-short-interval-input),
Corollary 1.3 of arXiv:2405.20552v2, already gives a uniform prime-count
asymptotic for lengths between $x^{17/30+\epsilon}$ and $x^{99/100}$.
Use that existing theorem directly, without repeating its proof or its
FIB sampling applications. Here its consumer is the original complete
strict inventory between the same actual clocks $B_i$ and $A_i=B_i+t_i$.
The source windows, supplied $\eta$, every maximizing tie and all outgoing
weights remain unchanged.

### Match the interval length using the paid clock ceiling

Put $\Delta=1-\Theta>0$. Assume the original fixed parameters satisfy

$$
\boxed{1-\Theta<\eta<\frac12,\qquad
\eta<\frac{1-\Theta}{1-\Theta+17/30}.}
\tag{SI1}
$$

This is a restriction on the supplied $\eta$, not a choice of a new
oscillation exponent. Fix once an interval exponent
$17/30<r<99/100$ with $\eta\le\Delta/(\Delta+r)$; SI1 permits such
a choice. SC2 and the original $\ell_X=(d/8)X^{1-\eta}\log X$ give

$$
\frac{B_{\max,X}^{r}}{\ell_X}
\ll X^{r\eta/\Delta-(1-\eta)}
(\log X)^{-1-r/\Delta}\longrightarrow0.
$$

The exponent of $X$ is nonpositive, including when
$\eta=\Delta/(\Delta+r)$; the logarithmic exponent is strictly negative.
Consequently $t_i/B_i^r\to\infty$ uniformly in labels and ties.
The existing CR17 supplies $t_i/B_i\to0$. This range is contained in
SC4, but its boundary at $\eta=\Delta/(\Delta+17/30)$ is not included:
the cited theorem requires a fixed positive $\epsilon$.

### Partition a long actual lag into admitted intervals

For one actual label write $A=B+t$ and set $H=(2B)^r$.
Eventually $A\le2B$ and $t/H\to\infty$ uniformly. Put
$n=\lfloor t/H\rfloor\ge1$, $h=t/n$, and
$x_j=B+jh$ for $0\le j<n$. Then

$$
H\le h\le2H,\qquad B\le x_j<A\le2B.
$$

With $\epsilon=r-17/30>0$ fixed, every block meets the supplier's
moving-start conditions:

$$
x_j^{17/30+\epsilon}=x_j^r\le H\le h,
\qquad h\le2(2B)^r\le x_j^{99/100}
$$

beyond a single common start. Thus no assumption that the whole lag
$t$ is at most $B^{99/100}$ is needed. The count theorem on each block is

$$
\pi(x_j+h)-\pi(x_j)=\frac h{\log x_j}
+O_r\bigl(h\exp[-(\log x_j)^{1/4}]\bigr).
$$

For $\theta_1(x)=\sum_{q\le x,\ q\text{ prime}}\log q$, the logarithms
of the primes in $(x_j,x_j+h]$ lie between $\log x_j$ and
$\log(x_j+h)$. Multiplying the upper and lower count estimates by
these endpoint logarithms gives, uniformly over the blocks,

$$
\left|\theta_1(x_j+h)-\theta_1(x_j)-h\right|
\le C_rh\left[
\log(2B)\exp[-(\log B)^{1/4}]
+\frac{H}{B\log B}\right].
$$

The blocks are disjoint in the original right-continuous counting
convention. Summing their full lengths gives $t$, so define

$$
\varepsilon_r(B)=C_r\left[
\log(2B)\exp[-(\log B)^{1/4}]
+\frac{B^{r-1}}{\log B}\right]\longrightarrow0
$$

with an enlarged fixed $C_r$. Then
$|\theta_1(A)-\theta_1(B)-t|\le\varepsilon_r(B)t$.
The existing complete normal form $Q=K-\psi=O(\sqrt x)$ and the
classical higher-power bound $\psi-\theta_1=O(\sqrt x)$ give
$K-\theta_1=O(\sqrt x)$ on all real clocks. These are full cumulative
estimates: strict activation endpoints, simultaneous layers and higher
prime powers are retained, rather than identified with the first-layer
count. Since $A/B\to1$, their endpoint correction is $O(\sqrt B)$.
For the same actual $D=K(A)-K(B)$ this yields

$$
\boxed{|D-t|\le\varepsilon_r(B)t+C\sqrt B,\qquad
\frac{D_i}{t_i}\longrightarrow1}
\tag{SI2}
$$

uniformly over every original label and maximizing tie in SI1.
The last assertion uses $t_i/B_i^r\to\infty$ and $r>1/2$.
No convergence rate in $X$ or numerical supplier start is asserted.

### Retain the absolute local error and the original compensation

Use the same-source identities from CR44 and ST4,
$E(B)=D+Q(B)$ and
$\psi(A)-\psi(B)-t=D-t+Q(B)-Q(A)$. With an enlarged constant,

$$
\begin{aligned}
|E(B_i)-t_i|&\le\varepsilon_r(B_i)t_i+C\sqrt{B_i},\\
|\psi(A_i)-\psi(B_i)-t_i|
&\le\varepsilon_r(B_i)t_i+C\sqrt{B_i}.
\end{aligned}
$$

All original weights are positive. Hence the full outgoing sum,
including the last weight with endpoint $p_m$, satisfies

$$
\boxed{\sum_{i<m}\delta_i
\frac{|\psi(A_i)-\psi(B_i)-t_i|}{\sqrt{B_i}}
\le\sum_{i<m}\delta_i\varepsilon_r(B_i)
\frac{t_i}{\sqrt{B_i}}+CL_X
=o_X(V_X^{\rm lag})+O(L_X).}
\tag{SI3}
$$

The relative little-o is uniform in ties: the actual minimum core clock
tends to infinity, so the supremum of $\varepsilon_r(B_i)$ tends to zero.
This replaces the positive fixed local coefficient in ST4 by a vanishing
relative allowance only in the stricter range SI1. It does not extend
SI1 to $\Theta=1$ or to SC4's remaining parameters.

Finally keep HC3's complete future term

$$
\mathcal H_X=\sum_{i<m}\frac{\delta_i}{\sqrt{B_i}}
\int_1^\infty E(B_iv)k_{\log B_i}(v)\,dv.
$$

Its existing convergence and all original coefficients are unchanged.
The same local estimate, with the original fixed $a$, gives

$$
\boxed{
\left|\mathcal G_X-
(\mathcal H_X-aV_X^{\rm lag})\right|
\le a\sum_{i<m}\delta_i\varepsilon_r(B_i)
\frac{t_i}{\sqrt{B_i}}+C_aL_X.}
\tag{SI4}
$$

In particular the subtraction is retained, with a controlled error
on the same actual clocks; it is not discarded or assigned an independent
sign. The displayed error is $o(V_X^{\rm lag})+O_a(L_X)$.
No bound $V_X^{\rm lag}=O(M_XL_X)$ has been supplied here, so this is
not asserted to be $o(M_XL_X)$. The subexponential relative allowance
from the cited theorem must not be treated as an arbitrary power saving.
The complete future term $\mathcal H_X$ and its joint relation to the
original lag remain unpaid.

SI1--SI4 are an application of the existing uniform count and paid clock
ceiling to the original local interval and compensation. They introduce
no new prime theorem, generic sampling theorem, literature-priority claim
or Lean declaration. The original all-tie signed comparison, its strict
constant remains unproved.

### The same error is below the target scale on the original large-core part

Keep every original index and weight; divide the account only by the
actual condition $B_i\ge X$. Put
$\mathcal I_X^+=\{i<m:B_i\ge X\}$ and retain its complementary indices
in the full target. The original $t_i\le2\ell_X$ gives

$$
V_X^+=\sum_{i\in\mathcal I_X^+}\delta_i\frac{t_i}{\sqrt{B_i}}
\le\frac{2\ell_X}{\sqrt X}L_X
=\frac d4 M_XL_X.
$$

In SI1, $\sup_{B\ge X}\varepsilon_r(B)\to0$, since the displayed
function tends to zero. The SI3 pointwise estimates therefore imply

$$
\boxed{
\sum_{i\in\mathcal I_X^+}\frac{\delta_i}{\sqrt{B_i}}
\bigl(|E(B_i)-t_i|+
|\psi(A_i)-\psi(B_i)-t_i|\bigr)
=o_X(M_XL_X).}
\tag{SI5}
$$

Here $L_X=o(M_XL_X)$ uses the unchanged $\eta<1/2$.
The estimate is uniform in all ties, including an empty large-core part;
its last original outgoing weight is included whenever its index meets
the condition. With

$$
\mathcal G_X^+=\sum_{i\in\mathcal I_X^+}\delta_iG_a(B_i),\qquad
\mathcal H_X^+=\sum_{i\in\mathcal I_X^+}\frac{\delta_i}{\sqrt{B_i}}
\int_1^\infty E(B_iv)k_{\log B_i}(v)\,dv,
$$

the original compensated quantity consequently satisfies

$$
\mathcal G_X^+=\mathcal H_X^+-aV_X^+
+o_X(M_XL_X).
$$

This pays the local replacement error on the actual large-core part at
the original target scale. It does not bound $\mathcal H_X^+$ or its
signed combination, and the original small-core part $B_i<X$ is still
retained and unpaid. No new source family, favorable window or eventual
absence of small cores is inferred. This application keeps SI1's narrower
range and does not assert a global $V_X^{\rm lag}=O(M_XL_X)$.
SI1 has a nonempty supplied-parameter range only when $\Theta>17/30$.


## The existing density estimate pays a growing high-frequency head sector

Reuse the [Guth--Maynard fixed-real-part density supplier](../Analytic/guthmaynard2024largevalues.md#the-zero-density-input-for-cumulative-contributions),
Theorem 1.2 of arXiv:2405.20552v2. Write its exponent as

$$
g(\sigma)=\frac{15(1-\sigma)}{3+5\sigma},\qquad
N(\sigma,T)\le T^{g(\sigma)+o(1)}.
$$

Only finitely many fixed real-part arguments will be used; no uniform
$o(1)$ over moving $\sigma$ is assumed. The actual zeros and their
multiplicities are the same as in the original compensated heads.
This application introduces no density theorem or new zero-free premise.
Keep the original fixed $\Theta,\eta,d,a$, all qualifying full windows,
every maximizing tie and every original outgoing weight.

### Conditions on the original parameters and the fixed cuts

Put $\Delta=1-\Theta>0$, $\mu=1/2-\eta$ and retain SR3's
$\sigma_{\rm safe}=1/2+\Delta(1/2-\eta)/\eta$. Assume

$$
\boxed{\sigma_{\rm safe}>\frac35,\qquad
h_*:=\frac{\eta-\Delta}{2\Delta[1-g(\Theta)]}
<\frac{1-\eta}{2}.}
\tag{DH1}
$$

The original $\Delta<\eta<1/2$ gives
$\sigma_{\rm safe}<\Theta$. Thus DH1 implies $\Theta>3/5$,
$g(\Theta)<1$ and $h_*>0$, so its denominator is positive.
These are additional restrictions on the supplied parameters; $\eta$
is not reselected. Neither SI1 nor SC4 is assumed, and no claim at
$\Theta=1$ is made.

Fix $h_*<h<(1-\eta)/2$ and define

$$
\mathfrak p_h(\sigma)=
\frac{\eta(\sigma-1/2)}{\Delta}+h[g(\sigma)-1].
$$

At the already defined safe boundary,

$$
\mathfrak p_h(\sigma_{\rm safe})
=\mu+h[g(\sigma_{\rm safe})-1]<\mu,
$$

while

$$
\mathfrak p_h(\Theta)-\mu
=\frac{\eta-\Delta}{2\Delta}-h[1-g(\Theta)]<0.
$$

By continuity fix once $3/5<\sigma_0<\sigma_{\rm safe}$ sufficiently
close to $\sigma_{\rm safe}$ that $\mathfrak p_h(\sigma_0)<\mu$.
All these cuts depend only on the original fixed parameters.
Since $g''(\sigma)=1200/(3+5\sigma)^3>0$, the power allowance is
convex on $[\sigma_0,\Theta]$. Its maximum is at an endpoint. Hence

$$
\varepsilon_0:=\mu-
\max\{\mathfrak p_h(\sigma_0),\mathfrak p_h(\Theta)\}>0.
\tag{DH2}
$$

### Apply the density estimate to the complete original coefficients

Keep the exact original coefficient

$$
c_{B,a}(\rho)=s_BF_B(\rho)-\frac{aB^\rho}{\sqrt B\,\rho}
=\frac{B^{\rho-1/2}}{\rho}[J_{\log B}(\rho)-a].
$$

For $B\ge e^2$ and $\rho=\beta+i\gamma$ with $\gamma\ge1$,
MB2's existing degree-two bound and $|\rho|\ge\gamma$ give

$$
|c_{B,a}(\rho)|
\le B^{\beta-1/2}
\left[\frac{1+1/\log B}{\gamma^2}+\frac a\gamma\right]
\le(a+2)\frac{B^{\beta-1/2}}\gamma.
$$

This bounds the entire coefficient, including the original subtraction;
it is not a degree-two-only estimate or a change of compensation.
Put $H_X=X^h$. At the original individual legal heights $\tau_i$, define

$$
\mathcal R_X=2\sum_{i<m}\delta_i
\sum_{\substack{H_X<\gamma\le\tau_i\\\beta>\sigma_0}}
m_\rho|c_{B_i,a}(\rho)|.
$$

Then, uniformly over all original ties and legal height assignments,

$$
\boxed{\mathcal R_X=o(M_XL_X).}
\tag{DH3}
$$

To verify the estimate, choose a fixed finite partition of
$[\sigma_0,\Theta]$ of maximum width $\delta>0$. For a bin with left
endpoint $\sigma_j$, the existing fixed-parameter density bound and
dyadic summation imply, for every sufficiently small fixed $\epsilon>0$,

$$
\sum_{\substack{\gamma>H_X\\\beta\ge\sigma_j}}
\frac{m_\rho}{\gamma}
\ll_{\sigma_j,\epsilon}H_X^{g(\sigma_j)-1+\epsilon}.
$$

Indeed, on $(2^kH_X,2^{k+1}H_X]$ the reciprocal height is at most
$(2^kH_X)^{-1}$ and the count is at most
$C(2^{k+1}H_X)^{g(\sigma_j)+\epsilon}$. The geometric sum converges
when $g(\sigma_0)+\epsilon<1$. The same $\epsilon$ and one common
height start suffice for the finitely many fixed bins.

SC2 gives $B_{\max,X}\ll X^{\eta/\Delta}$ after discarding only its
favorable logarithmic factor. A bin therefore contributes at most

$$
C L_X B_{\max,X}^{\sigma_j+\delta-1/2}
H_X^{g(\sigma_j)-1+\epsilon}
\ll L_X X^{\mathfrak p_h(\sigma_j)+\eta\delta/\Delta+h\epsilon}.
$$

Fix $\delta,\epsilon$ small enough that
$\eta\delta/\Delta+h\epsilon<\varepsilon_0/2$ and
$g(\sigma_0)+\epsilon<1$. DH2 now bounds the finite bin sum by
$O(L_XX^{\mu-\varepsilon_0/2})=o(M_XL_X)$, proving DH3.
Extending the nonnegative absolute sum beyond each actual $\tau_i$ is
used only as an upper bound for the original masked sector. No actual
mask, coefficient, phase or multiplicity is replaced.

This restricted high-real-part reciprocal-height sum is absolutely
convergent because $g(\sigma_0)<1$. It does not make the full compensated
$1/\rho$ series absolutely summable; CR34 and the earlier complete
compensation obstruction remain unchanged. DH3 pays a specified growing
high-frequency sector, not the full signed head or RH.


## The surviving original head has one common cutoff under DH1

Keep DH1--DH3's fixed cuts and the same original core-selected legal
heights from CR45. Since $t_i/B_i\to0$ and $t_i\ge\ell_X$,
one common start has $B_i\ge\ell_X$ uniformly in all labels and ties.
Every original legal $\tau_i\ge(\sqrt{B_i}-4)/4$ is eventually at least
$\sqrt{B_i}/8$. Thus

$$
\frac{H_X}{\min_i\tau_i}
\ll X^{h-(1-\eta)/2}(\log X)^{-1/2}\longrightarrow0.
$$

In particular every original head contains the same actual zero set
with $0<\gamma\le H_X$. Define its unabridged complementary-real-part
contribution

$$
\mathcal P_X^{\rm common}
=2\operatorname{Re}
\sum_{\substack{0<\gamma\le H_X\\\beta>\sigma_0}}
m_\rho\sum_{i<m}\delta_i c_{B_i,a}(\rho).
$$

Finite summation is exchanged only after establishing common membership.
Every coefficient retains its original $J_{\log B_i}(\rho)-a$,
real part, phase and multiplicity; the full original outgoing sum,
including its last endpoint $p_m$, remains inside.

Apply the already proved SR3 directly at the fixed
$\sigma_0<\sigma_{\rm safe}$, rather than at a moving threshold or an
unpaid endpoint. It pays the whole lower-real-part subhead at the
original individual heights. DH3 pays the absolute complementary-real-part
portion above $H_X$. The resulting exact partition of those original
heads therefore gives

$$
\sum_{i<m}\delta_i H_{B_i,a}(\tau_i)
=\mathcal P_X^{\rm common}+o_X(M_XL_X).
$$

Finally reuse HC2's original complete height account, with its
$O_a(L_X)$ discrepancy and $M_X\to\infty$, to obtain

$$
\boxed{\mathcal G_X
=\mathcal P_X^{\rm common}+o_X(M_XL_X).}
\tag{DH4}
$$

The error is uniform in all original maximizing ties and admissible
height assignments. Consequently the original cofinal-full-window,
all-tie upper comparison for $\mathcal G_X$ can be transferred to
$\mathcal P_X^{\rm common}$, and conversely, with an arbitrarily small
fixed loss of strict margin below $d(1-\kappa)/16$. No cofinal window is
created or shortened by the partition.

The cut $H_X$ is a place to split an existing legal head; it is not
asserted to be an admissible CHJ height, and CHJ is not reapplied there.
The original heights have not been optimized to buy a leading saving.
The saving comes from a proved density bound on the original discarded
sector, together with the already paid SR and HC accounts.

For a nonempty parameter example, if the originally supplied
$(\Theta,\eta)=(3/4,13/50)$, then
$\sigma_{\rm safe}=19/26$, $h_*=9/200$ and
$(1-\eta)/2=37/100$. The fixed cuts $h=1/10$, $\sigma_0=7/10$ obey
DH1--DH2: $g(\sigma_0)=9/13$,
$\mathfrak p_h(\sigma_0)=288/1625$,
$\mathfrak p_h(\Theta)=97/450$, and the endpoint margin below
$\mu=6/25$ is $11/450$. This is a conditional parameter example; it
supplies neither an actual value of $\Theta$ nor a replacement for the
original $\eta$.

The common cutoff still grows. Each fixed actual off-critical zero
ultimately lies inside it, so the earlier fixed-zero budget obstruction
is retained. A bound for one fixed zero pair does not bound the growing
common head without a joint family estimate. DH4 proves no cancellation
or upper budget for that head.

DH1--DH4 are source-specific paper applications of the existing density,
coefficient, clock, lower-sector and height suppliers. There is no new
generic density or sampling theorem, literature-priority claim, Lean
declaration or kernel verification. The signed common-head comparison,
the complete original target remains unproved. The Ingham extension
below supplies another parameter range for the same reduction; neither
density application covers $\Theta=1$.


## The published Ingham estimate extends the same head reduction below three fifths

Reuse Chourasiya--Simonič,
[arXiv:2507.15184v2](https://arxiv.org/html/2507.15184v2), Corollary 1
and Table 1, already used for a different coefficient in
[the interpolation note](../Weil/corvalan2023interpolation.md#a-zero-density-contour-for-the-actual-band-coefficient).
For every fixed $1/2<\sigma<1$, their estimate implies

$$
N(\sigma,T)\ll_\sigma T^{d_I(\sigma)}\log^3(2T),\qquad
 d_I(\sigma)=\frac{3(1-\sigma)}{2-\sigma}<1.
$$

The source counts $\beta\ge\sigma$, $0<\gamma\le T$ with
multiplicity and states its bound for $T\ge3\cdot10^{12}$; bounded
lower heights are absorbed into the constant. The published estimate
is used directly. Its exponent improves $g(\sigma)$ for
$1/2<\sigma<7/10$ and agrees at $7/10$.

Keep every original supplier, fixed $\Theta,\eta,d,a$, full window,
maximizing tie, outgoing weight and legal height of DH3--DH4. Suppose
that these originally supplied parameters satisfy

$$
\boxed{\frac12<\Theta\le\frac7{10},\qquad
\Delta<\eta<
 U(\Theta):=\frac{1-\Theta^2}{1+2\Theta-2\Theta^2}.}
\tag{IH1}
$$

Here $\Delta=1-\Theta$, $\mu=1/2-\eta$ and
$\sigma_{\rm safe}=1/2+\Delta\mu/\eta$ retain their meanings.
For this range, $\Delta<U(\Theta)<1/2$, so IH1 is a nonempty
restriction on the original parameters. It does not replace their
supplied $\eta$. Since
$1-d_I(\Theta)=(2\Theta-1)/(2-\Theta)>0$, its upper restriction
is equivalent to

$$
h_I^*:=\frac{\eta-\Delta}{2\Delta[1-d_I(\Theta)]}
<\frac{1-\eta}{2}.
$$

Fix $h_I^*<h<(1-\eta)/2$ and any fixed
$1/2<\sigma_0<\sigma_{\rm safe}<\Theta$. For
$\sigma\in[\sigma_0,\Theta]$, put

$$
\mathfrak p_h^I(\sigma)=
\frac{\eta(\sigma-1/2)}\Delta+h[d_I(\sigma)-1].
$$

Unlike the convex exponent in DH2, $d_I$ is concave. Its needed
power bound follows instead from

$$
(\mathfrak p_h^I)'(\sigma)
=\frac\eta\Delta-\frac{3h}{(2-\sigma)^2}
>1-\frac{150}{169}=\frac{19}{169}>0,
$$

using $\eta/\Delta>1$, $h<1/2$ and
$(2-\sigma)^2\ge169/100$. Consequently

$$
\boxed{\varepsilon_I:=\mu-\mathfrak p_h^I(\Theta)
=h[1-d_I(\Theta)]-\frac{\eta-\Delta}{2\Delta}>0,\qquad
\mathfrak p_h^I(\sigma)\le\mu-\varepsilon_I.}
\tag{IH2}
$$

Apply DH3's finite-bin argument to the same complete coefficient
$c_{B,a}(\rho)$ with $H_X=X^h$, including $\beta=\Theta$ in the
last bin if attained. For each fixed bin left endpoint
$\sigma_j$, the cited density bound and the same dyadic summation give
$\sum_{\gamma>H_X,\,\beta\ge\sigma_j}m_\rho/\gamma
\ll H_X^{d_I(\sigma_j)-1+\epsilon}$, with a common sufficiently
small fixed $\epsilon>0$ over the finitely many bins. Because
$d_I(\sigma_0)<1$, this reciprocal-height sum converges. Choose the
fixed bin width $\delta$ and $\epsilon$ so that
$\eta\delta/\Delta+h\epsilon<\varepsilon_I/2$ and
$d_I(\sigma_0)+\epsilon<1$. The existing coefficient bound and SC2
then give

$$
\boxed{2\sum_{i<m}\delta_i
\sum_{\substack{X^h<\gamma\le\tau_i\\\beta>\sigma_0}}
m_\rho|c_{B_i,a}(\rho)|
\ll L_XX^{\mu-\varepsilon_I/2}=o(M_XL_X).}
\tag{IH3}
$$

As in DH3, extending each nonnegative sum above its original height
is only an upper bound. No coefficient, subtraction, phase or mask
is replaced. The inequality $h<(1-\eta)/2$ puts $X^h$ below every
original legal height at one common start. SR3 pays the full sector
$\beta\le\sigma_0$, and HC2 supplies the same complete height account.
Thus the actual reduction DH4 also holds under IH1:

$$
\boxed{\mathcal G_X=
2\operatorname{Re}
\sum_{\substack{0<\gamma\le X^h\\\beta>\sigma_0}}
m_\rho\sum_{i<m}\delta_i c_{B_i,a}(\rho)
+o(M_XL_X).}
\tag{IH4}
$$

The error has the same uniformity over all original full windows,
ties and legal heights. It transfers their original cofinal upper
comparison with an arbitrarily small fixed loss of strict margin.

For a conditional example outside DH1, take the original parameters
$\Theta=11/20$, $\eta=23/50$. Then
$\mu=1/25$, $\sigma_{\rm safe}=62/115<3/5$,
$d_I(\Theta)=27/29$ and $h_I^*=29/180$.
The fixed cuts $h=1/5$, $\sigma_0=53/100$ satisfy IH1--IH2 with
$\varepsilon_I=7/2610$. This supplies no actual value of $\Theta$
and does not authorize reselecting $\eta$.

IH1--IH4 retain the growing common low head. Every fixed actual
off-critical zero ultimately lies inside it, and its joint signed
upper estimate is still required. The extension excludes $\Theta=1$.
It is an application of existing density, clock, coefficient and height
results to the original source, with no new density theorem,
literature-priority claim, Lean declaration or kernel certification.
The full Robin comparison remains unproved.

## A local frequency cut controls a compact band without a clock ceiling

Keep MB1--MB3's actual source, every original full window and tie,
CR45--CR47's fixed $a$, the positive outgoing weights $\delta_i$,
and the original individual legal heights $\tau_i$. Reuse the
[Huxley density exponent recorded in Guth--Maynard, equation (1.3)](../Analytic/guthmaynard2024largevalues.md#the-zero-density-input-for-cumulative-contributions).
For each fixed $3/4\le\sigma<1$ and fixed $\varepsilon>0$, it gives

$$
N(\sigma,T)\ll_{\sigma,\varepsilon}T^{d_H(\sigma)+\varepsilon},
\qquad d_H(\sigma)=\frac{3(1-\sigma)}{3\sigma-1}.
$$

Fix $5/6<\sigma_0<\sigma_1<1$. Define
$e_h(\sigma)=\sigma-1/2+h[d_H(\sigma)-1]$. Since

$$
e_{1/2}(\sigma)
=\frac{(1-\sigma)(5-6\sigma)}{2(3\sigma-1)}<0,
$$

compactness permits a fixed $0<h<1/2$ with

$$
\epsilon_H:=-\max_{\sigma\in[\sigma_0,\sigma_1]}e_h(\sigma)>0.
\tag{HR1}
$$

The local lower cut is $B_i^h$. Its upper mask remains the actual
$\tau_i\in[(\sqrt{B_i}-4)/4,(\sqrt{B_i}-4)/2]$; hence the lower
cut lies below every legal upper height at a common source start.
For the complete coefficient, DH3's proof already supplies
$|c_{B,a}(\rho)|\le(a+2)B^{\beta-1/2}/\gamma$ for $\gamma\ge1$.
This retains the original $-aB^{\rho-1/2}/\rho$ subtraction.

Apply DH3's finite-bin argument directly in the clock $B$. Choose
disjoint half-open bins $J_j$ covering $[\sigma_0,\sigma_1]$,
closing the last bin at $\sigma_1$, with width at most
$\epsilon_H/4$. Write their endpoints as $\sigma_j,\sigma_{j+1}$.
At each fixed left endpoint $\sigma_j$, dyadic
summation of the cited density bound gives
$\sum_{\gamma>T,\,\beta\ge\sigma_j}m_\rho/\gamma
\ll T^{d_H(\sigma_j)-1+\varepsilon}$.
Choose one fixed $\varepsilon>0$ with
$h\varepsilon\le\epsilon_H/4$ and
$d_H(\sigma_j)+\varepsilon<1$ for every bin. Then

$$
\begin{aligned}
\sum_{\substack{\gamma>B^h\\
\beta\in J_j}}
 m_\rho|c_{B,a}(\rho)|
&\ll B^{\sigma_{j+1}-1/2+h[d_H(\sigma_j)-1+\varepsilon]}\\
&\le B^{-\epsilon_H/2}.
\end{aligned}
\tag{HR2}
$$

Only finitely many fixed real-part parameters are used. Extending
this positive bound beyond $\tau_i$ is an upper estimate for the
selected subhead. Summing the bins and the original residence gives

$$
\boxed{
\mathcal R_X^{\rm band}:=
2\sum_{i<m}\delta_i
\sum_{\substack{B_i^h<\gamma\le\tau_i\\
                 \sigma_0\le\beta\le\sigma_1}}
 m_\rho|c_{B_i,a}(\rho)|
\ll L_Xb_X^{-\epsilon_H/2}
=o(L_X)=o(M_XL_X).}
\tag{HR3}
$$

Here $b_X=\min_{i<m}B_i\to\infty$ and
$\sum_{i<m}\delta_i=L_X$. The constants are uniform over original
windows, ties and legal height assignments. No upper bound on the
core clocks or restriction $\Theta<1$ is used, so HR3 also applies
when $\Theta=1$ on its original supplied parameter range.

For a concrete nonempty choice, take
$\sigma_0=9/10$, $\sigma_1=99/100$ and $h=499/1000$.
The identity $d_H''(\sigma)=36/(3\sigma-1)^3>0$ makes $e_h$ convex,
and its endpoint values are $-93/8500$ and $-69/49250$.
Thus $\epsilon_H=69/49250$ gives
$\mathcal R_X^{\rm band}\ll L_Xb_X^{-69/98500}$.

Deleting exactly this subset from the original weighted real head
changes that head by at most $\mathcal R_X^{\rm band}$. All low
frequencies and real parts outside the fixed band remain in its
complement. No estimate uniform as $\sigma_1\uparrow1$ is established here,
and no sign for that complement is supplied. It is a paper application
of the cited density estimate and existing coefficient bound, with
no new density theorem, literature-priority claim or Lean
certification. The full signed comparison remains unproved.

## Existing bounded-variation quadrature transports every original core tie

Reuse N1--N2, PG1 and the actual real-parameter finite envelope from
[the original full-window source](../ArithSums/trureturing2026extrawindowpairing.md).
PT9 already applies bounded-variation quadrature to the original price-tent
readout at the total clock. Its supplier is S. S. Dragomir, *The Ostrowski
integral inequality for mappings of bounded variation*, Corollary 7,
equations (5.16)--(5.17), printed p.507,
[DOI 10.1017/S0004972700036662](https://doi.org/10.1017/S0004972700036662),
also cited in the [Nicolas comparison note](../ArithSums/nicolas2025comparison.md).
The published mesh-times-variation bound is reused here for the different
core-clock readout. No generic quadrature theorem is proved anew.

Keep the original fixed $\Theta,\eta,d,a$, the full prime-label list,
$t_i=\log p_i$, every outgoing $\delta_i=t_{i+1}-t_i$ for $i<m$, and
its actual boundary $t_m$. Write the original coarse ceiling as
$R_X=\exp(c_RX^{\eta/2})$, where $c_R>0$ is fixed, and reuse the paid
label mesh

$$
\max_{i<m}\delta_i\le\varepsilon_X^{\rm lab}:=
\exp(-5\ell_X/12),\qquad
\ell_X=(d/8)X^{1-\eta}\log X,\qquad L_X=t_m-t_0\sim\ell_X.
$$

For the same finite integer-core domain $\mathcal C_X$, put

$$
\mathcal B_X(t)=\log u_{\min}(t)=\mathcal A_X(t)-t,
\qquad t\in[t_0,t_m].
$$

This is the existing least-core selector, observed at its core clock
rather than its total clock. Real $t$ is an interpolation parameter;
$e^t$ is not declared a new prime label or an actual integer source.

### The actual nested integer chain bounds the number of switches

Let $\mathscr U_X$ be the finite set of all cores active anywhere on
$[t_0,t_m]$, including cores active only at a multiple tie. N2 orders all
choices at distinct parameters. PG1 identifies each active core as the
literal strict inventory at its own clock $t+\log u$. At one parameter,
ordering two different cores orders those clocks as well. Inventory
nesting therefore puts the whole set in one divisibility chain:

$$
V_0\mid V_1\mid\cdots\mid V_{J_X},\qquad
V_0<V_1<\cdots<V_{J_X}.
$$

Every successive quotient is an integer at least two. Hence

$$
\boxed{J_X\log2\le\log V_{J_X}-\log V_0\le R_X.}
\tag{CQ1}
$$

Each genuine envelope switch moves to a strictly larger core, so there
are at most $J_X$ such switches. A switch at $t_0$ is included and one
at $t_m$ is excluded for the outgoing quadrature. Simultaneous activation
masses and intermediate tied cores remain in the chain; they are not
counted as independent prime labels or discarded as exceptional sources.
The least-core clock $\mathcal B_X$ is constant between these switches.

### Apply the existing quadrature bound with every original tie tag

Let $\mathscr B_X=\{\log V_j:0\le j\le J_X\}$ and let
$g:\mathscr B_X\to\mathbb R$ be any bounded readout, with
$F_g=\max_{B\in\mathscr B_X}|g(B)|$. Fix an arbitrary original
maximizing-tie assignment $\mathcal T=(U_i)_{i=0}^m$, and put
$B_i=\log U_i$ as before. Start with the step function
$g(\mathcal B_X(t))$ and, at each original weighted tag $t_i$, assign
it the value $g(B_i)$. Call the resulting function $h_{\mathcal T}$.
It differs from the least-core readout only at finitely many tie points,
so its ordinary integral is unchanged.

There is no variation between switches. At a switch, the two one-sided
values and the assigned value are all bounded by $F_g$; their two jumps
have total size at most $4F_g$. The left boundary needs at most one
such jump, and the unsampled right boundary retains the least-core value.
Thus $\operatorname{Var}_{[t_0,t_m]}h_{\mathcal T}\le4J_XF_g$.
Apply Dragomir's existing arbitrary-partition result to the original
partition $(t_i)$ and its left tags. This gives, uniformly in all ties,

$$
\boxed{
\left|\sum_{i<m}\delta_i g(B_i)
-\int_{t_0}^{t_m}g(\mathcal B_X(t))\,dt\right|
\le4\varepsilon_X^{\rm lab}J_XF_g
\le\frac4{\log2}\varepsilon_X^{\rm lab}R_XF_g.}
\tag{CQ2}
$$

For a complex readout, applying the same supplier to its real and
imaginary parts gives the same bound with $4$ replaced by $8$.
This treatment includes a label lying exactly at a multiple switch.
The last original weight still uses $t_m$; no prime tag is removed,
no arbitrary shortened window is introduced, and no favorable tie is
chosen. The continuous integral records occupation of the same actual
finite integer-core envelope. Its pushforward in the core clock is
still atomic, rather than Lebesgue measure in $B$ or an independent
sampling law.

### Core Mellin readouts have no frequency derivative loss in this transport

For $1/2\le\sigma\le1$ and any $\gamma\in\mathbb R$, take
$g(B)=B^{\sigma-1/2+i\gamma}$. All active core clocks are eventually
greater than one: the original all-tie lower endpoint tends to infinity,
and N2 orders every intervening active core above it. Since $B\le R_X$,
$|g(B)|=B^{\sigma-1/2}\le\sqrt{R_X}$. Consequently

$$
\boxed{
\sup_{\mathcal T}\sup_{\substack{1/2\le\sigma\le1\\\gamma\in\mathbb R}}
\left|\sum_{i<m}\delta_i B_i^{\sigma-1/2+i\gamma}
-\int_{t_0}^{t_m}\mathcal B_X(t)^{\sigma-1/2+i\gamma}\,dt\right|
\le\frac8{\log2}\varepsilon_X^{\rm lab}R_X^{3/2}=o_X(1).}
\tag{CQ3}
$$

Indeed the logarithm of the last scale is
$-5\ell_X/12+(3/2)c_RX^{\eta/2}\to-\infty$, because the unchanged
$\eta<1/2$ implies $1-\eta>\eta/2$. The bound uses only the readout's
magnitude, not a derivative in $\gamma$. It is therefore uniform in
frequency and retains actual real parts and phases.

CQ3 controls only transport error. It does not make the continuous
Mellin integral small or impose a favorable phase distribution. A uniform
error for one readout cannot be summed over an infinite zero family
without a separately paid coefficient sum. CQ1--CQ3 are applications of
the existing actual-source and quadrature suppliers, without a new
sampling theorem, literature-priority claim or Lean verification.
No $\Theta<1$, SI1, SC4 or DH1 condition is needed for this transport.
The original signed comparison remains unproved.

## The complete compensated sum has a tie-independent continuous account

Keep CQ1--CQ3's actual finite core selector and every original full-window
endpoint. Reuse the [Trudgian all-prime-power PNT bound](../Weil/trudgian2014pnt.md),
Theorem 1 of arXiv:1401.2689v2. Its recorded modulus $b(\log v)$ satisfies
$(\log v)^2b(\log v)\to0$. Thus some fixed $C_{\rm PNT}$ and one common
real start give

$$
|E(v)|=|v-\psi(v)|\le C_{\rm PNT}\frac v{\log^2v}.
$$

This is a weaker consequence of the existing unconditional supplier,
not a new prime-error theorem, an RH premise or an estimate at selected
phases. Every prime power and the weak endpoint convention of $\psi$
remain. The lower endpoint's original all-tie core clock tends to
infinity; N2 therefore puts every intervening active core above this
same PNT start after enlarging only the common source start.

### A coarse majorant pays the whole improper future integral

For an active core clock $B$, let $L=\log B\ge1$ and use the original
HC3 kernel, subtraction and infinite upper endpoint. Directly applying
the reused PNT bound gives

$$
\begin{aligned}
\left|\int_1^\infty E(Bv)k_L(v)\,dv\right|
&\le C_{\rm PNT}B
\int_1^\infty\frac{v k_L(v)}{(L+\log v)^2}\,dv\\
&=C_{\rm PNT}BL
\int_0^\infty\frac{1+L+y}{(L+y)^4}\,dy\\
&=C_{\rm PNT}B\left(\frac1{2L}+\frac1{3L^2}\right).
\end{aligned}
$$

The last integral is absolutely convergent. It integrates the complete
future error majorant, rather than using the nonintegrable coarse bound
$|E(Bv)|=O(Bv)$ with the same kernel. Applying the same PNT supplier
also to the retained local subtraction yields

$$
\boxed{
|G_a(B)|\le C_{\rm PNT}\sqrt B
\left[\frac1{2\log B}+\frac{a+1/3}{\log^2 B}\right]
\le C_{\rm PNT}(a+5/6)\sqrt{R_X}.}
\tag{CQ4}
$$

This is only a coarse absolute majorant for quadrature. It is not the
original $M_X$-scale signed upper estimate, and the favorable PNT
decay has not been promoted to a saving on that target.

### Apply the original quadrature to the entire compensated readout

Define the same-envelope continuous account

$$
\mathcal J_X=\int_{t_0}^{t_m}G_a(\mathcal B_X(t))\,dt.
$$

It uses the original full label interval, actual integer-core response,
complete future prime-deficit average and fixed original $a$. CQ2 and
CQ4 give uniformly in every original maximizing-tie assignment

$$
\boxed{
\sup_{\mathcal T}
|\mathcal G_{X,\mathcal T}-\mathcal J_X|
\le\frac{4C_{\rm PNT}(a+5/6)}{\log2}
\varepsilon_X^{\rm lab}R_X^{3/2}=o_X(1).}
\tag{CQ5}
$$

The scale tends to zero by the already established exponent comparison
in CQ3. In particular, any two allowed original tie assignments have
compensated sums differing by $o_X(1)$, not just a relative stock error.
The original full-window estimate with a constant strictly below
$C_*=d(1-\kappa)/16$ is consequently equivalent to the estimate

$$
\mathcal J_X\le C_0 M_XL_X,\qquad C_0<C_*,
\qquad M_X=X^{1/2-\eta}\log X,
$$

with an arbitrarily small fixed loss of strict margin in either
direction. Indeed $M_XL_X\to\infty$ and CQ5 pays the absolute difference
uniformly in all ties on each original window. Both statements keep
one common cofinal sequence of qualifying original full windows;
CQ5 does not prove that a favorable sequence exists.

No $\Theta<1$, SI1, SC4 or DH1 assumption is used in CQ4--CQ5.
Thus this transfer also applies when $\Theta=1$, under the same original
source suppliers. It neither changes $\eta$ nor transports a free-center
average onto the original source without paying that transport.
The measure in $B$ is still the occupation of $\mathcal B_X(t)$,
including all its skips and constant-core branches; no smooth inverse
inventory, Fourier decay or phase independence follows.

### The already reduced common head transports by the same account

If DH1 or IH1 holds, retain the corresponding actual growing cutoff $H_X=X^h$,
fixed real-part cut $\sigma_0$ and exact common-head readout

$$
P_X(B)=2\operatorname{Re}
\sum_{\substack{0<\gamma\le H_X\\\beta>\sigma_0}}
 m_\rho c_{B,a}(\rho).
$$

The existing complete coefficient majorants and zero-count consequence,
as already used in SR1, give
$\sup_{B\in\mathscr B_X}|P_X(B)|
\ll_a\sqrt{R_X}(1+\log^2H_X)$.
CQ2 pays its transport by
$O_a(\varepsilon_X^{\rm lab}R_X^{3/2}(1+\log^2H_X))=o_X(1)$.
Reuse DH4 or IH4 once and exchange only its finite common sum to obtain

$$
\boxed{
\mathcal J_X=
2\operatorname{Re}
\sum_{\substack{0<\gamma\le H_X\\\beta>\sigma_0}}
 m_\rho\int_{t_0}^{t_m}
 c_{\mathcal B_X(t),a}(\rho)\,dt
+o_X(M_XL_X).}
\tag{CQ6}
$$

The original subtraction, real parts, phases and multiplicities remain.
No explicit formula is applied at $H_X$, no original legal mask is
optimized, and no error is summed over an infinite compensated series.
CQ6 is a quantitative continuous representation of the same unpaid
common head; its growing joint signed bound is still required.

CQ4--CQ6 are source-specific paper applications of existing PNT,
quadrature and spectral suppliers. They supply no new PNT, generic
sampling theorem, literature-priority claim, Lean declaration or kernel
verification. The actual continuous signed estimate, original Robin
comparison remains unproved.

## The existing PNT modulus bounds original clocks also at supremum one

Work conditionally under the original H1 source hypotheses. Assume RH
failure, retain the actual zero-real-part supremum and supplied parameters

$$
\Theta\in(1/2,1],\qquad 1-\Theta<\eta<1/2,\qquad d>0,
\qquad 0<\kappa<1,\qquad 0<a<5\kappa/8.
$$

Here $\eta$ is the original H1/CR19 exponent denoted $b$ there;
$a$ is CR45--CR47's fixed compensation parameter. Keep all original
labels $t_i=\log p_i$, $i=0,\ldots,m$, their full window and every
maximizing tie. Reuse the original unabridged CR19 height and
[Trudgian's all-prime-power PNT modulus](../Weil/trudgian2014pnt.md),
Theorem 1 of arXiv:1401.2689v2. Write

$$
r_{\rm PNT}=6.455,\qquad
 a_{\rm PNT}=\sqrt{\frac8{17\pi}},\qquad
b(y)=a_{\rm PNT}(y/r_{\rm PNT})^{1/4}
 e^{-\sqrt{y/r_{\rm PNT}}}.
$$

These are the supplier's constants; $a_{\rm PNT}$ is unrelated to the
original compensation parameter $a$. Its bound is
$|\psi(v)-v|/v\le b(\log v)$ for every real $v\ge23$.
Keep N1/N2's exact ceiling $R$ and common finite source domain

$$
\mathcal C_X=\{u\in\mathbb N_{>0}:5040\mid u,\ \log u\le R,
\ \text{every prime divisor of }u\text{ is at most }R\},
\qquad h\in[\ell_X,2\ell_X].
$$

This is the original finite integer-core domain, not a real relaxation.
Let $\mathcal U_i$ be its entire set of active cores at $h=t_i$ and put

$$
B^{\rm end}_{\max,X}
=\max_{0\le i\le m}\ \max_{u\in\mathcal U_i}\log u.
$$

This maximum includes the terminal label and all its ties. The existing
weighted-label maximum $B_{\max,X}=\max_{i<m}B_i$ for any original
tie assignment is at most $B^{\rm end}_{\max,X}$.
All original core clocks tend uniformly to infinity. Choose one common
existential source start for N1/N2, every original label and endpoint tie,
all intervening active cores, CR19's nonnegative removal term, $B\ge23$,
$B\ge e^2$, $L=\log B>1$ and, in CP3, $\sigma_X\le1$.
No numeric start is supplied. No additional $\Theta<1$ supplier or
short-interval hypothesis is used; the inherited source hypotheses remain.

### Consume the complete integral and the retained height once

In the original improper integral, the change $v=e^y$ gives

$$
|I_\psi(B)|\le\int_L^\infty b(y)\frac{1+y}{y^2}\,dy
\le2a_{\rm PNT}r_{\rm PNT}^{-1/4}
 \int_L^\infty y^{-3/4}e^{-\sqrt{y/r_{\rm PNT}}}\,dy.
$$

With $z=\sqrt{y/r_{\rm PNT}}$, this is at most

$$
4a_{\rm PNT}\int_{\sqrt{L/r_{\rm PNT}}}^\infty z^{-1/2}e^{-z}\,dz
\le4a_{\rm PNT}r_{\rm PNT}^{1/4}L^{-1/4}
 e^{-\sqrt{L/r_{\rm PNT}}}.
$$

For each original label and tie, every future endpoint, prime power
and complete coefficient of the original integral remains. CR19's nonnegative second term may be dropped
from its lower bound, yielding $-I_\psi(B)\ge(d/2)X^{-\eta}$.
The same response therefore satisfies

$$
\sqrt{L/r_{\rm PNT}}+\frac14\log L
\le\eta\log X+
\log\frac{8a_{\rm PNT}r_{\rm PNT}^{1/4}}d.
$$

Put $C_d=\max\{0,\log(8a_{\rm PNT}r_{\rm PNT}^{1/4}/d)\}$.
Since $L>1$, this proves uniformly in every original label and tie

$$
\boxed{
\log B^{\rm end}_{\max,X}\le r_{\rm PNT}(\eta\log X+C_d)^2.}
\tag{CP1}
$$

This is a necessary bound on the same actual cores, obtained by comparing
the already retained height with an existing unconditional integral
majorant. It creates no second positive reserve. The original finite
domain $\mathcal C_X$, parameter range $[\ell_X,2\ell_X]$ and exact
ceiling $R$ are unchanged; CP1 bounds the clocks selected inside them. N2 also puts all intervening real-parameter active
cores below the largest original endpoint core, so the same bound
applies to their clocks. Where $\Theta<1$, SC2's stronger polynomial
ceiling remains available. CP1 additionally covers $\Theta=1$.

### The whole critical-line subhead is below scale for every original exponent

At the original individual legal heights, reuse SR1 with $\sigma=1/2$.
Positive original weights and CP1 give

$$
\boxed{
\frac{|S_X^{\le1/2}|}{M_XL_X}
\ll_{\eta,d,a}
X^{-(1/2-\eta)}(\log X)^3\longrightarrow0,
\qquad M_X=X^{1/2-\eta}\log X.}
\tag{CP2}
$$

All ties, real parts, multiplicities and original masks remain.
This holds throughout the inherited range $1-\Theta<\eta<1/2$;
when $\Theta=1$ that range is $0<\eta<1/2$. It extends the
critical-line conclusion that SR5 alone supplied only
for $\eta\le1/4$. It uses neither SC2 nor an assumed phase cancellation.

### A shrinking real-part band also has a paid bound

Fix a constant

$$
0<\zeta<\frac{1/2-\eta}{r_{\rm PNT}\eta^2},\qquad
\sigma_X=\frac12+\frac\zeta{\log X},\qquad
\epsilon_\zeta=\frac12-\eta-r_{\rm PNT}\eta^2\zeta>0.
$$

The proof of SR1 uses the full reciprocal-square sum and the full
reciprocal-height partial sum. Its constant is independent of the
real-part threshold: for $B\ge e^2$, simply bound every retained
$B^{\beta-1/2}$ by $B^{\sigma_X-1/2}$. Thus it may be applied at this
moving cut without a uniform moving-parameter density theorem.
Since $B_{\max,X}\le B^{\rm end}_{\max,X}$, CP1 gives
$B_{\max,X}^{\sigma_X-1/2}\ll_{\eta,d,\zeta}
X^{r_{\rm PNT}\eta^2\zeta}$ and
$1+\log^2 B_{\max,X}=O_{\eta,d}((\log X)^4)$.
Consequently the same original subhead satisfies

$$
\boxed{
\frac{|S_X^{\le\sigma_X}|}{M_XL_X}
\ll_{\eta,d,a,\zeta}
X^{-\epsilon_\zeta}(\log X)^3\longrightarrow0.}
\tag{CP3}
$$

This conclusion retains all original legal height assignments and holds
also when $\Theta=1$. No endpoint atom is moved: the sector is defined
by the inclusive actual condition $\beta\le\sigma_X$ and its complement
is retained. The extra band above the critical line shrinks to it. Every fixed actual
zero with $\beta>1/2$ eventually remains outside the retained sector;
zeros with $\beta<1/2$ remain included. CP3 supplies no fixed-width
zero-free region or signed bound for the remaining head.

CP1--CP3 are applications of the existing PNT, complete-height and
coefficient suppliers to the original selected source. They introduce
no PNT or density theorem, literature-priority claim, Lean declaration
or kernel verification. The complementary signed comparison remains unproved.

## The retained stronger PNT narrows the same unpaid real-part sector

Keep CP1--CP3's original conditional source hypotheses, fixed supplied
$\Theta,\eta,d,\kappa,a$, exact N1/N2 finite domain and full parameter
window, every original label including $t_m$, and every maximizing tie.
Use the same endpoint-inclusive $B^{\rm end}_{\max,X}$ and weighted
$B_{\max,X}\le B^{\rm end}_{\max,X}$. The original source clock is
$B=\log u$; below $U_X=\log X$ and $L=\log B$ are different quantities.
All starts are common existential starts in the original fixed parameters
and the auxiliary constants below, never label- or tie-dependent.

### Reuse the published PNT shape and its existing inverse scale

The [Nicolas supplier note](../ArithSums/nicolas2025comparison.md)
already records Fiori--Jaskari, arXiv:2609.23222v2, Theorem 1.1 and
Table 1, and its complete-integral consequence. Put

$$
V(y)=\frac{y^{3/5}}{(\log y)^{1/5}},\qquad
D=\frac52\left(\frac53\right)^{1/5}
 \left(\frac{2000}{161967}\right)^{3/5}.
$$

At sufficiently large real arguments the source's extra exponential
factor is at least one. Thus its leading $D$ supplies, for any fixed
$0<c<D$, the already used complete-future majorant

$$
|I_\psi(B)|\le C_c e^{-cV(\log B)}.
$$

The loss $D-c$ absorbs the integrated kernel's polynomial factor;
all prime powers and the improper upper endpoint remain. The source
statement and table are reused: this application does not independently
audit the external analytic proof or computations. It asserts no new
PNT or generic integration theorem.

Reuse CP1's original CR19 consequence
$-I_\psi(B)\ge(d/2)X^{-\eta}$ for every original label and tie.
Combining the two bounds on that same response gives

$$
cV(L)\le\eta U_X+\log(2C_c/d).
\tag{VC1}
$$

The [existing inverse-scale calculation](../Analytic/ng2004summatorymobius.md),
(N5), is the identity
$V(KU^{5/3}(\log U)^{1/3})\sim K^{3/5}(3/5)^{1/5}U$.
Its variables map here to $U=U_X$, its original cutoff logarithm to
$L=\log B$, and its target exponent $1/2$ to the original supplied
$\eta$. No Mertens or odd-prefix bound from that note is transported
to this different arithmetic response; only its scalar inverse is reused.

Fix $K>0$ satisfying

$$
D(3/5)^{1/5}K^{3/5}>\eta.
$$

Choose a fixed $c<D$ still satisfying
$c(3/5)^{1/5}K^{3/5}>\eta$. Eventual monotonicity of $V$ and the
reused inverse imply that $L\ge KU_X^{5/3}(\log U_X)^{1/3}$ would
contradict VC1. Therefore, with every original endpoint and tie retained,

$$
\boxed{
\log B^{\rm end}_{\max,X}
\le K(\log X)^{5/3}(\log\log X)^{1/3}.}
\tag{VC2}
$$

N2 gives the same ceiling for intervening active real-parameter clocks;
those labels do not create new prime-labelled sources. VC2 is a necessary
restriction inside the unchanged source domain, not a new positive reserve.
It includes $\Theta=1$. Where $\Theta<1$, SC2's polynomial source-clock
ceiling remains stronger. Neither the original $\eta$ nor $a$ is reselected.

### Apply the unchanged full coefficient majorant to the wider shrinking band

Reuse SR1 and CP3's threshold-independent absolute majorant. Fix

$$
0<\zeta<\frac{1/2-\eta}{K},\qquad
\widetilde\sigma_X=\frac12+
 \frac{\zeta}{(\log X)^{2/3}(\log\log X)^{1/3}},\qquad
\widetilde\epsilon_\zeta=\frac12-\eta-K\zeta>0.
$$

One common start makes $\widetilde\sigma_X\le1$. VC2 supplies
$B_{\max,X}^{\widetilde\sigma_X-1/2}\le X^{K\zeta}$ and
$1+\log^2 B_{\max,X}=O_K((\log X)^{10/3}(\log\log X)^{2/3})$.
With the original positive outgoing weights summing to $L_X$ and
$M_X=X^{1/2-\eta}\log X$, the same retained subhead obeys

$$
\boxed{
\frac{|S_X^{\le\widetilde\sigma_X}|}{M_XL_X}
\ll_{\eta,d,a,K,\zeta}
X^{-\widetilde\epsilon_\zeta}
 (\log X)^{7/3}(\log\log X)^{2/3}\longrightarrow0.}
\tag{VC3}
$$

The same SR1 majorant applied separately at $\sigma=1/2$ gives its
critical-line subhead this bound with $\widetilde\epsilon_0=1/2-\eta$. Relative to CP3's $1/\log X$ width,
the new band has a larger scale by
$(\log X/\log\log X)^{1/3}$, up to the fixed allowed constants.
This is a consequence of the existing stronger PNT shape at the actual
source clocks, not a new density theorem or moving-parameter density claim.

All original legal height masks, real parts, phases and multiplicities
remain. The complement uses the actual strict condition
$\beta>\widetilde\sigma_X$ and is not discarded. Every fixed zero with
$\beta>1/2$ eventually remains in that unpaid complement; zeros with
$\beta<1/2$ remain in the controlled sector. No positive-width zero-free
region is obtained. The existing removal account permits an arbitrarily
small fixed loss of the strict signed margin, but VC3 supplies no signed
bound for the complementary head or the actual continuous integral.

VC1--VC3 are source-specific paper applications of retained external
PNT, full-height, inverse-scale and coefficient results. They establish
no literature-priority claim, new generic theorem, Lean declaration or
kernel verification. The original full-window signed comparison remains unproved.

## The preserved height and lag gains have a larger joint lower margin

Keep CP1's original conditional source hypotheses, including
$\Theta\in(1/2,1]$, the supplied $1-\Theta<\eta<1/2$, $d>0$,
$0<\kappa<1$, and the original $0<a<5\kappa/8$. Every original
full window, label, maximizing tie and outgoing weight is retained.
Use the same $A=B+t$, $B=\log u$, $t=\log p$, strict actual core,
and $M_X=X^{1/2-\eta}\log X$. This application consumes CR19,
CR43--CR44 and HC1--HC3; it introduces no new height or prime-error
supplier.

### Combine both positive source terms before splitting by core size

First fix any positive capacity coefficient $C$ with $aC<1$ for which
one constant $H_C$ and a common source start supply
$E(B)\le Ct+H_C\sqrt B$. CR18--CR19, at that same core and
with their complete positive reserves retained, then give

$$
G_a(B)\ge
\frac d2\sqrt B\log B\,X^{-\eta}
+(\chi_{p,u}-aC)\frac t{\sqrt B}-aH_C,
\qquad \chi_{p,u}\longrightarrow1.
\tag{JM1}
$$

The height and removal gain have not been counted as independent
copies of the same contribution: JM1 is their single original CR19
account, followed by the one-sided local error bound.
Put $z=B/X$. Since $t\ge\ell_X=(d/8)X^{1-\eta}\log X$,
division by $M_X$ yields

$$
\frac{G_a(B)}{M_X}\ge
\frac d2\sqrt z\frac{\log B}{\log X}
+\frac d8\frac{\chi_{p,u}-aC}{\sqrt z}
-\frac{aH_C}{M_X}.
\tag{JM2}
$$

CR17 and $t\ge\ell_X$ imply $B/\ell_X\to\infty$ uniformly.
Consequently $\log B/\log X\ge(1-\eta)/2$ beyond one common start.
The second positive term in JM2 excludes $z\to0$ from any sequence
with bounded normalized response, and the first excludes $z\to\infty$.
On each fixed compact subinterval of $(0,\infty)$,
$\log B/\log X=1+\log z/\log X\to1$ uniformly. Thus the ordinary
arithmetic--geometric mean inequality, applied on that compact interval,
gives the uniform lower limit $(d/2)\sqrt{1-aC}$.
The two excluded tails have arbitrarily large lower bounds; they are
not deleted source configurations. CR44 supplies this hypothesis for every fixed $C>8/5$. For each
requested positive error, first choose such a fixed $C$ close enough
to $8/5$ that $aC<1$ and the limiting margin loses less than half
that error, and then choose one common source start. This gives

$$
\boxed{
R_0:=\frac d2\sqrt{1-\frac85a},\qquad
\forall\epsilon>0\quad
G_a(B_i)\ge(R_0-\epsilon)M_X
\quad\text{for every original label and tie eventually}.}
\tag{JM3}
$$

The original restriction on $a$ makes the square root strictly positive.
It also gives $R_0>(d/2)\sqrt{1-\kappa}>d(1-\kappa)/16$.
There is no assumption $B\ge X$, no lag-to-square-root divergence
requirement, and no additional $\Theta<1$ premise in JM1--JM3.
The existing AM--GM inequality is reused; no new generic minimization
theorem or attainability of the minimizing core ratio is claimed.

All original weights are positive. HC2 and CQ5 therefore transport
JM3, with an arbitrarily small fixed loss, to each original head for
every admissible individual height assignment satisfying CR45 and
to the same actual continuous integral:

$$
\mathcal G_{X,\mathcal T}\ge(R_0-\epsilon)M_XL_X,\qquad
S_X(\boldsymbol T)\ge(R_0-\epsilon)M_XL_X,\qquad
\mathcal J_X\ge(R_0-\epsilon)M_XL_X.
\tag{JM4}
$$

These hold eventually on every qualifying full window, every allowed
maximizing-tie assignment $\mathcal T$ and every admissible height
assignment $\boldsymbol T$. The integral is CQ5's
$\mathcal J_X=\int_{t_0}^{t_m}G_a(\mathcal B_X(t))\,dt$, distinct
from the local layer work $J$ below. HC2's $O_a(L_X)$ and CQ5's
$o(1)$ errors are below that scale. In particular, a same-source upper estimate with any fixed
$C_0<R_0$ on a common cofinal sequence of original full windows
would already contradict this RH-failure source. This pays a larger
available lower margin; it does **not** supply that upper estimate,
favorable windows, phase cancellation or the original signed target.
Neither the target nor the RH completion criterion is replaced by
the local bounds below.

## Published uniform counts sharpen capacity at the actual lag scale

Keep JM1--JM4's original source, all full windows and maximizing ties,
and the original fixed $\eta,a$. For this additional application put
$\Delta=1-\Theta>0$ and

$$
\omega=\frac{\Delta(1-\eta)}{\eta},\qquad
\frac12<\omega\le\frac{17}{30}.
\tag{LS1}
$$

When $\omega>17/30$, the stronger existing SI1--SI3 already give
$D/t\to1$ and are reused instead. LS1 includes the boundary
$\omega=17/30$ that SI1's strict condition does not cover. Write
$D=K(A)-K(B)=B-K(B)$ and use the same complete actual layer
measure $\mu$ on $[0,t)$, with work $J=\int r\,d\mu(r)$.
The strict endpoint conventions and all simultaneous higher layers
are unchanged. This local $J$ is distinct from CQ5's $\mathcal J_X$.

### The source floor pays a fixed-exponent blocking allowance

Fix $1/2<s<\omega$. SC2 and the unchanged source floor give

$$
\frac{B_{\max,X}^{s}}{\ell_X}
\ll X^{s\eta/\Delta-(1-\eta)}
(\log X)^{-1-s/\Delta}\longrightarrow0.
\tag{LS2}
$$

In particular $(B^s+\sqrt B)/t\to0$ uniformly on every original
label and tie. All auxiliary exponents and coefficients below are
fixed before selecting one common source start.

The [Iwaniec published count](../Scale/iwaniec1982bruntitchmarsh.md),
Theorem 14 and the final paragraph on printed p.121, supplies, for
every fixed $C>4/(1+s)$, an all-centre bound
$\pi(x+x^s)-\pi(x)\le Cx^s/\log x$ beyond one start.
For any fixed $c>4/(1+s)$ choose $4/(1+s)<C<c$.
First-layer activations in $[B,B+z)$ still come from actual primes
in $(B-1,B+z)$. Starting at $x_0=B-1$, take
$x_{j+1}=x_j+x_j^s$ until these consecutive intervals cover that
actual prefix. Since $0\le z\le t=o(B)$, all block endpoints are
$B(1+o_X(1))$, and the last overhang is $O(B^s)$ uniformly in $z$.
In each block the logarithmic prime weights multiply the count by
at most $\log(x_j+x_j^s)$; their ratio to $\log x_j$ tends to one.
The fixed slack from $C$ to $c$ absorbs that ratio.

Summing the blocks and adding only CR40's already supplied complete
higher-layer mass gives

$$
\boxed{\mu([0,z))\le cz+h_{s,c}(B),\qquad
h_{s,c}(B)=O_{s,c}(B^s)+O(\sqrt B)=o_X(t),
\quad 0\le z\le t.}
\tag{LS3}
$$

The zero-length prefix is trivial. All incomplete blocks are paid,
and no centre, original prime tag, tie or exceptional interval is
discarded. This uses a stronger published count, rather than
repeating the existing sieve proof. The published Section 6 states
its results without proofs; that external proof is not independently
audited here. For $s<1$ its $4/(1+s)$ coefficient is strictly smaller
than the $2/s$ supplied by the recorded uniform Ramaré--Schlage-Puchta
bound at the same blocking scale.

### Consume the same two-cost calculation and BHP terminal envelope

CR41 and the existing finite layer integration before CR42 now give

$$
\frac{(D-h_{s,c}(B))_+^2}{c}+(t-D)^2
\le\mathfrak r_Bt^2,\qquad \mathfrak r_B\to1.
$$

The algebra only requires a positive capacity coefficient, not CR40's
old $c>4$ supplier restriction. For each requested error, first fix
$s<\omega$ sufficiently close to $\omega$, then fix
$c>4/(1+s)$ sufficiently close to that threshold, and finally take
one common start for the vanishing errors. The existing upper root
$2c/(c+1)$ therefore yields

$$
\boxed{\frac Dt\le\frac8{5+\omega}+o_X(1).}
\tag{LS4}
$$

This is uniformly below $8/5$ throughout LS1. If
$21/40\le\omega\le17/30$, SC2 also pays ST1's BHP terminal
allowance $e_B/t\to0$, including equality at $21/40$ by its negative
logarithmic factor. LS3 and that existing lower terminal envelope
constrain the same $\mu$. Consume ST1--ST2's already derived root

$$
\xi(c,b)=\frac{c+\sqrt{c(1-b)(c-b)}}{c+1-b},
\qquad c>b,\quad0<b<1.
$$

The same fixed-coefficient/common-start order gives

$$
\boxed{\frac Dt\le
\xi\!\left(\frac4{1+\omega},\frac9{100}\right)+o_X(1).}
\tag{LS5}
$$

At $\omega=21/40$ its upper coefficient is approximately
$1.43839661$, below ST3's $1.583011267$. These are formula values,
not arithmetic attainability or sharpness claims.

### Independent two-sided counts above the strict eleven-twentieths cut

If $11/20<\omega\le17/30$, fix one sufficiently small positive
$\varepsilon$ with $s=11/20+\varepsilon<\omega$. The independent
[Baker--Harman--Pintz Theorem 3(I)](../Scale/bakerharmanpintz1997goldbach.md),
printed p.4, at $q=1$, supplies the constants $0.99$ and $1.01$
for every sufficiently large centre and every length
$x^s\le M\le x/\log x$. In particular $M=x^s$ is admitted.
Fix also $c>1.01$ and $0<b<0.99$.

Backward blocks $x_{j+1}=x_j-x_j^s$ from the actual prefix's
right endpoint cover $(B-1,B+z)$ at an overhang cost $O(B^s)$.
Their upper counts and each prime's own logarithmic weight give
$\mu([0,z))\le cz+h_B$, with
$h_B=O_{s,c}(B^s)+O(\sqrt B)$.
For the terminal part retain only primes in $(B+z,A-1]$, whose
first-layer activations lie strictly inside $(B+z,A)$. Complete
backward blocks from $A-1$ leave uncovered length $O(B^s)$,
including the empty or shorter-than-one-block case. The fixed slack
below $0.99$ absorbs the ratio of the smallest logarithmic prime
weight to the block's $\log x$. Thus the same complete measure has

$$
\mu([z,t))\ge b(t-z)-e_B,\qquad
e_B=O_{s,b}(1+B^s)=o_X(t),\quad0\le z\le t.
$$

Higher layers are nonnegative in this lower estimate and remain
paid in the upper estimate. Both envelopes concern the same actual
measure. Reuse ST1--ST2's existing competitor root, first choosing
fixed $c\downarrow1.01$ and $b\uparrow0.99$ to each requested
precision and then one common source start. This gives

$$
\boxed{0.99-o_X(1)\le\frac Dt
\le q_{\rm BHP}+o_X(1),\qquad
q_{\rm BHP}=\xi(1.01,0.99)\approx1.004130069.}
\tag{LS6a}
$$

The strict $\omega>11/20$ condition, fixed epsilon and published
length upper bound are retained. The full external analytic proof
and its numerical estimates are not independently re-audited.
BHP's printed p.4 also reports serious errors in Lou--Yao [19].
Its bibliography reference has not been bound to a title and year
from the inspected excerpt. Neither Lou--Yao 1992 nor Lou--Yao 1993
is used as a supplier in the displayed coefficient below; their
printed statements remain recorded in their respective citation
notes, without a theorem-refutation claim. In particular the
near-unit $6/11<\omega\le11/20$ coefficient is not asserted;
LS5's independently supplied coefficient remains available there.

### Transfer the improved stock to the original local account and margin

The selected published inputs supply the following usable coefficient;
this is not a best-known or optimal-constant assertion:

$$
q(\omega)=
\begin{cases}
8/(5+\omega),&1/2<\omega<21/40,\\
\xi(4/(1+\omega),9/100),&21/40\le\omega\le11/20,\\
q_{\rm BHP},&11/20<\omega\le17/30.
\end{cases}
$$

Reuse CR44's exact identities
$E(B)=D+Q(B)$ and
$\psi(A)-\psi(B)-t=D-t+Q(B)-Q(A)$, with the same
$Q(x)=O(\sqrt x)$ and $A/B\to1$. For every fixed positive error,
one common start gives

$$
\begin{aligned}
E(B_i)&\le(q(\omega)+\epsilon)t_i+H_Q\sqrt{B_i},\\
\sum_{i<m}\delta_i
\frac{\psi(A_i)-\psi(B_i)-t_i}{\sqrt{B_i}}
&\le(q(\omega)-1+\epsilon)V_X^{\rm lag}+O(L_X).
\end{aligned}
\tag{LS7}
$$

In the strict BHP 1997 region the lower side of LS6a also pays
the absolute local error with coefficient $0.01+\epsilon$, plus
$O(\sqrt B)$. This is a fixed small relative allowance, not $o(t)$,
and no estimate
$V_X^{\rm lag}=O(M_XL_X)$ for the entire source is inferred.

LS7 supplies JM1's capacity hypothesis for every fixed
$C>q(\omega)$ with $aC<1$. Fix that $C$ to the requested precision
before taking one common source start. JM1--JM4 then give the
further actual-source margin

$$
\boxed{R_\omega=\frac d2\sqrt{1-aq(\omega)}>R_0,}
\tag{LS8}
$$

in the same uniform $R_\omega-\epsilon$ sense, on every original
full window, every tie and every admissible individual height
assignment. The original $a<5\kappa/8$ also makes
$\kappa-aq(\omega)>0$; inserting LS7 into CR46's existing joint
compensation account improves its lag coefficient to
$-(\kappa-aq(\omega)-\epsilon)$ with its existing $O_a(L_X)$
allowance. That same gain is not counted again as a separate reserve.

The full future average in HC3 remains. An upper bound for $E(B)$
gives a lower bound for $-aE(B)$, so these local improvements
strengthen the lower margin and paid compensation, rather than
provide the missing upper estimate for $\mathcal J_X$.
All original weights, terminal labels, parameters, masks and ties
are retained. These are additional project applications of existing
published counts, finite layer integration and competitor roots.
no new generic theorem, Lean declaration, kernel verification,
attainability or literature-originality claim is made. The original
full signed upper estimate and complementary spectral contribution remain unproved.

## Compact localization improves the margin without a subunit zero supremum

Keep JM1--JM4's complete original conditional source, including
$\Theta=1$ when allowed. This application does not assert LS1 on the
whole source. Instead put $\tau=1-\eta>1/2$ and use the displayed
scalar coefficient $q(\tau)$ when $\tau\le17/30$. Define

$$
Q_\eta=
\begin{cases}
q(1-\eta),&1-\eta\le17/30,\\
1,&1-\eta>17/30.
\end{cases}
\tag{JM5}
$$

Here $q$ means LS4--LS6a's explicit piecewise formula. The
$q(\omega)$ **global stock assertion** still requires LS1; only
its scalar formula and the already matched count suppliers are used
below. No global $D/t\le Q_\eta+o(1)$ claim is made outside that
scope.

### The baseline coercive bound supplies the required localization

Fix any finite level $K$. JM2 with a fixed $C>8/5$, $aC<1$,
and its uniform positive coefficients implies that every original
label satisfying $G_a(B)/M_X\le K$ has
$z=B/X$ in one fixed compact interval $[r_K,R_K]\subset(0,\infty)$
beyond a common source start. Both tails have lower bounds exceeding
$K$. This is a necessary condition on a bounded response, not an
assumption that every core is comparable to $X$ or a deletion of
source configurations.

On any such fixed compact interval the original floor itself gives

$$
\sup_{r_K\le B/X\le R_K}\frac{B^s}{t}
\ll_{K,s}\frac{X^{s-(1-\eta)}}{\log X}\longrightarrow0
\qquad(1/2<s\le1-\eta).
\tag{JM6}
$$

The equality case in this scale calculation is paid by $1/\log X$.
The Iwaniec transfer LS3 therefore applies there with the fixed
exponent $s=1-\eta$. The BHP terminal allowance is negligible when
$1-\eta\ge21/40$, including equality. For the BHP 1997 input,
choose one fixed sufficiently small
positive $\varepsilon$ with $11/20<s=11/20+\varepsilon\le1-\eta$.
Every block has $M=x^s\le x/\log x$ eventually. Such a choice is
available precisely in its strict region of the scalar formula.
All block costs, strict endpoints and higher
layers stay in the preceding actual-source transfers.

If $1-\eta>17/30$, fix
$17/30<r<\min(1-\eta,99/100)$. JM6 gives $t/B^r\to\infty$
on the compact interval. Reuse SI2's partition into admitted
Guth--Maynard intervals and its complete endpoint correction to
obtain $D/t\to1$ there. That partition only requires this length
condition and CR17's $t/B\to0$; SC2 and SI1 were its previous
global suppliers, not hypotheses of the published count itself.
The strict $1-\eta>17/30$ cut is retained.

Thus for every fixed compact interval, every positive error has a
common start with $E(B)\le(Q_\eta+\epsilon)t+H_Q\sqrt B$ for its
original labels and ties. This extends a **localized** consumer;
it does not extend SI1's global statement to $\Theta=1$.

### A bounded-response contradiction transports the stronger lower margin

All branches in JM5 have $Q_\eta<8/5$. Fix a positive requested
error and a finite $K$ larger than the proposed margin. If a cofinal
sequence of original labels violated the proposed uniform lower
bound, its normalized responses would be bounded above by $K$.
JM2 puts that sequence in $[r_K,R_K]$. First choose a fixed
$C>Q_\eta$, sufficiently close to $Q_\eta$ that $aC<1$ and its
margin loss is below the requested precision; then use the preceding
localized estimate at one common start. JM1--JM2, with
$\log B/\log X\to1$ uniformly on this compact interval, and the
same existing AM--GM inequality contradict that violating sequence.
Consequently

$$
\boxed{R_\eta=\frac d2\sqrt{1-aQ_\eta}>R_0,\qquad
G_a(B_i)\ge(R_\eta-\epsilon)M_X}
\tag{JM7}
$$

eventually for every original label and tie, without a $\Theta<1$
premise. Positivity of all original weights and the unchanged
HC2/CQ5 transfers give the same lower bound, multiplied by $L_X$,
for $\mathcal G_{X,\mathcal T}$, every admissible
$S_X(\boldsymbol T)$ and $\mathcal J_X$ on every original full
window. No favorable subsequence of windows is constructed.

For example, when the original $\eta<13/30$, the reused uniform
interval asymptotic gives $Q_\eta=1$ and hence
$R_\eta=(d/2)\sqrt{1-a}$, including $\Theta=1$ under the original
conditional hypotheses. At $\eta=13/30$ the asymptotic branch is
not asserted; the strictly admitted BHP 1997 branch remains.
All strict supplier cuts and fixed-precision common starts are kept.
The improvement is in the lower margin; the original signed upper
estimate on a cofinal family remains unproved. No new generic
compactness, minimization, prime theorem or Lean declaration is
introduced, and no literature-originality or kernel claim is made.

## A common future horizon pays the complete remote remainder

Keep CP1 and JM1--JM7's original conditional source, all endpoints,
labels, maximizing ties and fixed $\Theta,\eta,d,\kappa,a$.
Use CQ5's same actual continuous selector $\mathcal B_X(t)$ on
$[t_0,t_m]$, $L_X=t_m-t_0$, $s_B=\sqrt B\log B$ and the original
$M_X=X^{1/2-\eta}\log X$. No favorable window is selected here.
This application consumes HC3, CQ5, VC1--VC2 and the scalar inverse
already used in VC2; it introduces no new PNT or generic tail theorem.

### One complete tail serves every original core

Write the original absolute-coordinate kernel as

$$
k(u)=\frac{1+\log u}{u^2\log^2u},\qquad
I_\psi(v)=\int_v^\infty(\psi(u)-u)k(u)\,du.
$$

Choose one deterministic ceiling $\mathsf Y_X\to\infty$ with
$\log B\le\mathsf Y_X$ for every original endpoint and intervening
active core. VC2 supplies
$\mathsf Y_X=K(\log X)^{5/3}(\log\log X)^{1/3}$,
with its stated fixed condition on $K$, including $\Theta=1$.
When $\Theta<1$, SC2 and N2 instead permit the smaller choice
$\mathsf Y_X=C\log X$, with any fixed $C>\eta/(1-\Theta)$
and one common source start. Neither choice depends on a tie.

Fix $H>0$ with

$$
D(3/5)^{1/5}H^{3/5}>1/2,
\qquad
\mathsf U_X=\exp\!\left[
H\mathsf Y_X^{5/3}(\log\mathsf Y_X)^{1/3}\right].
$$

Then $\log\mathsf U_X/\mathsf Y_X\to\infty$, so this horizon
eventually lies beyond every original core. The complete-integral
PNT supplier recorded in VC1 bounds $|I_\psi(\mathsf U_X)|$ by
$C_c\exp[-cV(\log\mathsf U_X)]$ for every fixed $0<c<D$.
Choose such a fixed $c$ still satisfying
$c(3/5)^{1/5}H^{3/5}>1/2$. The reused Ng (N5) scalar inverse
then supplies a fixed $\epsilon_H>0$ and common start with
$cV(\log\mathsf U_X)\ge(1/2+\epsilon_H)\mathsf Y_X$.
Consequently

$$
\boxed{
|I_\psi(\mathsf U_X)|
\int_{t_0}^{t_m}s_{\mathcal B_X(t)}\,dt
\le C_c\mathsf Y_Xe^{-\epsilon_H\mathsf Y_X}L_X
=o(L_X)=o(M_XL_X).}
\tag{FH1}
$$

This pays the complete tail from $\mathsf U_X$ to infinity,
including every prime power. It does not discard the future interval
between the actual selected clocks and this common horizon.
The horizon's log scale is $O((\log X)^{5/3}(\log\log X)^{1/3})$
under SC2, and
$O((\log X)^{25/9}(\log\log X)^{8/9})$ under VC2 alone.
These are sufficient asymptotic scales with existential common
starts, not numerical cutoff, effective-computation or optimality claims.

There is also a fully published-input alternative. CP1 already supplies

$$
|I_\psi(v)|\le
4a_{\rm PNT}r_{\rm PNT}^{1/4}(\log v)^{-1/4}
e^{-\sqrt{\log v/r_{\rm PNT}}}.
$$

Use its deterministic ceiling
$\mathsf Y_X=r_{\rm PNT}(\eta\log X+C_d)^2$, fix
$H_0>r_{\rm PNT}/4$, and instead choose
$\mathsf U_X=\exp(H_0\mathsf Y_X^2)$. Evaluating that existing
complete-integral bound at this horizon and using the same occupation
bound gives

$$
|I_\psi(\mathsf U_X)|\int_{t_0}^{t_m}s_{\mathcal B_X(t)}\,dt
\ll_{H_0}\mathsf Y_X^{1/2}
\exp\!\left[-\left(\sqrt{H_0/r_{\rm PNT}}-\frac12\right)
\mathsf Y_X\right]L_X=o(L_X).
$$

Its log horizon is $O((\log X)^4)$, including $\Theta=1$.
With SC2's smaller ceiling it is $O((\log X)^2)$ for fixed
$\Theta<1$. Thus paying a common complete tail does not require the
newer Fiori--Jaskari preprint; that input supplies the smaller stated
horizon. The remainder of the finite account applies to either chosen
horizon. Neither complete analytic proof is independently re-audited.

Define the complete finite-horizon response by

$$
\mathsf J_X^{\rm fin}=
\int_{t_0}^{t_m}\left[
s_{\mathcal B_X(t)}
\int_{\mathcal B_X(t)}^{\mathsf U_X}E(u)k(u)\,du
-\frac{aE(\mathcal B_X(t))}{\sqrt{\mathcal B_X(t)}}
\right]dt,
\qquad E(u)=u-\psi(u).
$$

The original local subtraction is unchanged. Splitting the same
improper integral at $\mathsf U_X$ gives the exact remainder

$$
\boxed{
\mathcal J_X-\mathsf J_X^{\rm fin}
=-I_\psi(\mathsf U_X)
\int_{t_0}^{t_m}s_{\mathcal B_X(t)}\,dt
=o(L_X).}
\tag{FH2}
$$

CQ5 and FH1 therefore make the original all-tie signed target
and its finite-horizon version equivalent, with an arbitrarily
small fixed loss of the strict constant $C_0<d(1-\kappa)/16$.
Both retain one common cofinal sequence of original full windows.
Neither estimate is established by the tail bound.

### The finite account requires a lower bound for one actual prime-power test

The same finite interval gives a direct arithmetic consumer. For
$2\le n\le\mathsf U_X$ set

$$
\begin{aligned}
\mathsf W_X(n)=\int_{t_0}^{t_m}\Bigg[
&s_{\mathcal B_X(t)}
\left\{\frac1{\max(\mathcal B_X(t),n)\log\max(\mathcal B_X(t),n)}
-\frac1{\mathsf U_X\log\mathsf U_X}\right\}\\
&-\frac a{\sqrt{\mathcal B_X(t)}}
\mathbf1_{\{n\le\mathcal B_X(t)\}}\Bigg]dt,
\end{aligned}
$$

and let the corresponding continuum reference be

$$
\mathsf P_X=
\int_{t_0}^{t_m}\left[
s_B\left(\log\log\mathsf U_X-\log\log B
+\frac1{\log B}-\frac1{\log\mathsf U_X}\right)
-a\sqrt B\right]dt,
\qquad B=\mathcal B_X(t).
$$

Reuse $k(u)=-\frac d{du}(1/(u\log u))$,
$\int uk(u)\,du=\log\log u-1/\log u$ and the finite exact
prime-power sum $\psi(u)=\sum_{n\le u}\Lambda(n)$. Exchanging
only that finite sum and the finite integrals gives

$$
\boxed{
\mathsf J_X^{\rm fin}
=\mathsf P_X-
\sum_{2\le n\le\mathsf U_X}\Lambda(n)\mathsf W_X(n).}
\tag{FH3}
$$

All weights come from the same actual selector; no new probability
law, free-centre average or smooth inverse replaces its residence.
The weak $n\le B$ convention retains the local prime-power endpoints.
Terms with $n>\mathsf U_X$ are paid by FH1 rather than silently omitted.

These weights are nonnegative eventually. Pointwise in $t$, if $B<n$
the local subtraction vanishes and the bracket in $\mathsf W_X(n)$
is nonnegative. If $n\le B$, it equals

$$
\frac1{\sqrt B}\left[
1-a-\frac{B\log B}{\mathsf U_X\log\mathsf U_X}\right]\ge0,
$$

since the ratio tends to zero uniformly for $\log B\le\mathsf Y_X$
and the original fixed $a<5\kappa/8<1$. Thus the precise unpaid
finite-source interface is

$$
\boxed{
\sum_{2\le n\le\mathsf U_X}\Lambda(n)\mathsf W_X(n)
\ge\mathsf P_X-C_0M_XL_X,
\qquad C_0<d(1-\kappa)/16.}
\tag{FH4}
$$

FH4 must hold on a common cofinal sequence of the original full
windows, with the same retained source and constants. Weight
nonnegativity alone supplies no comparison with $\mathsf P_X$.
In particular these weights are not decreasing tests. Extend the same
formula from integers $n$ to real $r\in[2,\mathsf U_X]$ and let
$\nu_X$ be the actual occupation measure of $\mathcal B_X$.
The integral term involving $\max(B,r)$ is continuous in $r$.
At any core $B$ with positive residence, the retained local subtraction
therefore gives the exact right jump

$$
\mathsf W_X(B+)-\mathsf W_X(B)
=\frac{a\nu_X(\{B\})}{\sqrt B}>0.
$$

This is the original compensation, not a new freely chosen atom.
Between the finitely many core clocks the same antiderivative gives
$\mathsf W_X'(r)=-k(r)\int_{B<r}s_B\,d\nu_X(B)\le0$.
Thus nonnegative weights still retain both continuous decrease and
source-dependent positive jumps; a theorem for decreasing weights
cannot be transferred by asserting only nonnegativity.
The existing interval lower counts and fixed-anchor negative
primitive do not provide that source-dependent comparison at the
required scale; no independent signed supplier is asserted here.
The common tail is controlled, while this finite arithmetic lower
bound and the original signed upper estimate remain unproved.
FH1--FH4 are a project application and exact consumer of existing
complete-integral PNT, inverse-scale and finite partial-summation
inputs, without a new generic theorem, literature-priority claim,
Lean declaration or kernel verification.

## The original occupation pays all higher prime powers below its target scale

Retain FH1--FH4's original source, full windows, actual selector,
all endpoint ties and fixed $\Theta,\eta,d,\kappa,a$. Reuse the complete
square-root comparison in [Nicolas (GPP2)](../ArithSums/nicolas2025comparison.md#uniform-full-tail-comparison)
and its existing kernel moment (GPP4). Their analytic suppliers are
[Dusart arXiv:1002.0442v1](https://arxiv.org/pdf/1002.0442v1),
Lemma 3.3 and Theorem 5.2; their proofs and computations are not repeated.
The new consumer is the original compensated selector, including its
local subtraction, rather than GPP's mean-one dilation transport.
This is a `repo-derived` paper application of those inputs, not a new
prime-counting theorem, literature-priority claim or Lean verification.

### Keep the actual square atoms and the same compensation

Write

$$
\vartheta(u)=\sum_{p\le u}\log p,\qquad
P_{\ge2}(u)=\psi(u)-\vartheta(u)
=\sum_{\substack{k\ge2\\p^k\le u}}\log p,
\qquad E_\vartheta(u)=u-\vartheta(u).
$$

These functions keep every actual weak endpoint; the core selector
continues to come from the original full arithmetic envelope. Define
$G_a^\vartheta(B)$ by replacing $E$ with $E_\vartheta$ in HC3's
complete response, with the same $a$, and put

$$
\begin{aligned}
\mathsf H_{\ge2}(B)&=
 s_B\int_B^\infty P_{\ge2}(u)k(u)\,du
 -\frac{aP_{\ge2}(B)}{\sqrt B},\\
\mathcal J_X^\vartheta&=
 \int_{t_0}^{t_m}G_a^\vartheta(\mathcal B_X(t))\,dt.
\end{aligned}
$$

The exact split $E=E_\vartheta-P_{\ge2}$ gives

$$
G_a(B)=G_a^\vartheta(B)-\mathsf H_{\ge2}(B).
\tag{FP1}
$$

In particular the local prime-power term is subtracted inside
$\mathsf H_{\ge2}$; it is not counted a second time as extra reserve.
No prime label, core, residence length or compensating parameter changes.

### Reuse the uniform complete-tail comparison at every original clock

For $B>(3594641)^2$, GPP2 supplies, uniformly for $u\ge B$,

$$
|P_{\ge2}(u)-\sqrt u|\le\epsilon(B)\sqrt u,
\qquad
\epsilon(B)=\frac4{5\log^2B}+\frac{89}{50}B^{-1/6}.
$$

This is precisely GPP2 with its lower endpoint $s=B$; its auxiliary
$A$ may be set to $100B/99$. Use the already evaluated GPP4 moment

$$
2-\frac2{\log B}
\le s_B\int_B^\infty\sqrt u\,k(u)\,du<2.
$$

Positivity of $k$ and the same comparison at $u=B$ consequently give

$$
\boxed{
|\mathsf H_{\ge2}(B)-(2-a)|
\le\frac2{\log B}+(2+a)\epsilon(B).}
\tag{FP2}
$$

Let $b_X$ be the least core clock among the original active cores
and endpoint ties. The existing all-tie endpoint bound and N2 give
$b_X\to\infty$. The right side of FP2 decreases to zero uniformly
for $B\ge b_X$. Integrating it against the actual residence, of
mass exactly $L_X$, yields

$$
\boxed{
\left|\mathcal J_X-\mathcal J_X^\vartheta+(2-a)L_X\right|
\le\left[\frac2{\log b_X}+(2+a)\epsilon(b_X)\right]L_X
=o(L_X).}
\tag{FP3}
$$

Thus the complete higher-power response has the favorable sign
$-(2-a)L_X+o(L_X)$ in the original account. This assertion is uniform
on the original windows, including $\Theta=1$; it assumes no independent
sampling law, transverse phase speed or mean-one property of residence.
Because the original fixed $\eta<1/2$ gives $M_X\to\infty$,
this entire contribution is $o(M_XL_X)$. It cannot alone cancel the
positive original JM7 margin, which has order $M_XL_X$.

### The same finite test loses only a paid higher-power contribution

Use either common horizon already paid in FH1. Set
$\mathsf A_X=\int s_{\mathcal B_X(t)}dt\le e^{\mathsf Y_X/2}\mathsf Y_XL_X$.
The same GPP2--GPP4 bounds pay the complete higher-power tail by

$$
0\le\mathsf A_X\int_{\mathsf U_X}^\infty P_{\ge2}(u)k(u)\,du
\le 2(1+\epsilon(b_X))
\frac{\mathsf Y_X}{\log\mathsf U_X}
\exp\left[\frac{\mathsf Y_X-\log\mathsf U_X}{2}\right]L_X
=o(L_X).
$$

Here $\log\mathsf U_X/\mathsf Y_X\to\infty$ for either FH1 horizon.
No complete future interval is omitted without this bound.
FH1 together with this estimate also pays the common remote tail for
$E_\vartheta=E+P_{\ge2}$.

Retain exactly FH3's $\mathsf W_X$ and $\mathsf P_X$, and define

$$
\mathsf S_X^{(1)}=
\sum_{p\le\mathsf U_X}(\log p)\mathsf W_X(p),\qquad
\mathsf S_X^{(\ge2)}=
\sum_{\substack{k\ge2\\p^k\le\mathsf U_X}}
 (\log p)\mathsf W_X(p^k).
$$

Subtract FH3's finite identity from its identical $\vartheta$ version,
or exchange the same finite prime-power sum once, to get

$$
\boxed{
\begin{aligned}
\mathsf S_X^{(\ge2)}&=
 \int_{t_0}^{t_m}\mathsf H_{\ge2}(\mathcal B_X(t))dt
 -\mathsf A_X\int_{\mathsf U_X}^\infty P_{\ge2}(u)k(u)\,du\\
&=(2-a)L_X+o(L_X).
\end{aligned}}
\tag{FP4}
$$

Its weak cutoff convention includes $p^k=B$ and $p^k=\mathsf U_X$.
In particular it is nonnegative eventually, also directly from FH3's
nonnegative actual weights. All squares and every higher layer are
retained, including powers below the least core clock.

Accordingly FH4 is equivalent, with an arbitrarily small fixed loss
of its strict constant, to the still-unproved first-power test

$$
\boxed{
\mathsf S_X^{(1)}\ge\mathsf P_X-C_0M_XL_X,
\qquad C_0<d(1-\kappa)/16.}
\tag{FP5}
$$

For example FH4 with one fixed strict $C_0$ implies FP5 with any fixed
$C_1$ satisfying $C_0<C_1<d(1-\kappa)/16$, eventually on that same
cofinal sequence, because FP4 is $o(M_XL_X)$. Conversely FP5 implies
FH4 with the same constant eventually, by the higher-power sum's
nonnegativity. The analogous buffered equivalence for the complete
continuous accounts follows from FP3 and CQ5. None selects a favorable
sequence or establishes its required lower bound.

This pays a full arithmetic component of the original finite test,
rather than assigning it an assumed favorable sign. The outstanding
obligation is a quantitative lower bound for actual first-power primes
under the unchanged residence weights; their positive jumps remain.
No total-prime cancellation follows from a Fibonacci inclusion law or
from the geometric conservation of a different observable. The original
signed upper estimate remains unproved.

## The natural finite prime test is outside the convolution-square class

Use FH3's exact actual $\mathsf W_X$, including every retained local
subtraction, and either paid common horizon. The normalization below
reuses [Connes--Consani arXiv:2006.13771v1](https://arxiv.org/pdf/2006.13771v1),
Appendix A, equations (144)--(146), and Appendix B, equation (149).
The version agrees with the [existing source note](../Weil/connesconsani2021archimedean.md);
its Theorem 6.11, not the introduction's differing imaginary-sign
convention, is the adopted small-support comparison.
This `repo-derived` application identifies a test-class obstruction for
this particular actual finite weight. It is not a new Weil criterion,
an exclusion of all possible positivity approaches or a Lean proof.

### Match the prime-power functional in the unitary normalization

Extend the same FH3 formula to real $r\ge1$ and set it to zero for
$r>\mathsf U_X$. For $r\ge1$ define

$$
f_X(r)=\frac12\sqrt r\,\mathsf W_X(r),\qquad
f_X(r^{-1})=f_X(r).
\tag{WT1}
$$

This defines a real inversion-symmetric function supported in
$[\mathsf U_X^{-1},\mathsf U_X]$. The source's half-density change
of convention gives the unitary prime-local functional

$$
W_p(f)=(\log p)\sum_{k\ge1}p^{-k/2}
\bigl(f(p^k)+f(p^{-k})\bigr).
$$

Thus the complete arithmetic part matches exactly:

$$
\boxed{\sum_pW_p(f_X)=
\sum_{2\le n\le\mathsf U_X}\Lambda(n)\mathsf W_X(n).}
\tag{WT2}
$$

Here only finite prime-power evaluations are taken. The nonsmooth
$f_X$ is not declared admissible for the full archimedean distribution
or the source trace theorem. Matching the finite-prime evaluations
alone does not transport the pole or archimedean terms of an explicit
formula, nor identify the continuum reference $\mathsf P_X$ with them.

### Its original low-clock plateau violates a necessary positive-definite law

Let $b_X$ be the least original active core clock, and write

$$
\mathsf Z_X=\int_{t_0}^{t_m}\mathcal B_X(t)^{-1/2}dt,
\qquad
m_X=(1-a)\mathsf Z_X
-\frac{\mathsf A_X}{\mathsf U_X\log\mathsf U_X},
\qquad
\mathsf A_X=\int_{t_0}^{t_m}s_{\mathcal B_X(t)}dt.
$$

For $1\le r<b_X$, every indicator $r\le B$ equals one and every
$\max(B,r)$ equals $B$. The actual finite weight is therefore
$\mathsf W_X(r)=m_X$. Moreover,

$$
\frac{\mathsf A_X}{\mathsf U_X\log\mathsf U_X}
\le\frac{e^{\mathsf Y_X}\mathsf Y_X}
{\mathsf U_X\log\mathsf U_X}\mathsf Z_X
=o(\mathsf Z_X).
$$

Indeed $s_B=(B\log B)B^{-1/2}$ and $\log B\le\mathsf Y_X$.
Since the fixed $a<1$, $L_X>0$ and $\mathsf Z_X>0$, we have
$m_X>0$ eventually. Also the original $b_X\to\infty$ gives $b_X>2$.
Consequently

$$
\boxed{f_X(2)=\sqrt2\,f_X(1)>f_X(1)>0.}
\tag{WT3}
$$

Any positive-definite function on the multiplicative group satisfies
$|f(r)|\le f(1)$: the two-point Gram matrix for $1,r$ is positive
semidefinite. In particular a convolution square $g*g^*$, with
$g^*(r)=\overline{g(r^{-1})}$ and Haar measure $dr/r$, satisfies
this necessary law by Cauchy--Schwarz. Equation WT3 violates it.
Therefore the actual $f_X$ is not positive definite and cannot equal
such a convolution square, even before imposing smoothness or Mellin
vanishing. A smoothing preserving both its values at $1$ and $2$
still fails the same necessary law.

The adopted Connes--Consani Theorem 6.11 tests smooth $g*g^*$ with
$\operatorname{supp}g\subset[2^{-1/2},2^{1/2}]$ and
$\widehat g(-i/2)=0$, with the stated rank-one correction involving
$|\widehat g(0)|^2$. The actual finite test lacks that convolution-square
property and also has growing support. Nonnegative $\mathsf W_X$
and a positive trace in another test class therefore do not supply FH4.

This excludes direct substitution of WT1 into that theorem. A different
test, a positive-definite completion or a one-sided approximation is
not ruled out. Such a route still must pay its change in the actual
prime pairing and retain the full pole and archimedean contributions
at the original $M_XL_X$ scale. No such paid replacement is supplied
here; FP5, the original signed estimate remains unproved.
