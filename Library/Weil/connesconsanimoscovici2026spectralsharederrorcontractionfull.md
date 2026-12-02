---
bibkey: connesconsanimoscovici2026spectralsharederrorcontractionfull
authors: trureturing research synthesis
year: 2026
title: "A shared-error contraction for the full rank-one sign"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/connesconsanimoscovici2026spectral.md#a-shared-error-contraction-for-the-full-rank-one-sign
claim: "Repository applications beginning with a shared-error contraction for the full rank-one sign. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](connesconsanimoscovici2026spectral.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/connesconsanimoscovici2026spectral.md#a-shared-error-contraction-for-the-full-rank-one-sign) records these sections in their original setting.

### A shared-error contraction for the full rank-one sign

The same OLD eighteen-coordinate core has exactly one negative
direction. Standard bordered-matrix inertia, equivalently the
rank-one inverse identity, reduces the coupled sign to one scalar:
for $b=\mathcal B_V$, $s>0$ and $q=b\Sigma_*^{-1}b^*$,

$$
\Sigma_*+b^*b/s\succ0\iff s+q<0.
$$

PSD corresponds to $s+q\le0$, with one zero eigenvalue at exact
equality. The exact updated lower-core denominator is
$s=D_*+\Gamma$, where
$\Gamma=\mathcal B_GP^{-1}\mathcal B_G^*\ge0$.
An upper $\Omega\ge\Gamma$ supplies the sufficient test
$D_*+\Omega+q<0$; failure of that test need not exclude the
exact update. This is an application of existing block inertia
and Woodbury algebra, not a new general theorem.

Partition at the negative first pivot:

$$
\Sigma_*=\begin{pmatrix}a&r^*\\r&H\end{pmatrix},\quad
P_+=H-rr^*/a\succ0,\quad
T_+=\binom{-r^*/a}{I_{17}}.
$$

The accepted inertia supplies $P_+\succ0$, and

$$
q=|b_0|^2/a+(bT_+)P_+^{-1}(bT_+)^*.
$$

The scalar-defect transport gives shared information stronger
than independent coordinate radii. For the same actual full row,
$b=\widehat{\mathcal B}_V+f+t$ and

$$
f^*f\preceq C_f=E_e\vartheta^{-2}Z^*A_0Z,\qquad
t^*t\preceq C_t=(1+\rho)^2E_MG_V.
$$

All-middle $A_0$, the signed far core and its entire allowance
remain included. Under the inherited common-form/domain,
inverse/comparison and sound-cache premises, weighted positive
trace bounds the two transported error norms. Let

$$
n_c^2=(\widehat{\mathcal B}_VT_+)P_+^{-1}
(\widehat{\mathcal B}_VT_+)^*,\qquad
n_j^2=\operatorname{tr}(P_+^{-1}T_+^*C_jT_+),\quad j=f,t.
$$

Then the positive term in $q$ lies between
$\max(0,n_c-n_f-n_t)^2$ and $(n_c+n_f+n_t)^2$.
These are conservative simultaneous bounds; they do not assert
joint attainment of separate error extrema.

The [cached correlated-sign application](https://github.com/the-omega-institute/trureturing-experiments/tree/27a634d7fe09e9c20b28215d18e2bd6c051e71b4/docs/reports/weil-c27)
supplies both shared Grams and uses one
validated seventeen-dimensional FLINT solve with thirty-five
right-hand sides. Its1024-bit consumption takes0.40 seconds.
The resulting outer bounds are

$$
-792<q<1.043\times10^{25},\qquad
-493<D_*+q<1.043\times10^{25}.
$$

They determine neither sign and certify no positive good-metric
budget or exclusion of the exact lower update. Independent1536-bit
consumption overlaps all648 Gram intervals and all four intervals
for actual scalar quantities. Among all17 scalar exports,9 overlap
and6 are identical; the eight disjoint exports represent different
computed bound values. The center-energy width ratio is
$0.999999997454$, with the same inconclusive verdict.

The center-only contraction is already broad before adding the
error radii. These data do not distinguish input uncertainty,
conditioning, loss of joint cancellations and validated-solve
overestimation; no condition number or spectral floor was measured.
The exact-reference certificate below supplies useful enclosures of
this center metric and both error traces from the accepted packets.
Their joint full-row sign and the good-block metric remain separate
obligations. Repeating the same interval-box solve supplies no new
source information. Full retained and cofinal positivity, the Robin
tail estimate remains open; this numerical application is not
Lean verification.

### An exact reference and directional residual certificate

The [exact-reference, trace and joint signed applications](https://github.com/the-omega-institute/trureturing-experiments/tree/f5a4f57a7a549684510c928f28042d7d40e4dcfb/docs/reports/weil-c27)
use the existing inverse-residual identity and Neumann comparison on
the same actual $P=P_+\succ0$ and $h=\widehat{\mathcal B}_VT_+$.
From exact rational midpoints of the mirrored core and saved finite
centers, construct $P_0,h_0$, then the small exact FLINT inverse
$R=P_0^{-1}$ and reference profile $x=Rh_0^*$. Exact products check
$RP_0=I$ and $P_0x=h_0^*$. No midpoint positivity is assumed.

Let $\Delta P=P-P_0$, $\delta h=h-h_0$ and
$r=\delta h^*-\Delta Px$. With $E\ge|\Delta P|$ entrywise and
a directed upper $\eta\ge\||R|E\|_\infty$ strictly below one,

$$
hP^{-1}h^*=h_0x+2\operatorname{Re}(\delta h\,x)
-x^*\Delta Px+r^*P^{-1}r,
$$

$$
0\le r^*P^{-1}r\le
\frac{\|r\|_1\|Rr\|_\infty}{1-\eta}.
$$

The exact reference energy avoids evaluating large cancelling terms
as independent intervals. Source uncertainty in the pivot, $T_+$,
center and matrix remains enclosed in the signed corrections.
Under the inherited actual common-form/domain, inverse/comparison
and sound-cache premises, the numerical certificate gives

$$
\eta<3.976\times10^{-28},\quad
|2\operatorname{Re}(\delta h\,x)|<4.39\times10^{-79},
$$

$$
|x^*\Delta Px|<3.30\times10^{-28},\quad
r^*P^{-1}r<1.309\times10^{-55}.
$$

Consequently

$$
391.85784253565945840673491942575
<hP^{-1}h^*<
391.85784253565945840673491942642.
$$

The1024-bit consumption takes0.104 seconds. Independent1536-bit
consumption takes0.092 seconds; all324 exact reference fields match,
the actual correction/energy intervals overlap, and both directed
center widths are below $6.584\times10^{-28}$. These bounds do not
identify the sole cause of the earlier broad interval or measure
an actual condition number or intrinsic uncertainty floor.

The same reference permits a thin error-trace contraction without
another inverse or solve. The Hermitian path $P_0+t\Delta P$ is
nonsingular for $0\le t\le1$ by Neumann. Actual $P\succ0$ therefore
implies $P_0\succ0$ by constant inertia along that path. Since
$R\Delta P$ is similar to a Hermitian matrix and has spectral
radius at most $\eta$, standard congruence/inversion gives

$$
\frac{R}{1+\eta}\preceq P^{-1}\preceq\frac{R}{1-\eta}.
$$

For each same actual PSD $C_j^+=T_+^*C_jT_+$, $j=f,t$,

$$
\frac{\operatorname{tr}(RC_j^+)}{1+\eta}
\le\operatorname{tr}(P^{-1}C_j^+)
\le\frac{\operatorname{tr}(RC_j^+)}{1-\eta}.
$$

The1024-bit thin products take0.030 seconds, retaining every trace
cross term, actual $T_+$ uncertainty and the full far allowance.
The finite/far traces are approximately $8.869400460878844$ and
$6.026200142006464$, with directed actual-trace interval widths
below $8.423\times10^{-27}$ and $5.210\times10^{-27}$ respectively.
The same triangle bounds with the certified center and full-row
$b_0$ now give

$$
-586<q<388,\qquad -287<D_*+q<688.
$$

These marginal bounds leave the sign undecided. The triangle estimate does
not consume every correlation between the negative coordinate and
the positive-subspace errors already recorded in $C_f,C_t$.
A joint signed estimate below uses these correlations to exclude
the $D_*$-based sufficient update. A sufficiently sharper common gain
charge and the good-block inverse metric remain missing. These are
existing exact-rational, inverse-residual and
Loewner methods applied to the saved common object, not new generic
algorithms or Lean proofs. Actual full retained/cofinal positivity,
the original Robin tail estimate remains open.

### A joint signed bound excludes the coarse common charge

The same error Grams retain correlations between the negative
coordinate and positive-subspace errors. Let
$q_c=\widehat{\mathcal B}_V\Sigma_*^{-1}\widehat{\mathcal B}_V^*$
and $g=\Sigma_*^{-1}\widehat{\mathcal B}_V^*$. The accepted reference
profile $x$ and center residual $r_c=h^*-Px$ give

$$
g=g_x+TP^{-1}r_c,\qquad
g_x=(\widehat{\mathcal B}_{V,0}/a)e_0+Tx.
$$

Trace domination of each actual PSD error Gram yields

$$
\|C_j^{1/2}TP^{-1}r_c\|^2\le\tau_jQ_c,\qquad
L_j=\sqrt{(g_x^*C_jg_x)_{\rm up}}
+\sqrt{\tau_{j,\rm up}Q_{c,\rm up}},\quad j=f,t.
$$

Here $Q_c\ge r_c^*P^{-1}r_c$, and $L_j$ bounds the corresponding
linear error. For the full row $b=\widehat{\mathcal B}_V+e$,
$e=f+t$, quadratic expansion gives

$$
q(b)=q_c+2\operatorname{Re}(eg)+e\Sigma_*^{-1}e^*,
$$

$$
-\frac{(\sqrt{(C_f)_{00}}+\sqrt{(C_t)_{00}})^2}{-a}
\le e\Sigma_*^{-1}e^*
\le(\sqrt{\tau_f}+\sqrt{\tau_t})^2.
$$

The1024-bit thin products take0.021 seconds, with no inverse or
solve. Under the inherited actual common-form/domain,
inverse/comparison and sound-cache premises, directed bounds give

$$
-219.39<q<-35.85,\qquad 79.76<D_*+q<263.30.
$$

Independent1536-bit consumption takes0.017 seconds; all17 scalar
interval pairs and the final $q$ interval are endpoint-identical.

Thus the particular $D_*$-based sufficient lower update is not PSD
for any good-block metric $\Gamma\ge0$. This is an exclusion of
that lower construction, not a negative direction for actual
$S_N$ or an exclusion of every rank-one refinement.

The negative upper for $q$ supplies the full coupled sufficient
budget $D_\sharp+\Omega<35.85$, if positive
$D_\sharp\ge\mathcal K$ and $\Omega\ge\Gamma$ are independently
certified for this same common object. No pair meeting this budget
is supplied.
The available identity for $\mathcal K$ implies only

$$
\mathcal K\le D_*-F_\phi A_\rho^{-1}F_\phi^*,
$$

since $D_*$ already bounds
$\delta+\rho\|u_{\rm far}\|_W^2$ upward. A sufficiently strong joint
bound for the common charge and $q$, together with the good-block
inverse metric, remains missing; the ceiling cannot replace the exact
charge in an equality. These are existing quadratic/Cauchy/trace methods applied
to the saved common source, without generic novelty or Lean
verification. Actual full retained/cofinal positivity, the Robin
tail estimate remains unresolved.

### The scalar defect supplies a sharper channel charge

The [experimental source and scalar packet](https://github.com/the-omega-institute/trureturing-experiments/tree/c974ba572b29b33dfc066c7d3ff37267c30c85e5/docs/reports/weil-c27)
retain the consumer and its directed result.

The same original weights, exact $v_0,\vartheta$, saved channel inverse
and accepted scalar defect supply one additional scalar contraction.
Write

$$
F_0=(\Beta_0v_0)^*/\vartheta,\qquad
\eta=e^*W_JU_J/\vartheta,\qquad F_\phi=F_0-\eta,\qquad
k=E_e/\vartheta^2.
$$

Since $U_J^*W_JU_J\preceq A_0\prec A_\rho$, the operator norm of
$W_J^{1/2}U_JA_\rho^{-1/2}$ is at most1. Weighted Cauchy gives
$\eta A_\rho^{-1}\eta^*\le k$, without a channel-count factor.
For $E_0=F_0A_\rho^{-1}F_0^*$, the norm triangle inequalities yield

$$
(\max(0,\sqrt{E_0}-\sqrt{k}))^2
\le F_\phi A_\rho^{-1}F_\phi^*
\le(\sqrt{E_0}+\sqrt{k})^2.
$$

Under the inherited actual common-form/domain, inverse/comparison
and sound-cache premises, the new1024-bit contraction takes0.413
seconds including packet loading. It encloses $E_0$ near
106.3370533152211 and $\sqrt{k}<4.023460$, giving

$$
39.545559<F_\phi A_\rho^{-1}F_\phi^*<205.505007,\qquad
0\le\mathcal K\le D_\sharp<259.601110.
$$

Here $D_\sharp$ is the positive outward ceiling $D_*-L_F$, with
$L_F$ the certified lower endpoint of the squared reverse-triangle
bound. It is not an identity for $\mathcal K$. Combining this
ceiling with the accepted $q$ upper gives a sufficient good-block
metric budget near-223.750468, so the separate bounds provide no
positive allowance for $\Gamma$.

This inconclusive sufficient budget does not exclude a joint
estimate of $\mathcal K+\Gamma+q$. The finite row error and the
channel-energy term contain the same $\eta$; estimating them
separately loses correlations. The good-block inverse metric also
remains missing. The experimental consumer retains $F_0^*$ and
$A_\rho^{-1}F_0^*$ for subsequent common-source contractions.
It reuses the saved inverse and signed bound, with no new inverse,
solve or scientific supplier. This is an application of existing
weighted Cauchy and norm inequalities, without generic novelty or
Lean verification. Actual full retained/cofinal positivity, the
Robin tail estimate remains unresolved.

### Actual source excludes the fixed old-base rank-one lower update

The [experimental consumers and directed packets](https://github.com/the-omega-institute/trureturing-experiments/tree/f9473a5b68a55eac2e3b3239939189d2fae36b24/docs/reports/weil-c27)
separate an information obstruction from an actual-source exclusion.
The error upper envelopes alone admit $\eta=t=0$. At that relaxed
point, the cached finite energy gives
$m_J-h-E_0+q_c>50.028372$, even with zero far action energy.
Thus optimizing those unchanged envelopes cannot force a uniform
negative upper. This relaxed point is not asserted to be realized by
the original source.

The actual nineteen-channel projection instead uses the cached
$u_J=Mw$ and original weights to supply

$$
F_\phi=u_J^*W_JU_J,\qquad
b_J=c-F_\phi A_\rho^{-1}\Beta_V.
$$

Only this missing functional evaluates the original channel shapes;
the effective action, residuals, channel Gram/map and inverse actions
are reused. The1024-bit projection takes15.924 seconds and gives
$E_\phi=F_\phi A_\rho^{-1}F_\phi^*$ near115.345991300848898.
All eighteen finite-row coordinates overlap the original transported
expression $\widehat b+\eta Z$. Independent1536-bit projection
has all79 exported intervals endpoint-identical.

Let $\kappa=1+\rho=33/32$, $s=\|u_{\rm far}\|_W^2\ge0$ and
$t=\kappa u_{\rm far}^*W_{\rm far}R_{\rm far}V$. For this SAME
actual common source,

$$
\mathcal K=m_J-h+\kappa s-E_\phi,\qquad
b=b_J+t,\qquad m_J=\|u_J\|_W^2.
$$

Put $q_J=b_J\Sigma_*^{-1}b_J^*$ and
$g=\Sigma_*^{-1}b_J^*$. The full far Gram $G$, including its
signed core and entire allowance, gives

$$
|t_0|^2\le\kappa^2sG_{00},\qquad
|tg|^2\le\kappa^2s\,g^*Gg.
$$

Using the same one-negative decomposition of $\Sigma_*^{-1}$,
retaining the negative far square and discarding only the
nonnegative positive-complement square, yields

$$
\mathcal K+\Gamma+q
\ge m_J-h-E_\phi+q_J+A s-2B\sqrt{s},
$$

$$
A=\kappa-\kappa^2G_{00}/(-a)>0.7772979,\qquad
B=\kappa\sqrt{g^*Gg}.
$$

The saved exact seventeen-dimensional inverse supplies a new profile
for $b_J$, with residual-energy ceiling below $1.316\cdot10^{-55}$.
It encloses $q_J$ in $(-120.742435,-120.742434)$. The accepted
far trace pays the new gradient remainder, without a new inverse,
solve or trace calculation. Writing the same saved error Gram as
$C_t=\kappa^2E_M^0G$ and using the saved positive lower for $E_M^0$
gives $B^2/A<10.153002$.

Completing the square in $\sqrt{s}$, and using $\Gamma\ge0$, gives
under the inherited actual common-form/domain, inverse/comparison
and sound-cache premises

$$
m_J-h-E_\phi+q_J>48.450729,\qquad
\boxed{\mathcal K+\Gamma+q>38.297727.}
$$

The new1024-bit joint contractions take0.108 seconds. For every
positive $D\ge\mathcal K$, the scalar $D+\Gamma+q$ is consequently
strictly positive. The accepted one-negative-core criterion excludes
PSD of $L_*+\mathcal B^*\mathcal B/D$ for this fixed OLD base $L_*$
and fixed saved dyadic dual $w$. This exclusion uses only
nonnegativity of the good-block inverse metric.

The stronger base $Q-R^*\overline W R$ is not tested by that calculation
alone. Other dual directions and other lower constructions are outside
this exclusion. Actual $S_N$
can dominate this non-PSD lower bound and remain positive. The
calculation supplies no actual $S_N$ negativity or RH counterexample.
Actual full retained/cofinal positivity and the Robin tail remain unresolved. These are applications of existing residual certification,
weighted Cauchy and square completion, without generic novelty or
Lean verification.

### The paid far-enclosure gap cannot rescue the same fixed dual

The [changed-compression consumer and directed packet](https://github.com/the-omega-institute/trureturing-experiments/tree/a8235067c4a19e422f1ea061876a44b53fb70835/docs/reports/weil-c27)
test $\overline L=Q-R^*\overline W R$ with the same old nineteen
channels, $A_\rho^{-1}$, $\rho=1/32$ and saved fixed dual. The
baseline builders identify the discarded gain without another
inverse or scientific supplier.

Let $\widehat F$ be the signed far approximation, $F_{\rm act}$ the
actual far residual Gram, $\epsilon_0$ the original complete padding,
$\epsilon_1$ the later $\rho$-update padding and $\epsilon$ the exact
rational upper already saved with the lift. The inherited two-sided
far enclosure gives

$$
\|\widehat F-F_{\rm act}\|\le\epsilon_0\le\epsilon_1\le\epsilon.
$$

Writing $C_J=Q-R_J^*W_JR_J+\Beta^*A_\rho^{-1}\Beta$, the actual
source-defined bases satisfy

$$
L_*=C_J-\kappa\widehat F-(\epsilon_0+\rho\epsilon_1)I,
\qquad \overline L=C_J-\kappa F_{\rm act}.
$$

Thus $0\preceq\overline L-L_*\preceq2\kappa\epsilon I$.
The paddings are bounded, not identified as equal. Their original
512-bit metadata grid and transported640-bit grid remain distinct.
This is the same $\overline W$, rather than the different ideal
$W_{\rm G}$ majorant.

Put $H_V=V^*V$, $\delta=2\kappa\epsilon$ and
$\Sigma_{\max}=\Sigma_*+\delta H_V$. Then
$V^*\overline LV\preceq\Sigma_{\max}$. The PSD addition preserves
at least seventeen positive directions; a strictly negative first
pivot leaves exactly one negative direction and no zero direction.
Let $a_{\max}<0$, $P_{\max}\succ0$ and $T_{\max}$ denote its
negative-pivot decomposition.

Reuse the saved exact seventeen-vector $x_J$ only as a variational
trial for this changed complement. With the same actual finite row
$b_J$, define

$$
q_{J,\rm trial}=|b_{J,0}|^2/a_{\max}
+2\Re(b_JT_{\max}x_J)-x_J^*P_{\max}x_J,
\qquad
g_x=(\overline{b_{J,0}}/a_{\max})e_0+T_{\max}x_J.
$$

For $b=b_J+t$ and $q_{\max}=b\Sigma_{\max}^{-1}b^*$, the existing
variational inverse identity gives

$$
q_{\max}\ge q_{J,\rm trial}+2\Re(tg_x)+|t_0|^2/a_{\max}.
$$

The same-source far row and energy obey the preceding weighted
Cauchy bounds with the full $G$. Hence, for $A_{\max}>0$,

$$
\mathcal K+q_{\max}
\ge m_J-h-E_\phi+q_{J,\rm trial}-B_{\max}^2/A_{\max},
$$

$$
A_{\max}=\kappa-\kappa^2G_{00}/(-a_{\max}),\qquad
B_{\max}^2=\kappa^2g_x^*Gg_x.
$$

The new1024-bit contractions take0.467 seconds. Reusing the accepted
finite charge floor, directed endpoints give

$$
\delta<4.285\cdot10^{-135},\qquad
q_{J,\rm trial}>-122.995465,\qquad
B_{\max}^2/A_{\max}<10.153002,
$$

$$
\boxed{\mathcal K+q_{\max}>36.044697.}
$$

Under the inherited actual common-form/domain, inverse/comparison,
two-sided far-enclosure and sound-cache premises, every positive
$D\ge\mathcal K$ therefore has $D+q_{\max}>0$. The existing
one-negative-core criterion excludes PSD of
$\Sigma_{\max}+b^*b/D$, which dominates the compression of
$\overline L+\mathcal B^*\mathcal B/D$. The full specified
stronger-base update is consequently not PSD. No good-block inverse
metric, new inverse or solve is required.

This extends the exclusion only to the same $\overline W$, saved
fixed dual and admissible positive denominators. Other majorants,
new or combined directions and other constructions remain outside
its scope. Actual $S_N$ may dominate the rejected lower bound and
be positive. The calculation gives no actual $S_N$ negativity,
full retained/cofinal positivity, Robin-tail or RH result. It reuses
standard variational inversion, inertia, weighted Cauchy and square
completion, without a generic novelty or Lean claim.

### A coupled two-source space is also excluded

Keep the same nineteen channels, $\rho=1/32$, $\overline W$,
stronger base $\overline L$ and upper compression $\Sigma_{\max}$.
The common actual form/domain and inverse/comparison premises now
apply on the entire span of two finite sources. In particular both
effective actions have finite weighted far energy. The same two-sided
far-error and sound-cache premises remain necessary.

Retain the saved exact $w_0$ and propose $w_1$ from $W_JR_JVe_0$,
where $e_0$ selects the negative first lift coordinate. Normalize by
one power of two, round once to512-bit dyadics, and freeze the exact
list. This is an arbitrary trial, not the exact residual or an
optimizer. A nonzero exact two-coordinate minor makes the sources
independent; both have support $J=2049{:}32768$.

The new [source and action packet](https://github.com/the-omega-institute/trureturing-experiments/tree/c1a313ca2dda77ffbafe389e254396706b9c6313/docs/reports/weil-c27)
reuse the old action and all scalar, channel, lift and far data.
Only $w_1$ needs new actual mixed right sides, their two certified
768-dimensional inverse actions, $u_1=Mw_1$, a1281-coordinate common
row and a19-channel functional. The existing Cauchy projection and
FLINT Toeplitz/Hankel adapter supply these quantities. Every old
scientific supplier and old inverse action is reused unchanged.

Write $U=[u_0,u_1]$, $W_{\rm src}=[w_0,w_1]$ and
$\Phi=U_J^*W_JU_{{\rm ch},J}$. The new complete joint charge and row are

$$
K_J=U_J^*W_JU_J-W_{{\rm src},J}^*U_J-\Phi A_\rho^{-1}\Phi^*,
$$

$$
B=(U_J^*W_J-W_{{\rm src},J}^*)R_JV
-\Phi A_\rho^{-1}\Beta_V.
$$

No source cross term is dropped. With the same negative pivot $a$,
positive complement $P$, elimination map $T$ and complete far Gram
$G$, let $H=BT$, $B_0=Be_0$ and choose one exact17-by2 rational
trial $X$ using the saved reference inverse. Put

$$
Q_X=B_0B_0^*/a+HX+X^*H^*-X^*PX,\qquad
g=e_0B_0^*/a+TX,
$$

$$
A=\kappa-\kappa^2G_{00}/(-a)>0,\qquad
C=K_J+Q_X-\frac{\kappa^2}{A}g^*Gg.
$$

The existing variational inverse bound holds as a matrix inequality
for this fixed $X$. For each coefficient vector $c$, its far row
and far energy come from the same actual source $W_{\rm src}c$.
The preceding weighted Cauchy and square completion therefore give
the uniform bound

$$
K_{\rm actual}+B_{\rm actual}\Sigma_{\max}^{-1}B_{\rm actual}^*
\succeq C.
$$

This pays the full far covariance without requiring a numerical far
profile for $u_1$. It does not add separately optimized scalar gains.
The new1024-bit application takes77.55 seconds. Its directed matrix
enclosure certifies

$$
C_{00}>36.044697,\qquad
C_{11}-|C_{01}|^2/C_{00}>0.0139933305,
$$

so $C\succ0$. For every positive-definite2-by2 denominator
$D\succeq K_{\rm actual}$, ordinary bordered-block inertia leaves one
negative direction in
$\Sigma_{\max}+B_{\rm actual}^*D^{-1}B_{\rm actual}$.
This matrix dominates the compression of the specified full
$\overline L+\mathcal B^*D^{-1}\mathcal B$; that full update is
therefore not PSD. The uniform bound also excludes every individual
source combination from this span with its own admissible positive
scalar denominator.

This extends the numerical exclusion to this specified two-dimensional
space, under the stated common-domain and comparison premises. It
does not exclude other source spaces, majorants or constructions,
and establishes no negativity of actual $S_N$. Full retained/cofinal
positivity and Robin tail remain unresolved. The general inertia,
variational, Cauchy and convolution results are reused; the new
contribution is actual coupled source data and their application,
without a new general theorem, algorithm or Lean claim.


### Calibrate the source quadratic before selecting a new direction

A whole-J source proposal can use the preceding variational formula
with a fixed linear rule $X=R_{\rm ref}T^*B^*$, where $R_{\rm ref}$ is
the saved exact symmetric seventeen-dimensional reference. Define

$$
L=e_0e_0^*/a+TR_{\rm ref}T^*,\qquad
Q=e_0e_0^*/a+T(2R_{\rm ref}-R_{\rm ref}PR_{\rm ref})T^*
-\frac{\kappa^2}{A}L^*GL.
$$

Then the new linear-trial expression is $K_J+BQB^*$. It is a
different trial rule from the preceding archived fixed rational $X$.
The [calibration consumer](https://github.com/the-omega-institute/trureturing-experiments/tree/0310c167ce6d254c09fcf7faec5d23a2b06d15d7/docs/reports/weil-c27)
checks the expanded/factored identity by exact rational arithmetic on
one consistent midpoint model, before any source eigensolver is built.
It consumes the cached two-source rows and parameters without new
source actions, inverses, scalar/channel rows or an old production.

The midpoint reference matrix has maximum entry approximately36.04.
The preselected ordinary-double tolerance is
$10^{-8}\max(1,\|C_{\rm ref}\|_{\max})$. Even rounding the exact $Q$
entries before floating contraction produces a maximum absolute error
approximately $5.1006\times10^{89}$. Factored floating evaluation,
and floating evaluation using rounded exact reference trial entries,
also fail this gate. No eigensolver or new source selection follows.
These are implementation measurements in the recorded NumPy
environment, not a condition number or a universal instability theorem.

On the inherited640-bit input grid with1024 working bits, the naive
variable-trial interval evaluation has maximum width approximately
$1.7499\times10^{25}$; expansion through $Q$ gives
$2.7353\times10^{79}$. Freezing the exact rational reference $X$ first
instead gives width $1.4388\times10^{-27}$. This last computation is
a different admissible fixed-trial rule sharing the midpoint value;
it does not certify the variable-trial source operator. These widths
measure the chosen evaluation, rather than intrinsic uncertainty.

The failed gate rejects this specified shortcut before a new large
source search. It neither excludes new source spaces nor guarantees
that another source-selection method succeeds. No accepted exclusion
is changed, and no actual Weil/cofinal positivity, Robin-tail, RH,
new general theorem, algorithm or Lean result is supplied.



### Reduce the finite source sign to one common eighteen-column inverse

The same-object channel identity changes the finite source-selection
task. This is an application of the existing finite Schur, inverse
comparison and inertia formulas, including the classical
[Haynsworth formula](https://doi.org/10.1016/0024-3795(68)90050-5).
It supplies a parameter correspondence for this comparison, rather
than a new general representer theorem or inverse algorithm.

In this subsection only, let $M=M_J$, $W=W_J$,
$U=U_{{\rm ch},J}$ and $R=R_JV$, where $V$ is the SAME exact
eighteen-column lift. Thus $M$ is a finite30720-dimensional matrix
and $R$ has eighteen columns. The inverse $M^{-1}$ is this finite
matrix inverse, not the compression of an infinite inverse. Put
$A=A_\rho$ and $\Beta=\Beta_0V$. The selected residual rows on $E$
vanish exactly, and the cached channel projection uses the same
middle residual. Consequently

$$
\Beta=U^*WR,\qquad
W_c=W-WUA^{-1}U^*W,\qquad N=W_c-M^{-1}.
$$

The preceding finite block construction proves $N\succeq0$ with
its full channel information. Indeed its block matrix
$\mathscr T$ has Schur complement $M$ and satisfies

$$
\mathscr T\succeq T_{E\cup J}
\succeq\operatorname{diag}(\Lambda_E,\Lambda_J)
+\binom{U_E}{U}\begin{pmatrix}U_E^*&U^*\end{pmatrix}.
$$

With $A_0=U_E^*W_EU_E+U^*WU$, inverse comparison, the $JJ$
inverse block and the ordinary Woodbury identity give

$$
M^{-1}\preceq W-WU(I+A_0)^{-1}U^*W\preceq W_c,
\qquad A_\rho\succeq I+A_0.
$$

The weaker statement $M\succeq W^{-1}$ alone would not justify
subtracting the channel term. This argument retains the original
same-channel domination; it proves semidefiniteness, without a
strict spectral gap for $N$.

For any one fixed Hermitian eighteen-dimensional coefficient
$Q_{\rm s}$, define the finite source row map and coefficient by

$$
B=R^*(WM-I)-\Beta^*A^{-1}U^*WM=R^*NM,
$$

$$
C=M(N+NRQ_{\rm s}R^*N)M,\qquad
\Theta=R^*NR\succeq0.
$$

The sign and negative inertia of this entire finite source operator
are determined by

$$
\boxed{n_-(C)=n_-(\Theta+\Theta Q_{\rm s}\Theta).}
$$

For completeness, for any source $w$ set
$v=R^*NMw$, $a=\Theta^\dagger v$ and $e=Mw-Ra$.
Since $\ker\Theta=\ker(N^{1/2}R)$, $v$ belongs to
$\operatorname{ran}\Theta$ and $R^*Ne=0$. Hence

$$
w^*Cw=a^*(\Theta+\Theta Q_{\rm s}\Theta)a+e^*Ne.
$$

Conversely, taking $w=M^{-1}Ra$ realizes the first term exactly.
The map to $a$ is injective on every negative definite source
subspace, so this decomposition gives both inequalities for negative
inertia. It also handles singular $N$ and $\Theta$. In particular
$C\succeq0$ iff the small matrix is PSD, and any strict negative
witness can be chosen in $M^{-1}\operatorname{ran}R$. This preserves
quadratic sign and negative inertia; it neither identifies an
Euclidean minimum eigenvector nor asserts existence of an optimizer.
Eighteen coordinates refer to this fixed lift, not the complete
1281-dimensional retained positivity problem.

#### Keep the common far Gram before taking the inverse

Let $\Sigma=\Sigma_{\max}$, $\kappa=33/32$ and let $G$ be the
SAME signed far Gram with its complete paid allowance. For a source
with actual finite weighted far energy, write

$$
z=W_{\rm far}^{1/2}u_{\rm far},\quad
F_\infty=W_{\rm far}^{1/2}R_{\rm far}V,\quad
F_\infty^*F_\infty\preceq G,
$$

$$
k_{\rm actual}=k_J+\kappa\|z\|^2,\quad
b_{\rm actual}=b+\kappa F_\infty^*z,\quad
k_J=w^*MNMw,\quad b=Bw.
$$

Here $b$ and $b_{\rm actual}$ are columns. Let $a_\Sigma<0$ be
the negative first pivot of $\Sigma$. The condition
$a_\Sigma+\kappa G_{00}<0$ is already supplied by the accepted
$A_{\max}=\kappa-\kappa^2G_{00}/(-a_\Sigma)>0.7772979$;
no new scalar evaluation is needed. Thus
$\Xi=\Sigma+\kappa G$ has seventeen positive and one negative
eigenvalues.

To retain all far covariances, augment $F_\infty$ by a factor of
$G-F_\infty^*F_\infty$ to obtain
$\widetilde F^*\widetilde F=G$. The negative-pivot decomposition
of $\Sigma^{-1}$ gives

$$
I+\kappa\widetilde F\Sigma^{-1}\widetilde F^*
\succeq\left(1-\frac{\kappa G_{00}}{-a_\Sigma}\right)I\succ0.
$$

Completing the square over the augmented far variable and using
Woodbury therefore yields the common lower bound

$$
\boxed{
k_{\rm actual}+b_{\rm actual}^*\Sigma^{-1}b_{\rm actual}
\ge k_J+b^*\Xi^{-1}b.}
$$

The minimization enlarges the possible far responses. Its minimizer
need not come from an actual source. This construction uses the
exact inverse of $\Xi$; it is distinct from both the archived fixed
trials and the calibrated fixed-linear trial rule.

For $Q_{\rm s}=\Xi^{-1}$, set $S=N^{1/2}R$. The two Schur
complements of
$\left(\begin{smallmatrix}I&S\\S^*&-\Xi\end{smallmatrix}\right)$
and the positive identity on $\ker N$ give

$$
\boxed{n_-(C_{\rm sharp})=n_+(\Xi+\Theta)-17.}
$$

Thus this lower source operator has a negative direction exactly
when $\Xi+\Theta\succ0$. A strictly negative quadratic value for
$\Xi+\Theta$ instead excludes negative directions of
$C_{\rm sharp}$. Exact zero thresholds still require their own
analysis; absence of a strict negative source is not by itself an
exclusion of every semidefinite endpoint update.

#### The missing numerical interface is a common inverse Gram

The finite task is $MX=R$ and the joint eighteen-dimensional Gram
$\Theta=R^*W_cR-R^*M^{-1}R$. For an exact rational trial matrix
$X_0$, put $E_0=R-MX_0$ and
$L_X=R^*X_0+X_0^*R-X_0^*MX_0$. The existing inverse-residual
certificate gives

$$
R^*W_cR-L_X-E_0^*WE_0
\preceq\Theta\preceq R^*W_cR-L_X.
$$

It requires the entire common residual Gram, including every cross
term. The old two sources and the original scalar inverse optimum
do not supply it. The saved lift/channel/far packets also do not
archive $R^*WR$ on this lift. The common inverse certificate remains missing;
no block solve or numerical sign for $\Xi+\Theta$ is supplied here.
The threshold does not require computing $\Xi^{-1}$ explicitly.
The dependence on $\Theta$ is Loewner monotone, whereas $\Theta+\Theta Q_{\rm s}\Theta$ is generally not.

The [finite-lift consumer and packet](https://github.com/the-omega-institute/trureturing-experiments/tree/cd81daec08450f7154e12744dc5012cf062ac69c/docs/reports/weil-c27)
supply the first missing interface, with $Y=R_JV$:

$$
G_J=Y^*W_JY,\qquad
S_J=G_J-\Beta_V^*A_\rho^{-1}\Beta_V=Y^*W_cY.
$$

All30720 finite rows and every cross term are retained. The existing
certified disjoint Cauchy action uses a fixed512-term expansion with its
absolute remainder. The original residual generators, positive weights,
exact implicit lift, nineteen-channel map and channel inverse are reused.
No selected inverse, old source action, scalar/channel supplier or full
1281-dimensional target is regenerated.

The1024-bit application takes88.26 seconds, with maximum exported
$S_J$ entry width below $4.132\times10^{-178}$. An independent1536-bit
execution of the same consumer takes132.23 seconds: all1620 pairs of
actual matrix-entry intervals overlap, with972 endpoint-identical;
all45 guarded files remain unchanged. The six direct generator-row
checks pass in both executions. Width diagnostics describe the chosen
evaluation and are not intrinsic uncertainty or condition numbers.

The five archived matrices include $\Xi+S_J$, an entry enclosure of
one exact Loewner upper matrix for $\Xi+\Theta$. Its scalar endpoints
are not Loewner matrix endpoints, and a positive upper matrix would
not establish positivity of the actual threshold. No threshold sign is
tested. This supplies $S_J$, while the common $MX=R$ action and complete
inverse-residual Gram remain missing. It is a numerical application of
the existing Cauchy and matrix identities, without a new general theorem,
algorithm or Lean verification.

The [cached upper selector](https://github.com/the-omega-institute/trureturing-experiments/tree/5e12e20859da48eeeb070616f1ae0b01fae4d211/docs/reports/weil-c27)
consumes only the archived $U_{\rm th}=\Xi+S_J$. The accepted
seventeen-positive-direction bound and $S_J\succeq0$ reduce this
upper matrix's inertia test to its determinant sign. One1024-bit
Arb determinant takes0.53 seconds and encloses
$\det U_{\rm th}\simeq1.06742140729487513\times10^{-1359}>0$.
Thus this exact upper is positive definite under the inherited premises.
The1536-bit execution gives an overlapping positive interval with
nonidentical endpoints; all40 guarded files remain unchanged. The
existing degree-based export rule uses11584 absolute determinant bits
while retaining the640-bit entry grid. No Gram, source action, inverse,
solve or scientific supplier is replayed.

This positive upper does not decide $\Xi+\Theta$ or certify a negative
source. The inexpensive exclusion selector is therefore insufficient;
this route still needs a sharper common inverse/residual bound or
another sufficient ordered estimate. No actual retained/cofinal
positivity, Robin-tail, RH or Lean result is supplied.

The [two-source projection upper](https://github.com/the-omega-institute/trureturing-experiments/tree/06656aef3fb215e0331c4a9496fe669185a87043/docs/reports/weil-c27)
uses the archived exact $Z=[w_0,w_1]$ and $M_JZ$ to supply

$$
A_Z=Z^*M_JZ,\quad B_Z=Z^*Y,\quad
K_Z=B_Z^*A_Z^{-1}B_Z\preceq Y^*M_J^{-1}Y,
\qquad H=\Xi+\Theta\preceq U_2=\Xi+S_J-K_Z.
$$

Only $B_Z$ and an unexported $A_Z$ diagonal are newly contracted.
The first diagonal and both directed cross enclosures are reused.
One existing two-column adjoint Cauchy projection uses unweighted exact
sources, then the same implicit $V$; six raw generator-column checks
cover both sources and modes0,39,1280. A native two-by-two solve with
eighteen right sides forms every cross term of $K_Z$. No old source
action, forward lift profile, finite Gram, scalar/channel supplier or
F/D solve is regenerated.

The fixed1024-bit application takes9.17 seconds and encloses
$\det U_2\simeq-2.2564304658181403\times10^{-1361}<0$.
The1536-bit execution takes10.55 seconds: all724 matrix-entry interval
pairs have identical endpoints, while the two strictly negative
determinant intervals overlap with nonidentical endpoints. The same
algorithm is used; all40 guarded files remain unchanged.
Under the inherited same-object channel-aware inverse comparison and
seventeen positive directions of $\Xi$, both $U_2$ and $H$ therefore
have seventeen positive and one negative direction. The accepted inertia
identity gives $n_-(C_{\rm sharp})=0$ for this whole finite-$J$,
fixed-eighteen-lift lower source comparison, including sources outside
$\operatorname{span}Z$. Its strict-negative-source criterion is
excluded without supplying the complete common inverse. This does not
exclude actual sufficient updates generally or settle semidefinite
endpoint updates. Actual common-domain/far-energy identification,
good-block/far certification, retained/cofinal positivity and Robin tail remain open. This is a numerical application of existing
projection and inertia results, without generic novelty or Lean
verification.

Even a certified negative $C_{\rm sharp}$ would only identify a
direction for further actual certification. A sufficient full update
still needs an upper bound for the SAME source on
$d+\Gamma+b_{\rm lift}^*\Sigma_L^{-1}b_{\rm lift}<0$, including
the good-block inverse cost $\Gamma$, actual far cost and actual
Schur complement $\Sigma_L$. The exclusion upper compression
$\Sigma_{\max}$ cannot substitute for $\Sigma_L$ there. The
inherited common-form/domain and inverse/comparison premises remain.
No accepted calculation is repeated, and no actual retained/cofinal
positivity, Robin-tail, RH, generic novelty or Lean result is claimed.


#### The same finite comparison also controls positive-denominator endpoints

Keep the SAME finite $J$, eighteen-column lift, nineteen channels,
$\rho=1/32$, $\overline W$, $\overline L$ and upper compression
$\Sigma=\Sigma_{\max}$. The actual common-form/domain and inverse
identifications, finite far energy, channel comparison and two-sided
far enclosure remain premises. The negative projection upper supplies
$H=\Xi+\Theta$ with inertia17 positive,1 negative,0 zero, the same as
$\Xi$. The following is an application of the preceding block inertia
and square completion, with no new numerical evaluation.

Put $S=N^{1/2}R$ and $P_s=I+S\Xi^{-1}S^*$. The two Schur complements
of $\left(\begin{smallmatrix}I&S\\S^*&-\Xi\end{smallmatrix}\right)$,
using the identical nonsingular inertias of $\Xi$ and $H$, give
$P_s\succ0$. Consequently

$$
C_{\rm sharp}=MN^{1/2}P_sN^{1/2}M\succeq0,
\qquad \ker C_{\rm sharp}=\ker(NM).
$$

This kernel statement needs no strict spectral gap for $N$.
For one eligible source $w$, write $b=R^*NMw$ and
$k_J=w^*MNMw$. Use the same augmented far map
$\widetilde F^*\widetilde F=G$ and embed its actual far response as
$\widetilde z=(z,0)$. The accepted strict far coefficient gives

$$
P_f=I+\kappa\widetilde F\Sigma^{-1}\widetilde F^*\succeq\alpha I,
\qquad\alpha=1-\kappa G_{00}/(-a_\Sigma)>0.
$$

The square completion is an exact identity on these common objects:

$$
\begin{aligned}
\mathcal K+b_{\rm actual}^*\Sigma^{-1}b_{\rm actual}
={}&w^*C_{\rm sharp}w\\
&+\kappa\left\langle
\widetilde z+\widetilde F\Xi^{-1}b,
P_f(\widetilde z+\widetilde F\Xi^{-1}b)
\right\rangle,
\end{aligned}
$$

where $\mathcal K=k_J+\kappa\|z\|^2$ and
$b_{\rm actual}=b+\kappa\widetilde F^*\widetilde z$.
Both terms on the right are nonnegative. Equality forces $NMw=0$,
then $b=k_J=0$, then $z=0$. In particular

$$
\mathcal K+b_{\rm actual}^*\Sigma^{-1}b_{\rm actual}=0
\quad\Longrightarrow\quad
\mathcal K=0,\ b_{\rm actual}=0.
$$

Thus for every positive $d\ge\mathcal K$, the strict inequality
$d+b_{\rm actual}^*\Sigma^{-1}b_{\rm actual}>0$ holds. A zero
one-negative-core threshold with positive denominator is excluded.

The conclusion extends to any finite jointly eligible source block
$W_{\rm src}$ on this same $J$, without requiring independent columns.
Let $K_{\rm actual}$ and $B_{\rm actual}=\mathcal BV$ be its common
charge Gram and row map. Apply the preceding scalar statement to every
coefficient vector and its actual linear-combination source. It gives

$$
D+B_{\rm actual}\Sigma^{-1}B_{\rm actual}^*\succ0
\qquad(D\succ0,\ D\succeq K_{\rm actual}).
$$

Bordered inertia therefore leaves exactly one negative direction in
$\Sigma+B_{\rm actual}^*D^{-1}B_{\rm actual}$. Since
$V^*\overline LV\preceq\Sigma$, this matrix dominates the compression
of $\overline L+\mathcal B^*D^{-1}\mathcal B$. The specified full lower
update is not PSD, including its positive-denominator semidefinite
endpoint cases. The common source/action/far law is required on the
whole source span; unrelated scalar charges cannot be substituted.

Nonsingularity of $H$ is material. For the finite-matrix example
$M=N=1$, $W_c=2$, $R=e_0^*$, $G=0$ and
$\Sigma=\Xi=\operatorname{diag}(-1,I_{17})$, one has
$H=\operatorname{diag}(0,I_{17})$ and $C_{\rm sharp}=0$.
Taking $w=d=1$ and $z=0$ gives $\mathcal K=1$, $b_{\rm actual}=e_0$
and $\Sigma+b_{\rm actual}b_{\rm actual}^*/d\succeq0$.
Thus nonnegativity of $C_{\rm sharp}$ alone would not exclude the
endpoint. The strict projection certificate supplies the extra
nonsingularity for the present data.

This excludes only this fixed-majorant lower-update family with
positive-definite denominator and finite-$J$ sources. Other majorants,
bases and source supports, actual $S_N$ positivity, retained/cofinal
positivity and Robin tail remain undecided. The argument uses the
compression order directly; it does not replace an actual sufficient
Schur complement by $\Sigma_{\max}$. It is a conditional application
of existing matrix identities, without a generic novelty or
Lean-verification claim.


#### The projection also excludes the same complete-Gamma comparison

The same two-source projection supplies a stronger conditional
application than the fixed finite-source exclusion. Keep the actual
exterior operator $H_{\rm ext}$, selected support $E=1281{:}2048$,
diagonal $\Lambda$, complete comparison $T=\Lambda+B_{\rm GP}$,
and the original retained residual map $R_{\rm res}$. The common
form/domain, inverse and sound enclosure premises remain in force.
Here $B_{\rm GP}$ includes the complete Gamma boundary and even pole;
this $T$ is not the nineteen-channel surrogate used in $\overline W$.

For arbitrary retained $v$, use the SAME actual selected trial
$x_0(v)=F^{-1}B_{\rm ret}v$, and write

$$
Q(v)=v^*A_{\rm ret}v-x_0(v)^*Fx_0(v),\quad
r(v)=R_{\rm res}v=Cv-H_{\rm ext}E x_0(v),\quad E^*r(v)=0.
$$

For every $E$-supported correction $t$, the full-comparison margin is

$$
m_T(v,t)=Q(v)+t^*Ft
 -(r(v)-H_{\rm ext}Et)^*T^{-1}(r(v)-H_{\rm ext}Et).
$$

Apply the earlier finite inverse-variational restriction to
$X=[E,Z]$, with the archived $Z=[w_0,w_1]$. The same block completion
as in the scalar dual formula, with two columns instead of one, gives

$$
\sup_t m_T(v,t)\le Q(v)
 -(Z^*r(v))^*A_Z^{-1}(Z^*r(v)),\qquad A_Z=Z^*\mathcal M Z,
$$

where $\mathcal M$ is the complete-$T$ effective action defined above.
The archived $A_Z=Z^*M_JZ$ is exactly this finite energy, and
$B_Z=Z^*R_{\rm res}V=Z^*R_JV$. This application uses positive
$B_0=E^*TE$, $D_0=F-B_0$ and the common finite restriction of $T$.
It neither assumes a full-space optimizer nor identifies $M_J^{-1}$
with a compression of an infinite inverse. The source programs'
complete boundary and periodic diagonal, together with their mixed
$F^{-1}$ and $D_0^{-1}$ action terms, supply this correspondence;
finite proposal channels do not replace $T$ in those actions.

Set $Q_V=V^*QV$, $Y=R_JV$ and
$F_V=(R_{\rm far}V)^*W_{\rm far}(R_{\rm far}V)$. The already
identified common objects satisfy

$$
V^*\overline LV=Q_V-S_J-\kappa F_V\preceq\Sigma_{\max},
\qquad F_V\preceq G,\qquad
\Xi=\Sigma_{\max}+\kappa G.
$$

Consequently the SAME exact matrices obey

$$
Q_V-K_Z\preceq\Sigma_{\max}+S_J+\kappa G-K_Z=U_2.
$$

Choose $a\ne0$ with $a^*U_2a<0$ from the accepted strict projection
certificate. The implicit lift $V$ is injective, so $v=Va\ne0$.
Fix this $v$ once. Then

$$
\sup_t m_T(v,t)\le a^*(Q_V-K_Z)a\le a^*U_2a<0.
$$

For every admitted channel comparison $T_U=\Lambda+UU^*$ with
$UU^*\preceq B_{\rm GP}$ and common inverse-form domains,
$T_U\preceq T$ gives $m_{T_U}(v,t)\le m_T(v,t)$. Thus the same
nonzero retained direction prevents whole-retained positivity
certification by any such channel refinement, for all corrections on
this selected $E$. Adding dual test rows, completing a dual inverse,
or changing a numerical cutoff while representing this SAME
$T,E,\Lambda$ cannot alter the negative exact comparison margin.
The finite $J$ here supplies dual tests, not a truncated exterior.

This is a failure of the specified inverse-residual lower comparison,
not a negative direction of the actual Weil operator. Other selected
supports, a changed diagonal or prime comparison, and estimates using
actual information beyond this $T$ remain distinct routes. No new
numerical contraction is needed. The actual form/domain and inverse
identifications, source/lift/far correspondence and sound-cache
premises have not been discharged by this application. Actual retained
or cofinal positivity and Robin tail remain unresolved; no new
generic theorem, algorithm or Lean verification is claimed.


#### A cached norm bound admits a small actual-surplus shift

The unchanged complete comparison is excluded above. A distinct
conditional construction uses the actual positive difference from it.
Keep the SAME actual $H_{\rm ext}$, $T$, $E$, exterior complement $O$,
effective action $\mathcal M$, residual and lift. Put

$$
D_0=E^*(H_{\rm ext}-T)E,\qquad
C_0=O^*(H_{\rm ext}-T)E,\qquad
\Pi=(H_{\rm ext}-T)_{OO}-C_0D_0^{-1}C_0^*.
$$

Under the inherited common form/domain and inverse identifications,
the actual selected exterior Schur form is
$\mathcal A=\mathcal M+\Pi$. The existing GLOBAL prime/diagonal
slack supplies $H_{\rm ext}-T\succeq I/632$: the earlier weighted row
has $q(59/10-r_q)>1/400$, $q\le79/50$, and
$\Lambda\preceq A_\Gamma-(59/10)I$. This uses the complete cancellation
$H_{\rm ext}-T=A_\Gamma-\Lambda-C_{\rm p}$ on the common form domain;
a bound only on its selected block would not suffice.
Minimizing that global quadratic form over the finite $E$ coordinate
gives $\Pi\succeq I/632$ on $O$.

Fix the archived exact384-bit $w_0$, with SAME full
$u=\mathcal Mw_0$ and $h=w_0^*u>0$. The accepted common-column packet already contains an enclosure of
$E_J$ and an upper bound for $E_F$, where

$$
E_J=\sum_{m=2049}^{32768}W_m|u_m|^2,\qquad
E_F=D_{\rm far}\|u_{\rm far}\|_2^2.
$$

Here $W_{\rm far}=D_{\rm far}I$ is the original positive CONSTANT
far weight. Thus this particular weighted far energy does control the
unweighted norm. The existing pilot contains that exact constant and
all positive middle weights; their $J$ slice starts at array index768.
With $w_{\min,J}=\min_{m\in J}W_m$ and directed cached upper bounds,

$$
\|u\|_2^2\le U_u:=\frac{E_J^{\rm up}}{w_{\min,J}}
 +\frac{E_F^{\rm up}}{D_{\rm far}},\qquad
uu^*\preceq U_uI\preceq p_{\rm up}\Pi,\qquad
p_{\rm up}=632U_u.
$$

For any directed $0<h_{\rm low}\le h$, put

$$
t_{\rm cap}=\frac{h_{\rm low}}{h_{\rm low}+p_{\rm up}}.
$$

Every fixed rational $0<t\le t_{\rm cap}<1$ satisfies
$p_{\rm up}\le h(1-t)/t$. Consequently the existing rank-one shift
is admissible under these premises:

$$
\mathcal M_t=\mathcal M+\frac{t}{h(1-t)}uu^*
\preceq\mathcal A,\qquad
\mathcal M_t((1-t)w_0)=u.
$$

The associated charge and row change by
$\mathcal K_t=\mathcal K+th$ and
$\mathcal B_t=\mathcal B+t\,w_0^*R_{\rm res}$.
The full $u$, including its far action, remains unchanged.
This construction changes the comparison using actual surplus and is
not excluded by the preceding obstruction for unchanged $T$.

The [cached scalar application](https://github.com/the-omega-institute/trureturing-experiments/tree/923ab4a9acaa9aa66d52df450a30145239b32479/docs/reports/weil-c27)
uses only exact rational arithmetic on
the accepted energies, positive weights and $h$ enclosure. It does not
recompute an action, energy, inverse, source, channel or far bound.
Its exact rational output gives, approximately,
$U_u=4541.41733$, $p_{\rm up}=2870175.75239$ and
$t_{\rm cap}=0.000374611014$. Under the stated premises the stored
$t=2^{-13}=1/8192$ is an eligible interior example. This cap is a
sufficient eligibility bound, not the largest admissible shift. The constant-weight identification and all actual
form/domain/source correspondences remain explicit premises.

This supplies no sign of the necessary quadratic
$\ell(t)=k_J+th+(b_J+t r_V)\Xi^{-1}(b_J+t r_V)^*$.
The earlier sole direct evaluation remains inconclusive. Actual
success also requires a joint sufficient upper with the new good-block
charge, the SAME actual complement and full far response. An admissible
parameter alone does not establish that upper. No actual retained or
cofinal positivity, Robin-tail or RH conclusion, generic novelty or
Lean verification is claimed.


#### The cached fixed trial excludes that entire sufficient shift interval

The small shift is eligible but does not rescue this specified lower
update. Reuse the stronger-base compression $\Sigma_{\max}$, its
negative pivot $a=a_{\max}<0$, positive complement, saved exact
seventeen-vector $x_J$ and full paid PSD far Gram $G$ from the
far-enclosure-gap calculation. These are the SAME objects; $\Xi$ is
not substituted for $\Sigma_{\max}$.

Use $\tau$ for the shift parameter, keeping the far row distinct, and set

$$
r=w_0^*R_{\rm res}V=w_0^*R_JV,\qquad
g_0=T_{\max}x_J+(\overline{b_{J,0}}/a)e_0,\qquad
g_\tau=g_0+\tau(\overline{r_0}/a)e_0.
$$

For the SAME fixed trial, changing the finite row from $b_J$ to
$b_J+\tau r$ changes its signed variational value by exactly

$$
2\tau\Re(rg_0)+\tau^2|r_0|^2/a.
$$

The full $u$ and its far action remain unscaled. Reuse verbatim the
cached $A_{\rm low}>0$, completed-square penalty $P_0$, and lower
$L_0>36.044697$ for $\mathcal K+q_{\max}$. Choose a directed upper

$$
P_1\ge\frac{\kappa^2|r_0/a|^2G_{00}}{A_{\rm low}}.
$$

The metric triangle inequality in the SAME PSD $G$ bounds the shifted
far penalty by $(\sqrt{P_0}+\tau\sqrt{P_1})^2$ for $\tau\ge0$.
Combining this with $\mathcal K_\tau=\mathcal K+\tau h$ gives

$$
\mathcal K_\tau+
q_{\max}(\mathcal B_\tau V)
\ge L_0+c_1\tau+c_2\tau^2,
$$

where all coefficients are rounded downward, with

$$
c_1\le h_{\rm low}+2\Re(rg_0)
-2\sqrt{P_0P_1},\qquad
c_2\le |r_0|^2/a-P_1.
$$

The [thin scalar consumer and exact rational packet](https://github.com/the-omega-institute/trureturing-experiments/tree/726ed4d08f4d7b37ae15079d78a0f29bf6c48f75/docs/reports/weil-c27)
reuse the old lower, completion constants, trial and budget. Only the
new mixed scalar and shifted penalty are evaluated; no old action,
inverse, solve, Gram, far production or reference profile is rerun.
The new coefficients are approximately $c_1=-1404.30017560541$ and
$c_2=-32507.0069794674$. Exact rational minimization of the outward
lower polynomial over $[0,t_{\rm cap}]$, without a parameter scan,
has its minimum at $t_{\rm cap}$ and gives, under the inherited
actual common-form/domain, inverse/comparison, far-enclosure and
sound-cache premises,

$$
\boxed{\mathcal K_\tau+q_{\max}(\mathcal B_\tau V)
>35.514069\quad(0\le\tau\le t_{\rm cap}).}
$$

For every eligible rational $0<\tau\le t_{\rm cap}$ and every
positive $D\ge\mathcal K_\tau$, the existing one-negative-core
criterion therefore excludes PSD of
$\Sigma_{\max}+(\mathcal B_\tau V)^*(\mathcal B_\tau V)/D$.
This matrix upper-bounds the compression of
$\overline L+\mathcal B_\tau^*\mathcal B_\tau/D$, excluding that
specified stronger-base lower update. No good-block inverse upper
is needed for this exclusion. The zero endpoint is the old construction.

The sole new1024-bit scalar application takes0.0113 seconds and exports
640-bit outward enclosures and exact rational coefficients. This
does not decide the earlier inconclusive $\ell$ packet. The interval
endpoint is only a sufficient budget bound; larger truly eligible
shifts, different sources, bases and majorants remain unexcluded.
Failure of this lower update is not actual Weil negativity. Actual
retained/cofinal positivity and Robin tail remain unresolved.
no generic novelty or Lean verification is claimed.


## A proved high-energy law and its four-component characteristic geometry

Taira–Willems–Wrochna, *Large eigenvalues of the Connes–Moscovici
operator*, [arXiv:2609.32639v1](https://arxiv.org/pdf/2609.32639v1),
26 September 2026, proves the logarithmic Weyl law previously predicted
for a specified Connes–Moscovici operator. The inspected primary has
45 pages and PDF SHA-256
`49cf5e3863459148b249c9ae721c2297024f1f1055025ba8ef9ed87c8893ffbb`.
The interfaces used here are Theorem 1.1 and Corollary 1.2 on p.2,
the explicit spectral-scope statement on p.5, §§2.1–2.4 on pp.7–10,
the counting argument in §5.3 on p.36, and Theorem A.11 on p.41.
This is a primary-source
application, not an independent audit of the microlocal proof,
numerical reproduction, new spectral theorem or Lean verification.

### The proved operator and its parameters

The differential expression and its distinguished selfadjoint extension
are

$$
P=-\partial_x(x^2-1)\partial_x-4\pi^2x^2,
\qquad P_{\rm sa}:D(P_{\rm sa})\subset L^2(\mathbb R)\to L^2(\mathbb R).
$$

Section 2.4 fixes the domain: the logarithmic terms at $x=\pm1$
are excluded, and the even and odd parts have respectively the
specified sine-type and cosine-type boundary conditions at infinity.
The differential expression alone does not specify this extension.
The spectrum is discrete and unbounded in both directions. The older
Connes–Moscovici notation uses $W_{\rm sa}=-P_{\rm sa}$ and calls the
relevant eigenvalues negative; its parameter called $E$ is the square
root of the present eigenvalue parameter, as Remark 1.6 explains.

With

$$
I(a)=\int_1^\infty\left(
\sqrt{\frac{x^2+a-1}{x^2-1}}-1\right)dx\qquad(a>0),
$$

Theorem 1.1 gives some $E_*>0$ and a smooth remainder such that

$$
R(E)=-\frac{\log E}{16\pi\sqrt E}+O(E^{-1/2}),
\qquad R'(E)=O(E^{-3/2}\log E).
$$

All sufficiently large positive eigenvalues are simple and are
characterized, with $n\in\tfrac12\mathbb Z$ sufficiently large, by

$$
2I\left(1+\frac{E_n}{4\pi^2}\right)+\frac14+R(E_n)
=n+O(E_n^{-\infty}).
\tag{W1}
$$

No numerical value of $E_*$ or explicit constants for these remainder
symbols are supplied by this application. Corollary 1.2 proves

$$
N_+(E)=\frac{4\sqrt E}{2\pi}
\left(\log\frac{\sqrt E}{2\pi}-1+2\log2\right)+O(1).
\tag{W2}
$$

Thus setting $T=4\sqrt E$ gives exactly the main counting function
$T\log(T/(2\pi e))/(2\pi)$ of the classical Riemann–von Mangoldt
formula. This is a parameter match for the main term, not an
identification of individual eigenvalues or of the oscillating zero
count. The primary explicitly preserves that distinction on p.5.
High-energy simplicity in (W1) is also a statement about $P_{\rm sa}$;
it is not the missing simplicity of the actual Weil ground state in
the preceding spectral-triple discussion.

### A literal four-phase symmetry after the scale is recorded

The source uses $E=h^{-2}$ and the global $h$-dependent real symbol

$$
p_h(x,\xi)=(x^2-1)\xi^2-4\pi^2h^2x^2-1,
\qquad h>0.
$$

Put $a_h=2\pi h$ and $y=\xi/a_h$. Then its characteristic equation
becomes the symmetric relation

$$
p_h(x,a_hy)=0
\quad\Longleftrightarrow\quad
(x^2-1)(y^2-1)=1+a_h^{-2}.
\tag{W3}
$$

Both $|x|$ and $|y|$ exceed one on this curve. There are four
components labeled by their two signs, and

$$
C(x,y)=(-y,x),\qquad C^2=-I,\quad C^4=I
$$

preserves (W3), cycling the labels as
$(\sigma_1,\sigma_2)\mapsto(-\sigma_2,\sigma_1)$.
In the original symbol coordinates this is

$$
B_h=\begin{pmatrix}1&0\\0&a_h\end{pmatrix},\qquad
\mathcal C_h=B_hCB_h^{-1}
=\begin{pmatrix}0&-a_h^{-1}\\a_h&0\end{pmatrix},
\qquad p_h(\mathcal C_h(x,\xi))=p_h(x,\xi).
\tag{W4}
$$

The last identity follows by substitution, and
$\det\mathcal C_h=1$ preserves the two-dimensional symplectic form.
This action exchanges the ends approaching $x=\pm1$, $|\xi|=\infty$
with the ends approaching spatial infinity and $\xi=\pm a_h$.
It is a scale-dependent transport of position and momentum boundaries.
Using the unscaled quarter-turn on $(x,\xi)$ instead would give

$$
p_h(C(x,\xi))-p_h(x,\xi)
=(a_h^2-1)(x^2-\xi^2),
$$

which is not identically zero at general $h$. The scale factor in
(W4) therefore cannot be dropped.

The matrix $C$ in normalized coordinates is the same algebraic matrix
as the existing FIB composition operation $C=MJ$ in the
[FIB volume, §149](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md).
This supplies a concrete common four-phase action after the coordinate
normalization is specified. It does not identify the integer composition
carrier with this continuous characteristic curve. Symbol invariance
alone does not establish a unitary action on the chosen operator domain
or compatibility with the full boundary conditions and quantization
remainder in (W1).

There is, independently, an existing operator-level Fourier symmetry
to reuse. Appendix A, Theorem A.11 on p.41, recalls Connes–Moscovici,
*The UV prolate spectrum matches the zeros of zeta*,
[PNAS 119 (2022), e2123174119, Theorem 1.6](https://doi.org/10.1073/pnas.2123174119):
this same $P_{\rm sa}$ commutes with the source's Fourier transform
$\mathcal F$, the interval projection $Q$, and
$\widehat Q=\mathcal FQ\mathcal F^{-1}$. It is the unique selfadjoint
extension of $P_{\min}$ commuting with $Q$ and $\widehat Q$.
Thus the Fourier compatibility of this specified extension is already
established source mathematics, rather than a new obligation to prove
from (W4). The original theorem is used here as recalled in the inspected
primary; no new audit of the 2022 proof is claimed. It does not identify
the functional Fourier action with a transformation of legal FIB sources.

A FIB-to-spectral bridge would still need a map from legal recursive
sources to this operator's admitted data, an intertwining of the actual
recursion and observations, and the quantization and arithmetic
correspondence. Counting four components or sharing the matrix $C$
does not construct that map. In particular the five-window address
rules are not boundary conditions for $P_{\rm sa}$.

The high-energy theorem should be reused in its own spectral model.
It neither settles the actual Weil ground-state comparison nor bounds
the complete signed $I_\psi(\log N)$ at the selected Robin source.
Those arithmetic estimates remain unproved.

## The exact height clock fails to reproduce the zero-count fluctuations

The main-term match in (W2) has a quantitative boundary supplied by a
classical theorem, rather than a new spectral calculation. Kai-Man Tsang,
*Some Ω-theorems for the Riemann zeta-function*,
Acta Arithmetica **46** (1986), 369–395,
[DOI:10.4064/aa-46-4-369-395](https://doi.org/10.4064/aa-46-4-369-395),
states the unconditional result

$$
S(t)=\Omega_\pm\!\left(
\left(\frac{\log t}{\log\log t}\right)^{1/3}\right)
\tag{T1}
$$

in Theorem 1, equation (1.4), printed p.369. The adjacent stronger
estimate (1.3) uses the critical-line property supplied by [`riemannHypothesis`](../../D5/S3/Zeros/GRH.lean). The comparison here uses (1.4). Theorem 2, printed p.370,
gives a dyadic version: for some $c>0$ and all sufficiently large $T$,

$$
\sup_{t\in[T,2T]}\,\pm S(1/2,t)
\ge c\left(\frac{\log T}{\log\log T}\right)^{1/3}.
\tag{T2}
$$

Here the source's allowed range of $\sigma$ includes $\sigma=1/2$.
The inspected [publisher PDF](https://www.impan.pl/shop/publication/transaction/download/product/105022?download.pdf)
has SHA-256
`c6f9404e6e1b29202dd11adbefab220903d2400ef05345922795431f3ee2ad6f`.
These theorem statements and equation (1.1) were read from the scanned
printed pages 369–370; no audit of Tsang's proof is claimed.

### Counts of the same height, with all zero multiplicities

Write

$$
m(t)=\frac{t}{2\pi}\log\frac{t}{2\pi e},\qquad
Q(t)=\left(\frac{\log t}{\log\log t}\right)^{1/3}.
$$

Let $N_\zeta(t)$ count every nontrivial zero with $0<\gamma<t$,
including multiplicity and without imposing $\beta=1/2$. At heights
away from zero ordinates, the source's equation (1.1) is

$$
N_\zeta(t)=m(t)+\frac78+S(t)+O(t^{-1}).
$$

Using (W2) with its already fixed clock $E=t^2/16$ gives

$$
D(t):=N_\zeta(t)-N_+(t^2/16)
=S(t)+\frac78+O(1).
\tag{T3}
$$

The bounded remainder here is a consequence of the two cited counting
laws; no explicit numerical constant is asserted. In particular,
$D(t)=\Omega_\pm(Q(t))$. A version keeping a specified height window
is: for some $c_1>0,C_1$ and every sufficiently large $T$, there are
heights $t_T^+,t_T^-\in[T,4T]$, away from zero ordinates, with

$$
D(t_T^+)\ge c_1Q(T)-C_1,\qquad
D(t_T^-)\le-c_1Q(T)+C_1.
\tag{T4}
$$

To handle endpoints, apply (T2) on $[3T/2,3T]$, inside $[T,4T]$.
At a zero ordinate use the appropriate one-sided value and move to a
nearby height. The source records the jump as the total multiplicity;
this argument neither deletes repeated zeros nor assumes their
simplicity. Either endpoint convention for the high positive spectrum
changes its count by at most one, by the eventual simplicity in (W1).

Thus the multiset of all sufficiently large zero ordinates cannot
equal the transformed positive spectrum $\{4\sqrt{E_n}\}$ under this
exact clock. Finite changes to the head and a fixed index offset alter
the discrepancy only by $O(1)$ and cannot remove (T4).

### A correction bounded in units of mean spacing is also insufficient

Let $r(t)=t+\delta(t)$ be any height clock with
$\delta(t)=O(1/\log t)$. Since

$$
m'(t)=\frac{1}{2\pi}\log\frac{t}{2\pi},
$$

the mean value theorem gives $m(r(t))-m(t)=O(1)$. The spectral counting
law holds uniformly at sufficiently large arguments, hence

$$
N_\zeta(t)-N_+(r(t)^2/16)
=S(t)+\frac78+O(1).
\tag{T5}
$$

The constants may depend on the fixed bound on
$|\delta(t)|\log t$. Consequently even this corrected clock cannot
identify the eventual counts up to a uniformly bounded correction.
The scale $1/\log t$ is the scale of the mean zero spacing, up to the
constant $2\pi$; no assumption about actual consecutive spacings is
used.

More generally, if $r(t)/t\to1$ and an eventual count identification
with bounded error were achieved, (T3) would require
$m(r(t))-m(t)=S(t)+O(1)$. Another application of the mean value theorem
and (T1) would force

$$
(r(t)-t)\log t=\Omega_\pm(Q(t)).
\tag{T6}
$$

This is a necessary condition on a proposed arithmetic correction,
not a construction of one and not a sufficient spectral correspondence.
It excludes only the stated clocks for this specified operator; a
different spectral model or a larger arithmetic reparameterization
has not been excluded. A FIB address or four-phase relabeling does not
by itself supply the fluctuations required in (T6). The deduction is an
application of existing counting and oscillation theorems, with no
originality or Lean-verification claim. It supplies no signed estimate
for the original signed Robin tail.

## A reciprocal prime-potential budget and its saved step-weight obstruction

Keep the SAME actual exterior, finite $E$ block, complement $O$,
$u=\mathcal Mw_0$ and $h=w_0^*u>0$ from the surplus-shift application.
The [weighted Schur formula](liu2026tailcompensation.md) and the
complete global cancellation already used there give, on the inherited
common closed form domain,

$$
H_{\rm ext}-T\succeq\operatorname{mult}(v),\qquad
v=59/10-r_q\ge1/632.
$$

For every admitted $f=e+y$, with $e\in E$, $y\in O$, the original
unitary even cosine identification gives $\langle u,f\rangle=
\langle u,y\rangle$. Weighted Cauchy yields

$$
|\langle u,y\rangle|^2\le p_v(H_{\rm ext}-T)[e+y],\qquad
p_v=\int_I\frac{|u(x)|^2}{v(x)}\,dx.
$$

Taking the infimum over legal finite $E$ coordinates proves
$uu^*\preceq p_v\Pi$ for the SAME closed short $\Pi$.
Multiplication by $v$ need not preserve $E$ or $O$; the inequality
is a form restriction. The common form/domain closure, admitted $E$
shifts, original mass/phase and the displayed short identification
remain conditions. This is an application of standard weighted
Cauchy and the existing short variational definition, not a new
general theorem. A directed $p_v\le47h$ would suffice for the fixed
shift $t=1/48$, independently of its still separate actual positivity
score.

### Reuse the existing26cell margins without rebuilding the prime bound

For a saved cell $C\subset[0,1]$, the existing rational minimum
$\mu_C$ bounds $qv$, with $q(Ls)=1+(29/50)s^2$. Define

$$
v_C=\frac{\mu_C}{1+(29/50)(\sup C)^2},\qquad
W(Ls)=W(-Ls)=v_C^{-1}\quad(s\in C),\qquad
m=\max_Cv_C^{-1}.
$$

These disjoint outward cells cover the uncertain support strips too.
Thus $W\ge1/v$ almost everywhere and $p_v\le\int W|u|^2$.
Keep the original full source split $u=u_J+u_F$, $J=2049{:}32768$,
and the accepted complete unweighted far cap $\|u_F\|^2\le U_F$.
For $a_1=\int W|u_J|^2$, the weighted triangle gives

$$
\int W|u|^2\le(\sqrt{a_1}+\sqrt{mU_F})^2.
$$

The [source-specific application](https://github.com/the-omega-institute/trureturing-experiments/tree/96a31ada/docs/reports/weil-c27)
reuses the original640-bit coefficient enclosures, cell minima and far
cap. Only the missing finite weighted energy is computed. It retains
both cosine sum and difference frequencies and interval errors;
no old prime/source/action, inverse, solve, Gram matrix or far supplier
is repeated. Approximately,

$$
\min_Cv_C=0.00174356661223,\quad
a_1=656214.527747263,\quad mU_F=26846.3715529475,
$$

and the forward upper is $948518.835933079$, while
$47h=50553.3119129287$. That upper does not certify the fixed shift.
The numerical application is conditional on the same actual
identifications and sound archives; it is not a Lean result.

### The same step weight fails even with the most favorable far phase

The saved cell-energy lower endpoints give $a_-\le a_1$.
Exact rational postprocessing and integer square roots certify

$$
\sqrt{a_-}\ge810,\qquad \sqrt{mU_F}\le164.
$$

The standard reverse weighted triangle now gives for the SAME full
source, including every far phase satisfying its complete cap,

$$
\boxed{\int_IW|u|^2\ge(810-164)^2=417316>47h.}
$$

The strict comparison uses the archived upper endpoint for $h$.
It requires no further Fourier calculation. Therefore this exact
saved26-cell step majorant cannot supply the proposed multiplication-
weight budget at $1/48$; improving integration precision or the cross
estimate with the same $W$ cannot fix it.

This lower bound concerns $\int W|u|^2$, which is an upper majorant
of $p_v$. It is not a lower bound for $p_v$ or the optimal directional
constant relative to $\Pi$. The exact reciprocal potential, another
majorant, additional actual nonlocal surplus and other eligible shifts
remain unexcluded. No actual Weil negativity, retained/cofinal
positivity, Robin tail, RH or originality claim follows.

## A refined source budget from the same saved potential

Keep the actual forms, source, short, normalization and full far premises
of the preceding reciprocal-potential application. The old step-weight
obstruction concerns its precise26-cell function. A different majorant
can use the already accepted pointwise polynomial information within a
cell.

Let $\beta=29/50$, $q(s)=1+\beta s^2$, and let $P(s)$ be the saved
rational quadratic lower envelope for $q(s)v(Ls)$ on the last original
cell $[l,1]$, where $l=261826231978/274653072167$. Restore its coefficients
from the saved logarithm intervals, square-root bounds and possible-active
lists. Divide this cell into128 equal rational subcells, fixed before
evaluating any new integral. On a subcell $[a,b]$, put

$$
\widetilde W|_{[a,b]}=
\frac{1+\beta b^2}{\min_{[a,b]}P}.
$$

Keep the old weights on the other25 cells and reflect evenly to $I$.
Exact quadratic minima give $1/v\le\widetilde W\le W$ almost everywhere.
The outward support-switch strips remain included. Thus the old lower
bound for $\int W|u|^2$ supplies no lower bound for the new functional.

### Reuse the masses and integrate only the missing subcells

The saved finite source uses $J=2049{:}32768$ and the original unphased
cosine basis. Its physical reflected density is

$$
g(s)=2\left|\sum_{n\in J}u_n\cos(\pi ns)\right|^2,
\qquad \int_0^1g=a_0=\|u_J\|^2.
$$

Keep the cached $a_0$, first25 cell masses and last-cell total
$E_{\rm last}$. If $F$ is the zero-constant sine primitive of the
nonconstant harmonics of $g$, then

$$
F(l)=a_0(1-l)-E_{\rm last},\qquad F(1)=0.
$$

The squared-harmonic intermediate was not archived, so it is restored
once with the existing FLINT convolution/autocorrelation helper. Only
127 missing interior primitives are evaluated; the old26 cell integrals,
source/action, logarithm/Gamma comparison, inverse, solve, Gram and far
suppliers are reused. Both sum and difference frequencies, all coefficient
intervals and the accepted1024/640-bit arithmetic remain in force.

For the SAME $\widetilde W$, the saved153 masses give approximately

$$
a_1=\int\widetilde W|u_J|^2=10681.5778952432,
\qquad a_2=\int\widetilde W^2|u_J|^2=1164563.05493539,
$$

$$
m=\|\widetilde W\|_\infty=554.477544320329,
\qquad mU_F=25954.2272562998.
$$

Unweighted orthogonality $u_F\perp u_J$ allows the standard centered
Cauchy bound

$$
\int\widetilde W|u|^2\le
 a_1+2\sqrt{U_F}\sqrt{a_2-a_1^2/a_0}+mU_F.
$$

Its directed upper is $50854.0911649295$, above $47h=50553.3119129287$.
This upper is inconclusive for the fixed shift; it does not exclude the
new weight or actual eligibility.

### Charge the full orthogonal response with one Cauchy bound

Fix an auxiliary price $\lambda=640$, above the inherited uniform
weight bound632, independently of any new resolvent-moment evaluation.
It leaves the actual shift at $t=1/48$. Define

$$
R_\lambda=\int_I\frac{|u_J|^2}{\lambda-\widetilde W}
 =\sum_{C}\frac{E_C}{\lambda-\widetilde W_C}.
$$

The positive bounded multiplication operator $\lambda-\widetilde W$
and $\langle u_J,u_J+u_F\rangle=a_0$ give by weighted Cauchy

$$
a_0^2\le R_\lambda
 \left(\lambda\|u_J+u_F\|^2-\int\widetilde W|u_J+u_F|^2\right).
$$

Consequently the SAME complete far cap supplies

$$
p_v\le\int\widetilde W|u|^2
 \le\lambda(a_0+U_F)-\frac{a_0^2}{R_\lambda}.
$$

For directed enclosures, use
$\lambda(a_0^{\rm up}+U_F)-(a_0^{\rm low})^2/R_\lambda^{\rm up}$.
All terms describe one common source and weight; no separately attained
far or cross extremum is assumed. Only one scalar sum over the already
saved153 masses is new here.

The [cached-source application](https://github.com/the-omega-institute/trureturing-experiments/tree/ffa984aef314a03470e24cfb0c32f510b0081327/docs/reports/weil-c27)
gives $R_{640}\approx2.14857834484827$ and a directed complete upper
$U_{\rm res}\approx48941.0175472545$. Its exact exported endpoints certify

$$
\boxed{p_v\le U_{\rm res}<47h_{\rm low}\le47h,}
$$

where $47h_{\rm low}\approx50553.3119129287$. Thus the conditional
SAME-source directional budget is admitted at the preselected $1/48$.
The refinement takes5.797seconds; the subsequent cached-mass scalar
application takes0.0144seconds. No auxiliary price, shift, cell count or
precision scan is used.

These are source-specific applications of existing quadratic, finite
Fourier and weighted-Cauchy facts, with no new generic theorem or Lean
verification claimed. The actual common forms/domains, legal $E$ shifts,
unitary mass/phase identification, SAME closed short and sound full
source/far archives remain conditions. The actual sufficient score and
its good-block contribution, retained/cofinal positivity and the Robin tail remain unresolved.

### Transport the inverse majorant with the actual-surplus shift

The fixed-majorant shifted row above does not exhaust the eligible
construction. Retain the SAME positive effective action $\mathcal M$,
full $u=\mathcal Mw_0$, $h=w_0^*u>0$, and inverse majorant
$\overline W\succeq\mathcal M^{-1}$. The majorant is not identified
with the exact inverse. For an admitted $0<\tau<1$, the existing
rank-one inverse/Woodbury identity gives

$$
\mathcal M_\tau^{-1}
=\mathcal M^{-1}-\frac{\tau}{h}w_0w_0^*,\qquad
\overline W_\tau
=\overline W-\frac{\tau}{h}w_0w_0^*
\succeq\mathcal M_\tau^{-1}\succ0.
$$

This is an application on the inherited common inverse forms and
finite-rank actions, not a claim that an arbitrary subtraction
preserves a positive majorant. The admissibility premise remains
$\mathcal M_\tau\preceq\mathcal A$ for the actual exterior short;
the common domains and inverse identifications remain required.

Put $w_\tau=(1-\tau)w_0$, $h_\tau=(1-\tau)h$, and
$r=w_0^*R_{\rm res}$. Simultaneously transporting the base,
observer and charge gives the exact cancellations

$$
u^*\overline W_\tau R_{\rm res}-w_\tau^*R_{\rm res}
=\mathcal B,\qquad
u^*\overline W_\tau u-h_\tau=\mathcal K,
$$

$$
\overline L_\tau
=Q-R_{\rm res}^*\overline W_\tau R_{\rm res}
=\overline L+\frac{\tau}{h}r^*r.
$$

Consequently the SAME inverse-residual variational argument, for
every fixed $D>0$ with $D\ge\mathcal K$, supplies the conditional
lower construction

$$
S_N\succeq
\overline L+\frac{\tau}{h}r^*r
+\frac{\mathcal B^*\mathcal B}{D}.
$$

It retains a gain discarded by the held-$\overline W$ shifted
construction. The ordinary weighted-square identity is

$$
\frac{\tau}{h}r^*r+\frac{\mathcal B^*\mathcal B}{D}
-\frac{(\mathcal B+\tau r)^*(\mathcal B+\tau r)}{D+\tau h}
=\frac{\tau(h\mathcal B-Dr)^*(h\mathcal B-Dr)}
 {Dh(D+\tau h)}\succeq0.
$$

The archived exclusions for the held-majorant family remain valid
with their original scope. They do not exclude this larger lower
construction, which uses actual surplus beyond the unchanged
comparison $T$.

On the accepted exact lift, its stronger-base compression is
upper-bounded by

$$
\Sigma_\tau=\Sigma_{\max}+\frac{\tau}{h}r_V^*r_V,
\qquad r_V=w_0^*R_{\rm res}V.
$$

The cached finite row $b_J$, actual complete far row, full paid
Gram $G$, and charge floor remain unchanged. A compression exclusion
must test this NEW matrix, with its actual negative first pivot and
new positive complement; the old inverse or far-completion constant
cannot be substituted. There is no additional $\tau h$ charge and
no replacement of $b_J$ by $b_J+\tau r_V$ in this transported
construction. A positive compression lower would exclude only this
specified sufficient construction. A nonpositive lower would leave
its sign undecided. Neither outcome alone determines the actual
retained form, its good-block contribution, cofinal positivity,
the Robin tail or RH. No new general theorem or Lean verification
is asserted.

### The transported projection ceiling excludes the fixed shifted comparison

The archived two-source ceiling also transports, before any new
positive-complement or good-block solve. On the SAME inherited positive
inverse forms, finite inverse-variational restriction gives

$$
V^*(Q-R_{\rm res}^*\mathcal M^{-1}R_{\rm res})V
\preceq Q_V-K_Z\preceq U_2.
$$

Apply the preceding rank-one inverse identity with the SAME actual
$w_0$, full $u$, $h$ and residual map. Then

$$
\boxed{
V^*(Q-R_{\rm res}^*\mathcal M_\tau^{-1}R_{\rm res})V
\preceq U_{2,\tau}:=U_2+\frac{\tau}{h}r_V^*r_V.}
$$

Every admitted inverse-majorant/residual-trial lower construction
for $\mathcal M_\tau$, including the fully transported majorant
above, is dominated by the exact comparison on the left. A negative
direction of $U_{2,\tau}$ therefore prevents whole-retained positivity
certification by that fixed comparison. This upper ceiling concerns
the full exterior comparison; its two finite sources are inverse
trials, not a truncation of that exterior.

The [source-specific cached application](https://github.com/the-omega-institute/trureturing-experiments/tree/95cba44473164287deeb484d4483f4cc4ff1b255/docs/reports/weil-c27)
uses only the archived $U_2$,
$r_V$, BOTH directed endpoints of the true $h$, and the accepted
conditional $\tau=1/48$ budget. One new FLINT18 determinant gives

$$
\boxed{\det U_{2,1/48}<-4.93328\times10^{-1362}<0.}
$$

The original $U_2$ has at least seventeen positive directions, and
the exact rank-one addition is PSD; thus this new ceiling has
seventeen positive and one negative direction. The same nonzero
lifted retained direction rules out positivity certification by
any of the specified lower constructions for this $\mathcal M_{1/48}$.
This includes both the held-majorant and fully transported families,
for every admitted positive denominator and residual trial. It does
not give a negative direction of the actual Weil form.

The new determinant takes0.0286seconds. No source/action, energy,
projection, inverse, solve, Gram or complete-far supplier is repeated.
The planned seventeen-dimensional trial is unnecessary for this
fixed comparison and is not executed. These are applications of the
existing inverse-projection, rank-one inverse and inertia interfaces;
no generic novelty or Lean verification is claimed.

For the SAME source, an additional uniform test needs only exact
scalar arithmetic. If $U_{\rm res}$ is the saved complete upper for
$p_v$, then

$$
\tau_{\rm cap}=\frac{h_{\rm low}}{h_{\rm low}+U_{\rm res}}
$$

is a sufficient eligibility endpoint, because the saved complete
resolvent upper bounds the SAME $p_v$ independently of $\tau$.
The function $d(\tau)=\det(U_2+\tau r_V^*r_V/h)$ is affine, so

$$
d(\tau_{\rm cap})=(1-48\tau_{\rm cap})d(0)
 +48\tau_{\rm cap}d(1/48).
$$

Here $\tau_{\rm cap}>1/48$: a directed upper uses the LOWER
endpoint for $d(0)$, whose coefficient is negative, and the UPPER
endpoint for $d(1/48)$. The exact rational cached application gives

$$
\tau_{\rm cap}\approx0.0215048994247574,\qquad
\boxed{\sup_{0\le\tau\le\tau_{\rm cap}}d(\tau)
 <-4.36494\times10^{-1362}<0.}
$$

Thus this fixed-source comparison cannot certify whole-retained
positivity anywhere in the supplied sufficient eligibility interval.
The scalar application takes0.0145seconds and uses no new determinant
or matrix solve. Refining a residual trial or its numerical solver
inside this comparison cannot overcome that upper ceiling.

This interval is not the maximal actual capacity: an upper bound for
$p_v$ cannot exclude all larger actually eligible shifts. Additional
actual-surplus information permitting a larger shift, other positive
update directions, or a changed comparison/support remain distinct
routes. The actual common forms/domains, legal $E$ elimination,
unitary/SAME-short/inverse identifications and sound common
source/lift/full-far archives remain premises. Actual retained or
cofinal positivity and the Robin tail remain unresolved.

### Use the complete band to tighten the same-source surplus budget

Keep the SAME actual common forms/domains, legal $E$ elimination,
closed short, unitary unphased cosine identification, exact384-bit
$w_0$, full $u=\mathcal Mw_0$, true $h$, complete far cap $U_F$ and
reflected153-cell weight $\widetilde W\ge1/v$. The far source is
orthogonal to EVERY cosine mode0 through $N=32768$, beyond the
single relation $u_F\perp u_J$ used in the centered bound. This full
band identification is a source/domain premise, not a consequence
of the scalar cache alone.

Let $P_N$ project onto those modes, and put

$$
\beta_k=\langle e_k,\widetilde W u_J\rangle,\quad
E_N=\sum_{k=0}^N|\beta_k|^2,\quad
b^2=\|(I-P_N)\widetilde W u_J\|^2=a_2-E_N.
$$

The ordinary Bessel/orthogonal projection and Cauchy inequalities give

$$
\boxed{p_v\le a_1+2\sqrt{U_F}\,b+mU_F.}
$$

For interval evaluation subtract a certified LOWER for $E_N$ from
the saved UPPER for $a_2$, retain a nonnegative residual, and use
UPPER endpoints in the final budget. The full far self-energy remains
$mU_F$; no far mode or cross term is discarded.

Only the missing multiplication projection needs production. In the
reflected coordinate $s\in[0,1]$, write $c_l=\int_0^1\widetilde W(s)
\cos(\pi ls)\,ds$. The same rational cell boundaries and weights give
$c_0$ by weighted length and $c_l$, $l\ge1$, by the finite sum of
internal jumps times $\sin(\pi lt)/(\pi l)$. For the saved positive
input modes $J=2049{:}32768$,

$$
\beta_0=\sqrt2\sum_{n\in J}u_nc_n,\qquad
\beta_k=\sum_{n\in J}u_n(c_{|n-k|}+c_{n+k}),\quad1\le k\le N.
$$

This is the standard Toeplitz plus Hankel multiplication formula:
see Olver–Townsend, [arXiv:1202.1347v2](https://arxiv.org/pdf/1202.1347v2),
§2.2, (2.7), crediting Baszenski–Tasche. The substitution
$x=\cos(\pi s)$ gives the Chebyshev correspondence. Only the exact
multiplication identity is used; the subsequent continuous-coefficient
uniform approximation argument is not transferred to this step weight.
Coefficients through $2N$ suffice EXACTLY for the requested matrix
elements, without truncating the weight or its full squared norm.
One symmetric Laurent polynomial convolution supplies all $\beta_k$,
using FLINT's existing ball product rather than a new FFT implementation;
see Johansson, [arXiv:1611.02831v1](https://arxiv.org/pdf/1611.02831v1),
§6.1, and the [FLINT polynomial multiplication interface](https://flintlib.org/doc/arb_poly.html#c.arb_poly_mul).

The [same-source experimental application](https://github.com/the-omega-institute/trureturing-experiments/tree/d5345c96/docs/reports/weil-c27)
reuses the source/action, all153 source-cell masses, $a_1,a_2$, far
allowance and old determinants. It supplies

$$
E_N\approx1147558.75453915,\qquad
b^2<17004.300397,\qquad
\boxed{p_v<38420.120.}
$$

The complete cross upper is approximately1784.31468695. The new
budget improves the saved48941.0175473 resolvent upper, using the
same source and weight. The sole1024-bit computation takes9.17seconds;
all65537 weight coefficients and32769 projection coefficients are
archived for reuse. There is no new determinant, operator-source
action, inverse, solve, old source-cell integral or far supplier.

The two saved determinant enclosures also locate the zero of the
SAME affine ceiling $d(\tau)$, without a new matrix calculation:

$$
\tau_*\approx0.0266626470290776,\qquad
C_*:=h\frac{1-\tau_*}{\tau_*}\approx39265.5677943.
$$

Use the LOWER endpoint of the induced $C_*$ enclosure for the strict
budget test. The new complete upper passes it and supplies

$$
\tau_{\rm band}=\frac{h_{\rm low}}{h_{\rm low}+U_{\rm band}}
\approx0.0272333893565792,
\qquad
d(\tau_{\rm band})\approx4.83012948603\times10^{-1363}>0.
$$

Thus this stronger information supplies eligible parameters beyond the
previous negative-ceiling interval. The previous exclusion on its OLD
supplied interval remains valid. A positive ceiling at the new endpoint
does not prove a lower construction positive, identify maximal actual
capacity, or settle the good-block/sufficient score. Those are separate
remaining estimates.

There is no need to expand the fixed-price640 resolvent test space.
For any allowed test $q$, weighted Cauchy with
$A_\lambda=\lambda-\widetilde W>0$ gives

$$
\frac{|\langle q,u_J\rangle|^2}
 {\langle q,A_\lambda^{-1}q\rangle}
\le\lambda a_0-a_1.
$$

Consequently every upper-bound recipe of the form
$\lambda(a_0+U_F)-|\langle q,u_J\rangle|^2/
\langle q,A_\lambda^{-1}q\rangle$ is at least $a_1+\lambda U_F$.
At640 this recipe floor exceeds the required $C_*$ even if its test
space is enlarged. This is an obstruction to that upper-bound recipe,
not a lower bound for actual $p_v$; no further resolvent producer is run.

These are applications of existing Fourier multiplication, ball
arithmetic and projection inequalities to one common source, not new
general theorems or Lean verification. All stated actual form/domain,
short, unitary, full-band, source and sound complete-far/cache premises
remain conditions. Actual retained/cofinal positivity and the Robin tail remain unresolved.

### Transport the archived trial before another matrix solve

Use the supplied $\tau_{\rm band}$ above and BOTH true-$h$ endpoints.
The archived exact17trial $x$ and scalar enclosures already describe
the SAME $\Sigma_0=\Sigma_*+\delta H_{\rm lift}$, unchanged finite row
$b_J$, source row $r=r_V$ and complete paid PSD far Gram $G$.
Write $\Sigma_0=\left(\begin{smallmatrix}a_0&c\\c^*&F_0\end{smallmatrix}\right)$,
$a_0<0$, and

$$
g_0=\bigl((b_0-cx)/a_0,x\bigr),\quad m_0=rg_0,\quad
z_0=g_0^*Gg_0,\quad \mu=\tau/h,\quad
\eta=1+\mu r_0^2/a_0.
$$

For this real fixed trial, the standard rank-one update gives

$$
a_\tau=a_0+\mu r_0^2=a_0\eta,\quad
\theta=\frac{\mu r_0m_0}{a_\tau},\quad
g_\tau=g_0-\theta e_0,
$$

$$
q_\tau(x)=q_0(x)-\frac{\mu m_0^2}{\eta},\qquad
z_\tau=z_0-2\theta(e_0^*Gg_0)+\theta^2G_{00}.
$$

Indeed, the first gradient coordinate is
$(b_0-cx-\mu r_0r_+x)/(a_0+\mu r_0^2)$; subtracting its old
value gives $-\theta$. Expanding
$q_0(x)=(b_0-cx)^2/a_0+2b_+x-x^*F_0x$ under the SAME rank-one
update gives the displayed decrement. The Gram identity then follows
by expanding $g_\tau^*Gg_\tau$.

The cached $q_0$ is only a LOWER and is used in that direction.
Only the missing18term mixed scalar $e_0^*Gg_0$ needs a new contraction.
Recompute, rather than transfer the old far coefficient,

$$
A_\tau=\kappa-\frac{\kappa^2G_{00}}{-a_\tau}>0,
\qquad \kappa=33/32.
$$

The same-source far square completion supplies the directed lower

$$
\mathcal K+q_\tau(\mathcal BV)
\ge\ell_\tau:=(\mathrm{charge})_{\rm lo}+q_{0,\rm lo}
 -\left(\frac{\mu m_0^2}{\eta}\right)_{\rm up}
 -\left(\frac{\kappa^2z_\tau}{A_\tau}\right)_{\rm up}.
$$

The [saved scalar application](https://github.com/the-omega-institute/trureturing-experiments/tree/a2283cc01569193283e2a0ee12139cc66909e35b/docs/reports/weil-c27)
reuses all old trial, source, energy and Gram calculations. Its sole
fixed1024/640-bit run takes0.09882seconds and encloses

$$
\eta\simeq0.379630426033288183,\quad
a_\tau\simeq-4.47097042972572520\times10^{-32},\quad
A_\tau\simeq0.362304559585549403,
$$

$$
z_\tau\simeq55.6410065569858228,\qquad
(\kappa^2z_\tau/A_\tau)_{\rm up}\simeq163.323659119699822,
\qquad \boxed{\ell_\tau\simeq-177.935387035771641.}
$$

The strict pivot and coefficient guards pass, but this negative LOWER
is inconclusive about the exact score and about positivity. A positive
$\ell_\tau$ would exclude every $D>0,D\ge\mathcal K$ at the endpoint;
the fixed-$D$ order

$$
\overline L_{\tau_2}+\mathcal B^*\mathcal B/D
 -\overline L_{\tau_1}-\mathcal B^*\mathcal B/D
=\frac{\tau_2-\tau_1}{h}r^*r\succeq0
$$

would then extend that exclusion down the supplied interval. Its
antecedent is not established here. The old smaller-interval ceiling
exclusion and the enlarged conditional eligibility budget keep their
stated scopes.

No new inverse, solve, trial, matrix/determinant, source/action,
Fourier/potential or old energy/far supplier is run, and this fixed
recipe stops without scanning. A sufficient positivity certificate
still needs the SAME actual Schur complement and good-block inverse
cost; the projected18row and exclusion upper $\Sigma_{\max}$ cannot
replace them. All inherited actual inverse-form/domain, legal $E$,
SAME-short, unitary/source/lift and sound complete-far/cache conditions
remain premises. This is a numerical application of established
rank-one and square-completion identities, without a generic novelty,
Lean, actual retained/cofinal positivity, Robin-tail or RH claim.


### Reuse complete cached finite coordinates before a good-block metric

The common-column, finite-channel and actual-channel packets already
supply all inputs for a finite row on the complete retained space.
Keep the original real, unphased384-bit row0 source, residual map,
weights and mode order. With retained modes $0,\ldots,1280$, write

$$
c\in\mathbb R^{1281\times1},\quad
\Beta\in\mathbb R^{19\times1281},\quad
\chi=A_\rho^{-1}F_\phi^*\in\mathbb R^{19\times1}.
$$

Here $c$ is `common.column`, $\Beta$ is `boundary.finite_beta`, and
$\chi$ is `actual.channel_inverse_actual_column`. These are the saved
complete arrays; no new source or channel action is needed. Their
same-source finite common row is

$$
\boxed{b_J=c^*-\chi^*\Beta.}
$$

The new consumer assembles its1281 coefficients with one thin channel
product. Its consistency check uses the SAME implicit exact lift
$V=[-X;I]$, $X=P^{-1}C$, with the archived positive/remaining coordinate
order. Thus

$$
b_JV=(b_J)_\ell-(b_J)_gX
=c^*V-\chi^*\Beta V.
$$

Source identity, normalization and distributivity identify this with
`actual.actual_finite_row_on_lift`; interval overlap checks the numerical
implementation, rather than proving equality from overlap. The saved
1263-by18 inverse action is used only for this lift, never as an inverse
on an arbitrary new good-block row.

The sole fixed1024-working/640-export-bit application takes0.22688seconds, exports all1281 finite ordered coefficient intervals,
and overlaps the archived lift row in all18 check coordinates. The
[saved source and data](https://github.com/the-omega-institute/trureturing-experiments/tree/85ba706c298d2f13651941d06c3b5c8a8cd652c9/docs/reports/weil-c27) preserve
the six input pins, twelve invoked source/helper hashes, original
source identity, retained partition and inherited conditions. The packet
SHA256 is
`479b8da2bb1d490d0f4adf285a67797d733ec05d4dab33d88b6175946a89f28a`.
No old supplier, source/adjoint/channel projection, inverse, solve,
Gram, far or Fourier production runs; no scan or precision retry follows.

The export contains every retained coordinate of the FINITE source
contribution. The actual complete row $b=\mathcal B$ still includes the
SAME-source far mixed row. The unweighted full $r=w^*R$ and a usable
1263-dimensional inverse-metric bound are also not supplied by this
assembly. Completeness in retained coordinates does not remove the
finite-source cutoff.

### A sufficient joint border on the same old core

Apply the existing Schur and Haynsworth inertia formulas to a weaker
SAME-object retained lower form $L_*\preceq\overline L$. This is an
application interface, with its missing inputs stated explicitly, not
a new general theorem or a computed positivity certificate. In the
archived coordinate order let

$$
L_*=\begin{pmatrix}P&C\\C^*&A_0\end{pmatrix},\quad
P\succ0,\quad X=P^{-1}C,\quad
\Sigma_0=A_0-C^*X,
$$

where $P$ has dimension1263 and the nondegenerate18-dimensional
$\Sigma_0$ has inertia$(17+,1-)$. For the original COMPLETE source
rows $r,b$, choose an admitted $0<t\le\tau/h$ and $D>0,D\ge\mathcal K$.
The lower target is

$$
T=L_*+t r^*r+b^*b/D.
$$

Define

$$
\rho=r_\ell-r_gX,\quad \beta_0=b_\ell-b_gX,\quad
U=\begin{pmatrix}\rho\\\beta_0\end{pmatrix},\qquad
G_2=\begin{pmatrix}r_g\\b_g\end{pmatrix}
P^{-1}\begin{pmatrix}r_g^*&b_g^*\end{pmatrix}.
$$

Eliminating the good block and then the rank-two border gives

$$
J=\operatorname{diag}(t^{-1},D),\qquad
N_2=J+G_2+U\Sigma_0^{-1}U^*,\qquad
T\succ0\ \Longleftrightarrow\ \det N_2<0.
$$

Indeed the good-block Schur complement is
$\Sigma_0+U^*(J+G_2)^{-1}U$. Its border with lower block
$-(J+G_2)$ has two congruent block eliminations. Since $J+G_2\succ0$
and $\Sigma_0$ has exactly one negative direction, $N_2$ has at least
one positive direction; strict positivity of the updated core is
therefore equivalent to one negative direction of $N_2$. A strictly
negative quadratic value $e^*N_2e$ for one fixed exact nonzero $e$
already suffices. This sufficient border uses the actual old core and
complete same-source rows; it is distinct from the archived two-source
UPPER ceiling.

The joint metric is essential. For the algebraic example
$P=1,C=0,\Sigma_0=-1$, $r=(1,1)$, $b=(\pm1,1)$ and $t=D=1$,
the reduced rows and both marginal inverse energies are equal in the
two cases. The cross energy changes sign, giving border Schur scores
$1$ and$-3$. Consequently those marginal and reduced data alone do
not determine even the sufficient score's sign. This is an interface
counterexample, not a sign calculation for the retained source.

If no applicable old factorization is available, the standard scalar
Schur test offers an alternative for one COMPLETE fixed combination row
$s=\overline e_1r+\overline e_2b$ and a proposed $\Omega>0$:

$$
P-s_g^*s_g/\Omega\succ0
\quad\Longleftrightarrow\quad s_gP^{-1}s_g^*<\Omega.
$$

A new structured positivity test of this changed target could certify
that metric bound using the existing displacement elimination; no
inverse need be formed. With full-row uncertainty $s=s_J+f$ and a sound
joint bound $f^*f\preceq C_{\rm far}$, Young's inequality gives, for
$\eta>0$,

$$
s^*s\preceq(1+\eta)s_J^*s_J+(1+\eta^{-1})C_{\rm far}.
$$

The same full uncertainty must also control the reduced-core term.
No combination, metric bound, far majorant, numerical parameter scan
or new structured positivity run is supplied here. The choice
$e=(0,1)$, and at $t=\tau/h$ the choice $e=(\tau,1)$, return
previously studied recipes and do not create new targets by renaming
them. Pivot lists and saved actions
against18 particular right sides do not constitute general1263-block
factors; the cached17-dimensional inverse acts only inside the18-core.

This leaves a precise next input: the complete rows and their joint
good-block inverse metric, or a sound bound for one fixed combination.
The finite1281-row assembly supplies one missing finite component only.
All actual common-form/domain, legal elimination, SAME-short,
unitary/source/lift, comparison and sound complete-far/cache premises
remain conditions. No Lean result, actual retained/cofinal positivity,
Robin-tail bound or RH conclusion is obtained.

### Stop a fixed-charge old-base recipe before filling the joint metric

The true old-core trial and its lower value are already cached. Apply
the existing fixed-trial transport and bordered-inertia identities to
that core, rather than rerunning the inconclusive transport on the
compression UPPER $\Sigma_{\max}$. Keep the original real, unphased
384-bit row0 source, $\rho=rV$, $\beta_J=b_JV$ and exact17-column $x$.
The cached lower $q_{0,\mathrm{lo}}$ is a lower for this SAME trial:
the saved positive variational lower is strictly positive, so the
producer's `max(0,trial)` clipping was inactive.

Write the TRUE old core as
$\Sigma_0=\left(\begin{smallmatrix}a&c\\c^*&F\end{smallmatrix}\right)$,
with $a<0$ and the saved inertia$(17+,1-)$. Choose exact rational values

$$
t_+=\frac{\tau_{\rm cap}}{h_{\rm lower}},\qquad
\overline D=\operatorname{up}
  (\texttt{actual.refined_common_charge_upper}).
$$

This $t_+$ is only an UPPER COMPARISON; its own eligibility is not
asserted. Every supplied $0\le\tau\le\tau_{\rm cap}$ and actual
$h\ge h_{\rm lower}>0$ gives $t=\tau/h\le t_+$.
Two short contractions restore the true-core gradient and mixed scalar:

$$
g_0=\binom{(\beta_{J0}-cx)/a}{x},\quad m=\rho g_0,\quad
\eta=1+t_+\rho_0^2/a,\quad a_+=a+t_+\rho_0^2.
$$

The fixed-trial identity on $\Sigma_0+t_+\rho^*\rho$ gives

$$
q_{\mathrm{trial},t_+}
=q_{\mathrm{trial},0}-t_+m^2/\eta
\ge q_{0,\mathrm{lo}}-\operatorname{up}(t_+m^2/\eta).
$$

The sole1024-working/640-export-bit application takes0.10488seconds.
It certifies $a_+<0$ and $\eta>0$, with approximate values

$$
\begin{gathered}
t_+\simeq2.5319197720691323970\cdot10^{-5},\qquad
a_+\simeq-4.47097042972572520\cdot10^{-32},\qquad
\eta\simeq0.379630426033288183,\\
q_{0,\mathrm{lo}}\simeq-120.742434607587509,\qquad
\operatorname{up}(t_+m^2/\eta)\simeq60.8094277285621680,\\
q_{t_+,\mathrm{lo}}\simeq-181.551862336149677,\qquad
\overline D\simeq183.800677119682971,\\
\boxed{\overline D+q_{t_+,\mathrm{lo}}>2.24881478>0.}
\end{gathered}
$$

The updated core retains17 positive directions and has a negative
first diagonal, hence exactly one negative direction. The center
border's first pivot is positive, and its second Schur pivot is at
least the displayed strict margin. Thus the center border is PD.
Adding any actual PSD $G_2$ cannot make $N_2$ indefinite. The preceding
inertia application therefore gives one negative direction of the
auxiliary target with ZERO projected far response, without computing
the missing1263-good-block inverse metric. Loewner order extends this
exclusion throughout $0\le t\le t_+$ and $D\ge\overline D$ for the
same zero-response recipe.

The [source and directed data](https://github.com/the-omega-institute/trureturing-experiments/tree/a6747eec1610f0d473fda635a1160ddb0d98b181/docs/reports/weil-c27)
pin the seven cached inputs and source identities; packet SHA256 is
`685d3535cfbc21f6ad3d03b04126d5250ff76570265fbf7f315ca741a6b45af3`.
Only17 first-gradient and18 mixed-contraction terms are new. No
supplier, inverse, solve, profile, old trial quadratic, Gram, source
action, far action or parameter/precision scan is run.

Consequently an explicitly enlarged energy/Gram upper-only uncertainty
relaxation containing zero PROJECTED far response cannot certify this
fixed-$\overline D$ recipe uniformly. That relaxed response is not an
actual $u_F=Mw$ realization. A smaller source-dependent valid $D$, a
signed/correlated far-charge constraint excluding this relaxed point,
or a stronger TRUE baseline remains outside the obstruction. Merely
tightening upper envelopes while retaining that point cannot remove it.
The older unshifted actual-source exclusion is reused, not republished
as new. All common-form/domain/inverse/legal-elimination/SAME-short,
unitary/source/lift/comparison and sound full-far/cache premises remain
conditions. The actual full far completion, actual retained/cofinal
positivity, the signed Robin tail estimate, and Lean verification remain unresolved.

### Retain signed source correlations in the infinite principal tail

The previous fixed-charge exclusion does not cover a smaller legal,
source-dependent fee. Estimate that fee from the SAME actual far action

$$
u_F=G_{FJ}w-G_{FE}q+H_{FE}(q-p),
\quad E=\{1281,\ldots,2048\},\quad
J=\{2049,\ldots,32768\}.
$$

Keep the original constant $W_F=D_{\rm far}I$ and the saved inverse
profiles. The existing disjoint smooth kernel has principal term
$(-1)^{m+n}/[2(m+n)]$. Write $M=32768$, $L=1281$ and combine its two
source blocks BEFORE taking a norm:

$$
z_n=\begin{cases}-(-1)^nq_n,&n\in E,\\
(-1)^nw_n,&n\in J.\end{cases}
\qquad v_m=\frac{(-1)^m}{2}\sum_{n=L}^{M}\frac{z_n}{m+n}.
$$

This is a classical tail-Gram application. Partial fractions and the
[digamma recurrence](https://dlmf.nist.gov/5.5.E2) give, for $n\ne k$,

$$
S_{nk}=\sum_{m>M}\frac1{(m+n)(m+k)}
=\frac{H_{M+k}-H_{M+n}}{k-n}.
$$

On the diagonal the [trigamma series](https://dlmf.nist.gov/5.15.E1)
and the integral test give $S_{nn}\le1/(M+n)$. Define

$$
h_L=0,\qquad h_{n+1}=h_n+\frac1{M+n+1},\qquad
(Kz)_n=\sum_{k\ne n}\frac{z_k}{n-k}.
$$

Pairing the off-diagonal terms yields the directed quadratic upper

$$
Q_{\rm pad}=\sum_{n=L}^M\frac{z_n^2}{M+n}
+2\sum_{n=L}^M h_nz_n(Kz)_n
\ \ge\ \sum_{m>M}\left(\sum_{n=L}^M\frac{z_n}{m+n}\right)^2.
$$

Only positive diagonal padding is added to the exact Gram. Thus the
bound holds for signed real sources, with their E/J cross terms intact.
It does not follow from an entrywise matrix upper being a Loewner upper.
One linear Toeplitz convolution computes $Kz$ through the existing FLINT
ball polynomial product; the kernel orientation is $1/(n-k)$.
The saved finite $w^*Jw$ convolution is a different quadratic and is
reused as its own result, not recomputed here.

Let $R_w,R_q$ be the saved UNWEIGHTED smooth remainder norm uppers,
already including $\gamma$, and let $H_{\rm mix}$ be the saved WEIGHTED
bound for $H_{FE}(q-p)$. The complete actual-source estimate is

$$
N_{\rm new}=\frac{\sqrt{D_{\rm far}}}{2}
 \sqrt{\operatorname{up}(Q_{\rm pad})}
+\sqrt{D_{\rm far}}(R_w+R_q)+H_{\rm mix},\qquad
s=\|u_F\|_{W_F}^2\le E_{F,\rm new}:=\operatorname{up}(N_{\rm new}^2).
$$

All mixed-H and smooth remainder allowances, including the norm cross
terms, remain paid. A negative interval lower for $Q_{\rm pad}$ causes
no problem when its finite upper is nonnegative; a negative upper or
nonfinite result stops the prescribed computation.

Rebuild the independent charge constant with the required directions,

$$
K_{0,\rm up}=\operatorname{up}(m_J)
-\operatorname{lo}(h)-\operatorname{lo}(E_\phi),\qquad
D_{\rm new}=\operatorname{up}(K_{0,\rm up}+\tfrac{33}{32}E_{F,\rm new}).
$$

Then $D_{\rm new}\ge\mathcal K$ for the same actual source, and its
strict positivity is checked before using it as a legal denominator.
Subtracting an old far-energy UPPER from an arbitrary old charge UPPER
would not justify this conclusion.

The saved full-band Bessel projection and reflected potential remain
unchanged. With their saved $a_1,B^2,m_{\max}$, the existing budget
identity gives

$$
U_{F,\rm new}=E_{F,\rm new}/D_{\rm far},\quad
p_{\rm up}=\operatorname{up}
 (a_{1,\rm up}+2\sqrt{U_{F,\rm new}B^2_{\rm up}}
       +m_{\max}U_{F,\rm new}),\quad
\tau_{\rm new}=\frac{h_{\rm lower}}{h_{\rm lower}+p_{\rm up}}.
$$

This cap asserts sufficient conditional eligibility only. The prior
full-band budget already met its conservative capacity target; no new
determinant or capacity-sign claim is needed.

The sole fixed1024-working/640-export-bit application takes0.52936
seconds. Its directed endpoints have the following approximate values:

| Quantity | Previous upper | New upper |
|---|---:|---:|
| Complete weighted far energy |14.1648613043077766|9.16483973939069465|
| Positive source-valid fee |183.800677119682971|178.644404880862230|
| Supplied sufficient parameter cap |0.0272333893565792018|0.0358711862066475850|

The saved diagonal padding is approximately0.0310968581461585082,
the signed cross contribution85.8252958041207774, and
$Q_{\rm pad}\simeq85.8563926622669359$. The new principal weighted norm
upper is2.54859258899100702; the retained smooth remainder contributes
at most approximately$1.37047745623703291\cdot10^{-12}$ and the mixed-H
norm upper remains0.478756042961116999. Their complete norm upper is
3.02734863195349449. The rebuilt independent charge constant upper is
169.193163899615576 and the complete reflected weighted budget upper
is28909.5331794819506.

The [source and directed data](https://github.com/the-omega-institute/trureturing-experiments/tree/348943da339e0eb3eaf8b6d49a67e64a24c0b439/docs/reports/weil-c27)
pin nine accepted inputs, nine invoked source/helper files and nine
cached producer sources. Packet SHA256 is
`d09a5ab254d164cfd40982b31e1a155e31d6288b705d916bf248236a0d527606`.
Only one new length31488 signed-source linear convolution and its
quadratic reduction are performed. The original w, q and p, symbol
remainder certificates, weighted mixed-H bound, channel subtraction,
full-band projection and moment are reused. No old producer,
inverse/solve, far-mode array, new potential projection, determinant,
or parameter/source/precision scan is run.

This supplies a smaller positive legal fee and a larger sufficient
eligibility cap under the inherited actual common-form/domain,
inverse/legal-elimination/SAME-short, unitary/source/lift/comparison
and sound complete-far/cache premises. It does not give a negative
FULL border margin. In particular the earlier fixed-$\overline D$
auxiliary exclusion does not apply to this smaller fee; leaving that
exclusion's scope is not a positivity certificate. The actual signed
mixed far response, the relevant joint good-block inverse metric,
actual retained/cofinal positivity, Robin tail and Lean
verification remain unresolved. The tail identity and numerical
algorithms are classical results reused in a source-specific
application, not new generic mathematics.
