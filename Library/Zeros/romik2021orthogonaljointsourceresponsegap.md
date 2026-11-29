---
bibkey: romik2021orthogonaljointsourceresponsegap
authors: trureturing research synthesis
year: 2026
title: "Joint source response and a gap-free two-zero application"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#joint-source-response-and-a-gap-free-two-zero-application
claim: "Repository applications beginning with joint source response and a gap-free two-zero application. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../Analytic/romik2021orthogonal.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#joint-source-response-and-a-gap-free-two-zero-application) records these sections in their original setting.

## Joint source response and a gap-free two-zero application

Retain the original source, every conditional local-critical and complete-removal
premise in (LC263), all exterior zeros in $A$, and the fixed constants and
parameters of (LC267)--(LC279). Set $R=C_1L$, $C_1=128S$ and
$M_R=32R+R^2/2$. The additional bounds below are ordinary analytical
applications of the existing finite multiplier and (LC276), not new
factorization, degree-lowering or root-preservation theorems. They have
no Lean certification or originality certification.

### The two responses inherit an exact linkage

For $H=\mathscr T_nA$ and $V=\mathscr T_nA'$, the same falling-factorial
coefficient rule gives

$$
H'=V-\frac tnV',\qquad
\ell-s=-\frac tn(s'+s\ell).
\tag{LC280}
$$

This is a reused multiplier identity. In particular, the coefficient of
$t^n$ in $V-(t/n)V'$ cancels; no missing top-degree term is discarded.
It is also the normalization mechanism of the universal degree-lowering
supplier in `Blueprint/D5/S3/Zeros/Jensen/NormalizedJensenDegreeLowering.md`.
The source-specific estimate comes from combining that linkage with the
complete exterior response bound, rather than treating $\ell$ and $s$
as unrelated functions. Since $1/n=D^2/(\nu c^2)$ and $|t|\le2c$,
(LC276) and $|s\ell|\le(|s|+|\ell|)^2/4$ give

$$
\begin{aligned}
|\ell-s|&\le\frac{M_R}{\nu c}
&&(|t-c|\le D/16),\\
|(\ell-s)'|&\le\frac{32M_R}{\nu cD}
&&(|t-c|\le D/32).
\end{aligned}
\tag{LC281}
$$

Both are complex-disc estimates. The second applies Cauchy's estimate
on a circle of radius $D/32$ inside the first disc. Consequently

$$
\begin{aligned}
\eta-\chi'&=v'\ell+v(\ell-s)',\\
|\eta-\chi'|&\le\frac Dc
 \left(\frac{4R}{\nu}+\frac{128M_R}{\nu^2}\right)
 <\frac{D}{32c}=\frac{\rho}{32T}
\quad(|t-c|\le D/32,\ \nu\ge256R).
\end{aligned}
\tag{LC282}
$$

For the strict inequality, $R=128S\log(T+2)>384$ and
$4R/\nu+128M_R/\nu^2\le1/64+1/(16R)+1/1024<1/32$.
The constants $C_{\rm abs},C_b$ remain fixed source constants without a
numerical instantiation. This is a stronger joint bound than separately
estimating $|\chi'-1|$ and $|\eta-1|$ by $O(R/\nu)$.

### The derivative discrepancy retains a separate forcing term

For the unchanged recurrence (LC278), put $W_j=S_j-P_j'$. Differentiating
its first equation and subtracting gives the exact bookkeeping

$$
W_j=(\mathcal B-\alpha_j)W_{j-1}
       +v'P_{j-1}'+(\eta-\chi')P_{j-1},\qquad W_0=0.
\tag{LC283}
$$

This identity is reuse, not a propagation estimate. In particular,
$|v'|\le4\rho^2/\nu$ has no additional $1/T$ factor. A small coefficient
in (LC282) does not bound $W_r/P_r'$ at a node with a small slope.

### A core of at most two zeros permits growing total selection

Let the unchanged full selection have $r\le C_0L$ factors and put
$q=\#\{j:|\alpha_j-c|\le D\}$, counting every multiplicity.
Assume only $q\le2$ in addition to the existing conditional source
premises. The total selected degree $r$ may still grow; the new
restriction is on its central core, not on its distant selected roots.
Factor $Q=Q_{\rm core}Q_{\rm far}$ inside the proof and set
$\widehat A=AQ_{\rm far}=F/Q_{\rm core}$.
This auxiliary regrouping leaves the original $F,Q,P_r,S_r,J,G$
unchanged. No multiplicativity of $\mathscr T_n$ is used.

For $|a-c|\le D/4$, every added far root has $|a-\alpha_j|>3D/4$.
The complete product mass and central drift therefore obey

$$
K_{\widehat A}(a)\le(C_{\rm abs}+2C_0)\frac L{D^2},\qquad
\left|\frac{\widehat A'}{\widehat A}(c)\right|
 \le(C_b+C_0)\frac LD.
\tag{LC284}
$$

All original infinite exterior zeros and the actual far selected factors
remain in $\widehat A$. It is nonzero throughout this working disc.
Thus the full-product and coefficient-circle proofs in (LC267)--(LC277)
apply with $S_*=S+3C_0$, $E=128S_*L$ and the stronger threshold

$$
\nu\ge256E=32768(S+3C_0)L.
\tag{LC285}
$$

This reapplies their analytic inputs; it does not claim that removing
only the core meets the original definition of a complete selection.
In particular, $\widehat H=\mathscr T_n\widehat A$ is nonzero on
$|t-c|\le D/8$. Define $\widehat\ell,\widehat s,\widehat\chi,
\widehat\eta$ exactly as in (LC274)--(LC277), with $\widehat A$ replacing
$A$. Their complex derivative bounds use $E$ in place of $R$.

### The quadratic core has a forced nonzero node amplitude

In the complex disc $\mathcal D=\{|t-c|\le D/16\}$ those bounds give

$$
|\widehat\chi''|,\ |\widehat\eta'|
 <\frac{2200E}{\nu D}.
\tag{LC286}
$$

Indeed $\widehat\chi''=-v''\widehat\ell-2v'\widehat\ell'
-v\widehat\ell''$ and
$\widehat\eta'=-v'\widehat s'-v\widehat s''$.
Use $|v|\le4D^2/\nu$, $|v'|\le4D/\nu$, $|v''|\le2/\nu$ and (LC276);
the resulting constants are $2178$ and $2112$, respectively.
On the real diameter $I=[c-D/16,c+D/16]$, put
$U=v\widehat\chi'>0$. Since $v'/\sqrt v=2/\sqrt n$, (LC286) gives

$$
\frac{|U'|}{\sqrt v}\le\frac3{\sqrt n}
 +\frac{4400E}{\nu^{3/2}}<\frac18,\qquad
\frac{|v\widehat\eta'|}{\sqrt v}
 <\frac{4400E}{\nu^{3/2}}<\frac18.
\tag{LC287}
$$

Here $E>384$, $\nu\ge256E$, $n\ge\nu$ and $\sqrt\nu>256$;
$(6+4400/256)/256<1/8$ already bounds the larger complex comparison
used below. No sign of $\widehat\eta'$ is imposed.

When $q=2$, write its two real roots as $a_1,a_2$, allowing equality,
and set $m=(a_1+a_2)/2$, $\delta=(a_1-a_2)/2$ and
$x=\widehat\chi-m$. Apply the exact coupled recurrence only to this
auxiliary core, writing its responses as $p_q,w_q$. Thus the same full
source has $J=\widehat Hp_q$ and
$G=\widehat H(\widehat sp_q+w_q)$. For $q=2$,

$$
p_2=x^2-\delta^2-U,\qquad
p_2'=2x\widehat\chi'-U',\qquad
w_2=2\widehat\eta x-v\widehat\eta'.
\tag{LC288}
$$

At every real actual node, $x^2=\delta^2+v\widehat\chi'\ge v/2$,
so $x\ne0$. Equation (LC287) bounds both derivative errors by
$\sqrt2|x|/8<|x|/4$, while both leading terms have magnitude greater
than $|x|$. The two responses consequently have the sign of $x$ and
magnitude greater than $3|x|/4$. Returning to the original responses,

$$
P_r'(t)S_r(t)>\frac14
 \left(\frac{\widehat H(t)}{H(t)}\right)^2
 \begin{cases}
 1,&q=1,\\
 v(t),&q=2,
 \end{cases}
\quad(t\in I,\ J(t)=0).
\tag{LC289}
$$

For $q=1$, use $p_1=\widehat\chi-a_1$ and $w_1=\widehat\eta$.
For $q=2$, $p_2'w_2>x^2/2\ge v/4$. In both cases the exact equality
$H^2P_r'S_r=J'G=\widehat H^2p_q'w_q$ proves (LC289), retaining the
complete nonzero source amplitude. Every such node is simple. For
$q=0$, $J=\widehat H$ has no node in the disc.

### The entire inner complex disc has at most two real simple zeros

This assertion does not presume that the actual nodes are already real.
For $q=2$, put $\sigma_0=c/\sqrt n=D/\sqrt\nu$. Throughout $\mathcal D$,
$|t/c-1|\le1/4096$, so

$$
\left|\frac v{\sigma_0^2}-1\right|<\frac1{1024},\qquad
|\widehat\chi'-1|\le\frac{17}{64},\qquad
\left|\frac U{\sigma_0^2}-1\right|<\frac12.
\tag{LC290}
$$

In particular $\Re U>\sigma_0^2/2$. The analytic square root
$R_2(t)=\sqrt{\delta^2+U(t)}$, positive on the real diameter,
satisfies $|R_2|>\sigma_0/\sqrt2$. Here $|v|<2\sigma_0^2$ and (LC286)
give $|U'|/\sigma_0\le6/\sqrt n+4400E/\nu^{3/2}<1/8$.
Consequently $|R_2'|<1/8$. The two analytic branches

$$
f_+=\widehat\chi-m-R_2,\qquad
f_-=\widehat\chi-m+R_2,
\qquad p_2=f_+f_-,\qquad
|f_\pm'-1|<\frac12
\tag{LC291}
$$

are each injective: integrate their derivative difference along the
line segment between any two points of the convex disc. They each
preserve complex conjugation. A nonreal zero would therefore produce
two zeros of the same injective branch. Their zeros cannot coincide,
since $R_2\ne0$, and their derivatives do not vanish. It follows that
$\mathcal D$, including its boundary, contains at most two zeros of
$J$, all real and simple. At $q=1$, the same argument applies to
$\widehat\chi-a_1$; at $q=0$, nonvanishing was already established.

Let $t_\pm=c\pm D/16$. Since each branch is strictly increasing on $I$,
its complete node-existence criterion is

$$
f_\pm(t_-)\le0\le f_\pm(t_+).
\tag{LC292}
$$

Each satisfied branch criterion gives exactly one node. No complete
interlacing chain or membership of all selected source roots in $I$
is assumed. For $q=2$, the upper and lower branch nodes, when present,
lie within $\Delta=4ED/\nu+\sqrt6D/\sqrt\nu$ of
$a_{\max}=m+|\delta|$ and $a_{\min}=m-|\delta|$, respectively.
This follows from $|\widehat\chi-t|\le4ED/\nu$ and
$0\le R_2-|\delta|\le\sqrt U\le\sqrt6D/\sqrt\nu$ on the real diameter.
Containment of the corresponding closed $\Delta$-neighborhood in $I$
is a sufficient node-existence condition, as direct endpoint evaluation
of (LC291) shows.

The core regrouping and node-sign application use the individual
derivative bounds in (LC276); they do not assert that (LC282) alone
proves positivity. They allow growing total selection and retain every
actual exterior factor, but require central total multiplicity $q\le2$.
Removing that restriction, controlling arbitrary growing-core nodes
and their boundary crossings, and discharging the local all-critical
premise remain unpaid.

## Three core zeros at a fixed linear logarithmic budget

Retain the same original $F(z)=\Xi(\sqrt z)/\xi(1/2)$, multiplier,
$J,G,H,P_r,S_r$, and every local-critical and complete-removal premise
in (LC263). In particular, every actual source zero, with multiplicity,
in the closed radius-$4\rho$ disc centered at $1/2+iT$ is assumed
critical and removed in the full $Q$. The complete exterior $A=F/Q$
retains every other zero, possibly nonreal. Keep $T\ge32$,
$L=\log(T+2)$, $0<\rho\le1/8$, $c=T^2$, $D=T\rho$,
$\nu=n\rho^2/T^2$ and $r\le C_0L$, with positive integer $n$.

Reuse the regrouping $Q=Q_{\rm core}Q_{\rm far}$ and
$\widehat A=AQ_{\rm far}$ from (LC284). Its mass and drift estimates
use the far-root distances and total count, without a $q\le2$
restriction. Thus the zero-free $\widehat H=\mathscr T_n\widehat A$
and complete exterior jets in (LC276)--(LC277) apply to a core of
three, with $E=128(S+3C_0)L$ and $S=C_{\rm abs}+C_b+1$.
Removing only the core is not asserted to satisfy the original
complete-removal premise. No multiplicativity of $\mathscr T_n$
is used, and no exterior factor or theta tail is discarded.

Assume the core count, including multiplicity, is exactly $q=3$.
Write its actual real roots as $\alpha_1,\alpha_2,\alpha_3$, each
with $|\alpha_i-c|\le D$. Put

$$
\begin{gathered}
\mathcal D=\{t\in\mathbb C:|t-c|\le D/16\},\qquad
I=[t_-,t_+],\quad t_\pm=c\pm D/16,\\
\sigma=c/\sqrt n=D/\sqrt\nu,\qquad
\nu\ge8192E=2^{20}(S+3C_0)L.
\end{gathered}
\tag{LC293}
$$

Under these conditional inputs, every $J$-zero in the closed
$\mathcal D$ is real and simple, and there are at most three.
Every actual node satisfies the original-response bound
$P_r'S_r>(\widehat H/H)^2v^2/4$, where $v(t)=t^2/n$.
The argument below supplies the joint amplitude, complex branches
and endpoint criteria. This is an ordinary analytical application;
no Lean verification or originality certification is supplied.

### The exact cubic retains both complete exterior responses

Use hats throughout for the auxiliary complete exterior quantities.
Define

$$
\begin{gathered}
m=(\alpha_1+\alpha_2+\alpha_3)/3,\qquad \beta_i=\alpha_i-m,\\
a=\frac16\sum_{i=1}^3\beta_i^2,\qquad b=\beta_1\beta_2\beta_3,\\
Q_{\rm core}(m+z)=z^3-3az-b,\qquad
 a\ge0,\quad |b|\le2a^{3/2},\\
x=\widehat\chi-m,\qquad U=v\widehat\chi',\qquad
V_3=vU',\qquad Z_3=v(v\widehat\eta')',\qquad
M_3=3(x^2-a-U).
\end{gathered}
\tag{LC294}
$$

The invariant inequality follows from the real-source discriminant
$108a^3-27b^2=\prod_{i<j}(\beta_i-\beta_j)^2\ge0$.
Source roots may coincide, including an initial triple root.
For the same exact recurrence (LC278), use auxiliary responses
$p_3,w_3$ so that $J=\widehat Hp_3$ and
$G=\widehat H(\widehat s p_3+w_3)$. Applying
$\mathcal C=x-v\partial_t$ gives
$\mathcal C^21=x^2-U$ and
$\mathcal C^31=x^3-3Ux+vU'$. The coupled recurrence therefore gives

$$
\begin{aligned}
p_3&=x^3-3(a+U)x-b+V_3,\\
p_3'&=\widehat\chi'M_3-3U'x+V_3',\\
w_3&=\widehat\eta M_3-3v\widehat\eta'x+Z_3.
\end{aligned}
\tag{LC295}
$$

In particular $Z_3=vv'\widehat\eta'+v^2\widehat\eta''$.
All noncommuting derivative terms remain present. The polynomial
in an independent variable $z$ with these coefficients will be used
for comparison; $p_3$ is not asserted to be a cubic polynomial in $t$.

### A uniform complex jet budget

Put $\epsilon=E/\nu\le1/8192$. On the full closed $\mathcal D$,
reuse (LC276), with $E$ replacing $C_1L$, and (LC286). They give
$|\widehat\chi'-1|\le68\epsilon$,
$|\widehat\eta-1|\le64\epsilon$ and
$\max\{|\widehat\chi''|,|\widehat\eta'|\}<2200\epsilon/D$.
For one further derivative use
$\widehat\chi'''=-3v''\widehat\ell'-3v'\widehat\ell''-v\widehat\ell'''$
and
$\widehat\eta''=-v''\widehat s'-2v'\widehat s''-v\widehat s'''$.
The $m=1,2,3$ constants from (LC276) give respectively $104544$ and
$102432$, so

$$
\max\{|\widehat\chi'''|,|\widehat\eta''|\}
 <110000\epsilon/D^2.
\tag{LC296}
$$

Since $D/c=\rho/T\le1/256$ and $|t/c-1|\le1/4096$, we have
$|v/\sigma^2-1|<1/1024$,
$|v|\le2\sigma^2$, $|v'|\le3\sigma^2/D$ and
$|v''|\le2\sigma^2/D^2$. Product differentiation consequently gives

$$
\begin{aligned}
|U'|&\le6\sigma^2/D,& |U''|&\le32\sigma^2/D^2,\\
|V_3|&\le12\sigma^4/D,& |V_3'|&\le82\sigma^4/D^2,\\
|v\widehat\eta'|&\le\sigma^2/D,& |Z_3|&\le56\sigma^4/D^2.
\end{aligned}
\tag{LC297}
$$

For example the $U''$ coefficient is bounded by
$3+233200\epsilon<32$, while the $Z_3$ coefficient is
$453200\epsilon<56$. Here $S+3C_0>1$ and $L>3$ imply $E>384$,
so $\nu>8192\cdot384$. The estimates actually needed below are

$$
\begin{gathered}
|U-\sigma^2|<\sigma^2/32,\qquad |V_3|<\sigma^3/32,\\
\max\left\{\frac{|U'|}{\sigma},
\frac{|V_3'|}{\sigma^2},\frac{|v\widehat\eta'|}{\sigma},
\frac{|Z_3|}{\sigma^2}\right\}<1/256,\\
|\widehat\chi'-1|<1/64,\qquad |\widehat\eta-1|\le1/128.
\end{gathered}
\tag{LC298}
$$

These hold on $D/16$ directly from the individual jets. No joint
mismatch estimate confined to the smaller $D/32$ disc is used.

### A cubic amplitude estimate and the original node margin

The following elementary comparison controls repeated initial roots.
For $a\ge0$, $|b|\le2a^{3/2}$, $u>0$, $e\in\mathbb R$ with
$|e|\le u^{3/2}$, set
$C(z)=z^3-3(a+u)z-b+e$ and $h=\sqrt{a+u}$.
Since $h^3-a^{3/2}=uh+a(h-\sqrt a)\ge uh$,
$2h^3-|b-e|\ge2uh-u^{3/2}\ge uh>0$.
Signs at $-2h,-h,h,2h$ put one distinct real root in each of
$(-2h,-h)$, $(-h,h)$ and $(h,2h)$.
For any root $\lambda$, put $y=|\lambda|\le2h$. Its equation gives
$(y-h)^2(y+2h)\ge2h^3-|b-e|\ge uh$.
Thus $|y-h|\ge\sqrt u/2$. Adjacent roots have gap at least $\sqrt u$,
and

$$
|C'(\lambda)|\ge\frac32\sqrt u\,(|\lambda|+h)
 \ge\frac32u.
\tag{LC299}
$$

At a real actual node $t\in I$, $p_3(t)=0$ and (LC298) gives
$U>\sigma^2/2$ and $|V_3|<U^{3/2}$. Apply (LC299) with
$u=U,e=V_3$ at the root $x(t)$.
It yields $|x|/|M_3|<1/\sigma$ and $1/|M_3|<2/\sigma^2$.
Using (LC295) and (LC298), each of
$|(p_3'-\widehat\chi'M_3)/M_3|$ and
$|(w_3-\widehat\eta M_3)/M_3|$ is less than $5/256$.
Both real ratios $p_3'/M_3$ and $w_3/M_3$ exceed $1/2$.
Since $U=v\widehat\chi'>3v/4$ on $I$, the same original-node
identity (LC279) gives

$$
\begin{gathered}
p_3'w_3>\frac14M_3^2\ge\frac9{16}U^2
 >\frac{81}{256}v^2>\frac14v^2,\\
H^2P_r'S_r=J'G=\widehat H^{\,2}p_3'w_3,\qquad
P_r'S_r>\frac14\left(\frac{\widehat H}{H}\right)^2v^2>0.
\end{gathered}
\tag{LC300}
$$

Both nonzero amplitudes are real on $I$, so the returned margin
retains their squared ratio. This proves a relative node bound;
positivity of $\widehat\chi'$ and $\widehat\eta$ alone is insufficient.

### Complex branches on the entire closed target disc

Define $C_t(z)=z^3-3(a+U(t))z-b+V_3(t)$ and the fixed
$C_*(z)=z^3-3(a+\sigma^2)z-b$.
The latter has distinct real roots
$\lambda_1^0<\lambda_2^0<\lambda_3^0$, with gaps at least $\sigma$,
by (LC299). Put $h_0=\sqrt{a+\sigma^2}$.
On each fixed circle $|z-\lambda_j^0|=\sigma/8$,

$$
\begin{aligned}
|C_*(z)|&\ge\frac{\sigma}{8}\left(\frac78\right)^2
 |C_*'(\lambda_j^0)|
 \ge\frac{147}{1024}\sigma^2(|\lambda_j^0|+h_0),\\
|C_t(z)-C_*(z)|&\le3|U-\sigma^2||z|+|V_3|
 <\frac3{32}\sigma^2(|\lambda_j^0|+h_0)
 <|C_*(z)|.
\end{aligned}
\tag{LC301}
$$

For the perturbation bound use $|z|\le|\lambda_j^0|+\sigma/8$
and $h_0\ge\sigma$. Rouché gives exactly one simple moving root
$\lambda_j(t)$ in each fixed disc, for every $t\in\mathcal D$.
The roots have analytic labels on a neighborhood of the closed
parameter disc and preserve conjugation by uniqueness. In particular
$|\lambda_j(t)-\lambda_j^0|<\sigma/8$.
Each pairwise distance loses at most $\sigma/4$, giving
$|\partial_z C_t(\lambda_j)|\ge(9/16)|C_*'(\lambda_j^0)|$.
Implicit differentiation, rather than a Cauchy estimate on a smaller
disc, now gives

$$
\begin{gathered}
\lambda_j'=\frac{3U'\lambda_j-V_3'}{3(\lambda_j^2-a-U)},\qquad
|\lambda_j'|\le\frac{32}{9}\frac{|U'|}{\sigma}
 +\frac{32}{27}\frac{|V_3'|}{\sigma^2}
 <\frac1{54}<\frac1{32},\\
f_j(t)=\widehat\chi(t)-m-\lambda_j(t),\qquad
p_3=f_1f_2f_3,\quad J=\widehat Hf_1f_2f_3,\qquad
|f_j'-1|<\frac3{64}<\frac12.
\end{gathered}
\tag{LC302}
$$

Here $|\lambda_j|\le|\lambda_j^0|+\sigma/8
\le|\lambda_j^0|+h_0$ pays the numerator bound.
Line-segment integration in the convex closed $\mathcal D$ gives
$|f_j(t)-f_j(u)-(t-u)|\le(3/64)|t-u|$, so each branch is injective.
A nonreal zero would supply its distinct conjugate in the same branch,
contradicting injectivity. Branches cannot share a node because their
$\lambda_j(t)$ lie in disjoint fixed discs. The derivative bound and
zero-free $\widehat H$ imply simplicity, also at the target boundary.
This proves realness and at most three actual nodes on all of
$\mathcal D$, without deducing it merely from the reference cubic.

On $I$ each branch is real and strictly increasing, so its exact
existence criterion, including endpoint equality, and localization are

$$
\begin{gathered}
f_j(t_-)\le0\le f_j(t_+),\qquad
N_J(\mathcal D)=\sum_{j=1}^3
\mathbf1_{\{f_j(t_-)\le0\le f_j(t_+)\}},\\
b_j^*=m+\lambda_j^0,\qquad
\Delta_3=4ED/\nu+\sigma/8,\qquad
|f_j(t)-(t-b_j^*)|\le\Delta_3\quad(t\in I).
\end{gathered}
\tag{LC303}
$$

Every existing branch node lies within $\Delta_3$ of $b_j^*$.
Containment of $[b_j^*-\Delta_3,b_j^*+\Delta_3]$ in $I$ is sufficient
for existence; it is not a necessary condition. No three-node
existence, complete interlacing chain or membership of all original
selected roots in the target interval is asserted.

### Reused comparison and remaining interfaces

Nakano, Trinh and Wang, [*Beta Ensembles in the Freezing Regime and
Finite Free Convolutions*, arXiv:2603.01356v1](https://arxiv.org/html/2603.01356v1),
Theorem 3.1 and Lemma 3.9, supply the fixed finite-$N$ Hermite
finite-free comparison with real ordered initial data, allowing repeats.
For $N=3$, initial roots $\beta_i$ and time $\tau=\sigma^2$, their
probabilist-Hermite normalization identifies
$e^{-(\sigma^2/2)\partial_z^2}(z^3-3az-b)=C_*(z)$.
This finite comparison is reused literature, not a theorem for the
complete $J,G$ pair or its possibly nonreal infinite exterior.
The complete-source perturbation, joint amplitude and branch-speed
estimates above supply that restricted application interface.

The arbitrary-multiplicity real-node sign at the larger polynomial
budget (LC218) is also reused. The application here concerns a fixed
linear logarithmic $\nu$ budget with complex-node and boundary control.
At the stronger threshold (LC293), combine this three-core result with
(LC289)--(LC292) for $q\le2$: there are at most $q$ target nodes, all
real and simple, and for $1\le q\le3$ the node margin is
$P_r'S_r>(\widehat H/H)^2v^{q-1}/4$.
Repeated core roots are allowed subject to $q\le3$, while the total
selected multiplicity may grow to $C_0L$.

The fixed source constants remain numerically uninstantiated.
Uniform growing-core estimates for $q\le C_0L$ at $\nu=C_*L$, their
complex branches and boundary crossings, and discharge of the local
all-critical premise remain unresolved. No FIB ATOM bridge to these
signed complete-source estimates is supplied.

## Complete dual kernels and a shared root-response transport

Retain the original source, local all-critical and complete-removal
premises of (LC263), and the regrouping (LC284). In particular, every
exterior zero and every far selected factor remains in
$\widehat A=AQ_{\rm far}=F/Q_{\rm core}$. Retain total selected
multiplicity $r\le C_0L$, with $q\le r$. The core polynomial is monic,
of degree $q$, with real roots $\alpha_j$ satisfying
$|\alpha_j-c|\le D$; repeated core roots are allowed. Use
$E=128(S+3C_0)L$ and the complete auxiliary functions
$\widehat H,\widehat\ell,\widehat s,\widehat\chi,\widehat\eta$ from
(LC276)--(LC286), with $E$ replacing $C_1L$. Here
$\widehat H=\mathscr T_n\widehat A$,
$\widehat\ell=\widehat H'/\widehat H$,
$\widehat s=\mathscr T_n(\widehat A')/\widehat H$,
$v=t^2/n$, $\widehat\chi=t-v\widehat\ell$ and
$\widehat\eta=1-v\widehat s'$. Write
$\mathcal D=\{|t-c|\le D/16\}$ and
$I=[t_-,t_+]=[c-D/16,c+D/16]$.

This is a repo-derived analytical application of existing extraction
and finite-free suppliers, without Lean or originality certification.
The exact representation below does not certify its kernels' root
geometry or signed residues at growing degree. Those are separate
conditions, stated explicitly below.

### Literature suppliers and the coefficient convention

Martínez-Finkelshtein, Morales and Perales,
[*Real roots of hypergeometric polynomials via finite free convolution*,
arXiv:2309.10970v2](https://arxiv.org/html/2309.10970v2), Definition 2.5,
Propositions 2.11 and 2.13, supply the additive coefficient convention,
oriented interlacing and mesh preservation. Marcus, Spielman and
Srivastava, [*Finite free convolutions of polynomials*,
arXiv:1504.00350](https://arxiv.org/pdf/1504.00350), Definition 1.1
and Theorem 2.11, supply the same normalization and permutation average.
Sinclair, [*Finite free convolution via reproducing kernels and
squarefree algebras*, arXiv:2606.10870v2](https://arxiv.org/html/2606.10870v2),
Lemma 3.8, Proposition 3.9 and Corollary 3.11, connect the kernel pairing,
polarization and the classical Grace--Walsh--Szegő interface.

Throughout this application the convention, including lower-degree
arguments, is

$$
(P\boxplus_q R)(z)=\frac1{q!}\sum_{k=0}^q
 P^{(k)}(z)R^{(q-k)}(0).
\tag{LC304}
$$

This is the descending-coefficient convention of the first two
suppliers. Sinclair's ascending convention is used only through its
symmetric multiaffine polarization interface, not by identifying its
convolution symbol with (LC304). These general literature theorems are
reused, rather than reproved or counted as new source results.

### Generate both kernels from the same complete factor

For a holomorphic germ at $u=0$, set

$$
\begin{aligned}
\psi_t(u)&=\frac{t}{1+tu/n},&
K_t(u)&=(1+tu/n)^n\frac{\widehat H(\psi_t(u))}{\widehat H(t)},\\
M_t(u)&=e^{-\widehat\chi(t)u}K_t(u),&
b_t(u)&=u+\widehat s(\psi_t(u))-\widehat s(t),\qquad
N_t(u)=M_t(u)b_t(u),\\
M_t(u)&=\sum_{k\ge0}a_k(t)\frac{u^k}{k!},&
N_t(u)&=\sum_{k\ge0}d_k(t)\frac{u^k}{k!}.
\end{aligned}
\tag{LC305}
$$

In particular $a_0=1,a_1=0,d_0=0,d_1=\widehat\eta$.
Define a monic value kernel and a lower-degree response kernel by

$$
\begin{gathered}
R_{q,t}(z)=\sum_{k=0}^q\binom qk a_k(t)z^{q-k},\qquad
U_{q,t}(z)=\sum_{k=0}^q\binom qk d_k(t)z^{q-k},\\
\overline Q(z)=Q_{\rm core}(c+z),\qquad x(t)=\widehat\chi(t)-c,\\
C_t=\overline Q\boxplus_q R_{q,t},\qquad
W_t=\overline Q\boxplus_q U_{q,t},\qquad
C_t=\sum_{k=0}^q\frac{a_k}{k!}\overline Q^{(k)},\quad
W_t=\sum_{k=0}^q\frac{d_k}{k!}\overline Q^{(k)}.
\end{gathered}
\tag{LC306}
$$

Apply the exact exponential-tilt identity (LC202) to $\widehat A$
and to its source derivative. It gives, with the same $K_t$,

$$
\frac{\mathscr T_n(e^{uz}\widehat A)(t)}{\widehat H(t)}=K_t(u),
\qquad
\frac{\mathscr T_n((e^{uz}\widehat A)')(t)}{\widehat H(t)}
 =K_t(u)[u+\widehat s(\psi_t(u))].
\tag{LC307}
$$

Subtract $\widehat s(t)$ times the first identity from the second,
then apply $Q_{\rm core}(\partial_u)|_{u=0}$. The exact auxiliary
recurrences (LC278), now for the core, consequently have the representation

$$
\begin{gathered}
p_q(t)=C_t(x(t)),\qquad w_q(t)=W_t(x(t)),\\
J=\widehat H C_t(x),\qquad
G=\widehat H[\widehat s C_t(x)+W_t(x)].
\end{gathered}
\tag{LC308}
$$

This applies the existing tilt to both responses. The kernel is an
operator-symbol encoding; it does not replace the actual core by a
fictional repeated-root source or discard any exterior contribution.

### A common nonnegative weight transfers speed and response

Fix real $t\in I$ and suppose $R_{q,t}$ has simple real roots
$\beta_1<\cdots<\beta_q$. For $q\ge2$, mesh preservation makes
$C_t$ simple real-rooted even when $\overline Q$ has repeated roots.
The degree-one case follows directly from (LC304). Denote its ordered
roots by $\lambda_1<\cdots<\lambda_q$, and set

$$
R_{t,j}(z)=\frac{R_{q,t}(z)}{z-\beta_j},\qquad
\omega_{ij}=\frac{(\overline Q\boxplus_q R_{t,j})(\lambda_i)}
 {\partial_zC_t(\lambda_i)},\qquad
\gamma_j=\frac{U_{q,t}(\beta_j)}{\partial_zR_{q,t}(\beta_j)}.
\tag{LC309}
$$

Moving just one kernel root a sufficiently small positive distance
gives an oriented interlacing pair. Preservation of that orientation
implies that no ordered output root moves left. Implicit differentiation
identifies $\omega_{ij}=\partial\lambda_i/\partial\beta_j\ge0$.
Simultaneous translation gives the row sums; differentiating the sum
of output roots, which is the sum of the two input root sums, gives
the column sums. Linearity applied to
$U_{q,t}=\sum_j\gamma_jR_{t,j}$ then gives

$$
\begin{gathered}
\omega_{ij}\ge0,\qquad \sum_j\omega_{ij}=1,\qquad
\sum_i\omega_{ij}=1,\\
\lambda_i'=\sum_j\omega_{ij}\beta_j',\qquad
\frac{W_t(\lambda_i)}{\partial_zC_t(\lambda_i)}
 =\sum_j\omega_{ij}\gamma_j.
\end{gathered}
\tag{LC310}
$$

Here derivatives in $t$ use local analytic root labels. At an actual
node $x(t)=\lambda_i(t)$, put
$\delta_j=\widehat\chi'-\beta_j'$. The same weights occur in both
node amplitudes:

$$
p_q'=\partial_zC_t(\lambda_i)\sum_j\omega_{ij}\delta_j,
\qquad
w_q=\partial_zC_t(\lambda_i)\sum_j\omega_{ij}\gamma_j.
\tag{LC311}
$$

If all $\delta_j>0$, define
$\widetilde\omega_{ij}=\omega_{ij}\delta_j/
\sum_k\omega_{ik}\delta_k$. These weights are nonnegative with row
sum one, and the original complete response ratio is

$$
\frac{G(t)}{J'(t)}=\frac{w_q(t)}{p_q'(t)}
 =\sum_j\widetilde\omega_{ij}\frac{\gamma_j}{\delta_j},\qquad
\min_j\frac{\gamma_j}{\delta_j}\le\frac{G(t)}{J'(t)}
 \le\max_j\frac{\gamma_j}{\delta_j}.
\tag{LC312}
$$

Thus this transmission introduces no degree factor or division by a
separately estimated minimal actual-node slope. The missing signed
information has moved to the actual complete kernels, rather than
being supplied by the convex-combination formula.

### The precise kernel conditions still required

At $\nu\ge512E$, the complete jets already give

$$
|\widehat\chi'-1|\le68E/\nu<1/4,\qquad
|\widehat\eta-1|\le64E/\nu\le1/8
\quad(t\in\mathcal D).
\tag{LC313}
$$

For each growing degree under consideration, require the following
additional certificate, denoted $\mathsf K$:

* for every real $t\in I$, $R_{q,t}$ has $q$ simple real roots;
* for every complex $t\in\mathcal D$ and every root $\beta$ of $R_{q,t}$,
  $|\Im\beta|\le|\Im t|/4$;
* at every real $t\in I$, every residue $\gamma_j$ in (LC309) is strictly
  positive.

No quantitative mesh lower bound or degree-independent residue floor
is assumed here. None of these growing-degree conditions has been
established for the actual source by the preceding jets.

For any complex parameter, the permutation formula identifies $C_t(z)$
with the symmetric multiaffine polarization of $\overline Q$ evaluated
at $z-\beta_1,\ldots,z-\beta_q$. All arguments are in the same open
upper or lower half-plane when $\Im z$ lies outside their root strip.
The half-plane polarization supplier therefore gives

$$
C_t(z)=0\ \Longrightarrow\
\min_j\Im\beta_j(t)\le\Im z\le\max_j\Im\beta_j(t),
\qquad
J(t)=0\ \Longrightarrow\
\Im\widehat\chi(t)\in[\min_j\Im\beta_j(t),\max_j\Im\beta_j(t)].
\tag{LC314}
$$

This necessary condition uses the actual kernel, with no real-root
assumption on it at a complex parameter. If $t=a+iy\in\mathcal D$,
the vertical segment is in the same disc and (LC313) gives
$|\Im\widehat\chi(t)|\ge3|y|/4$. Under $\mathsf K$ this contradicts
(LC314) unless $y=0$, including on the closed target boundary.
For real parameters, expanding a simple kernel root along the imaginary
direction in $\mathsf K$ gives $|\beta_j'|\le1/4$, with the endpoint
values obtained by continuity. Consequently $\delta_j\ge1/2$.

It follows under $\mathsf K$ that every actual target node is real and
simple, with the original signed product

$$
P_r'S_r=\left(\frac{\widehat H}{H}\right)^2
 [\partial_zC_t(\lambda_i)]^2
 \left(\sum_j\omega_{ij}\delta_j\right)
 \left(\sum_j\omega_{ij}\gamma_j\right)>0.
\tag{LC315}
$$

Both $H$ and $\widehat H$ are the nonzero real amplitudes of the
original interfaces. Their squared ratio is retained without an
assumed size bound. On $I$, the branches
$f_i(t)=\widehat\chi(t)-c-\lambda_i(t)$ have derivative at least $1/2$.
Thus the exact count, with both endpoints included, is

$$
N_J(\mathcal D)=\sum_{i=1}^q
 \mathbf1_{\{f_i(t_-)\le0\le f_i(t_+)\}}\le q.
\tag{LC316}
$$

No existence of all $q$ branch nodes is asserted. For $q=0$,
$J=\widehat H$ gives zero target nodes directly.

If a fixed $C_{\rm ker}$ were to certify $\mathsf K$ for the actual
kernels at $q\le C_0L$, $\nu\ge C_{\rm ker}L$, the transmission stage
would require only
$\nu\ge\max\{C_{\rm ker},65536(S+3C_0)\}L$.
The existence of that $C_{\rm ker}$ remains unproved.
For real parameters and $q\ge1$, the already known identity
$\sum_j\gamma_j=q\widehat\eta>0$ supplies a total residue, not
positivity of every residue. Retaining the simple-real-root and
complex-strip clauses of $\mathsf K$, hence $\delta_j>0$, put
$V_t=\partial_tR_{q,t}+\widehat\chi'\partial_zR_{q,t}$. A certificate
that every real-pole residue of $(U_{q,t}-gV_t)/R_{q,t}$ is nonnegative
for some $g>0$ would give $G/J'\ge g$ by (LC312).
This relative certificate too remains unpaid for growing degree.


## A local Euler response pays sign once branch geometry is available

Retain the same complete source and auxiliary functions of
(LC263), (LC276)--(LC280) and (LC284), with
$E=128(S+3C_0)L$, total selected multiplicity $r\le C_0L$,
$1\le q\le r$ and $\nu\ge\max\{256E,128q\}$. The exact core
recurrences remain
$p_0=1,w_0=0$ and
$p_j=(\widehat\chi-v\partial_t-\alpha_j)p_{j-1}$,
$w_j=(\widehat\chi-v\partial_t-\alpha_j)w_{j-1}
 +\widehat\eta p_{j-1}$.
This conditional analytical application reuses the exact Euler identity;
it does not assume the kernel residue condition in $\mathsf K$.
It instead requires a quantitative local branch certificate, whose
availability for growing degree is likewise unresolved.

Let $t_0$ be a real actual node with $|t_0-c|\le D/64$ and fix
$\delta>0$. Put

$$
h=\frac{\delta}{64(q+E\delta/D)}\le\frac D{64E}.
\tag{LC317}
$$

The additional certificate is that, throughout $[t_0,t_0+h]$,
$p_q=\prod_{k=1}^q f_k$ with real $C^1$ factors satisfying
$1/2\le f_k'\le3/2$, exactly one $f_j(t_0)=0$, and
$|f_k(t_0)|\ge\delta$ for $k\ne j$.
The segment lies within $|t-c|<D/32$. The certificate concerns
factor geometry, not $G$ or its sign, and is not asserted for every
actual node. For $q=1$ the other-factor condition is empty.

### Bound the endpoint independently of its sign

On nested complex discs with radii
$D/16-jD/(32q)$, $j=0,\ldots,q$, the complete jets give
$|\widehat\chi-\alpha_j|<2D$,
$|v|\le4D^2/\nu$, $|\widehat\eta|\le3/2$ and
$|\widehat\ell|+|\widehat s|\le E/D$.
Cauchy's estimate across a radius step $D/(32q)$ makes the recursive
operator norm at most $2D+128qD/\nu\le3D$. Induction yields

$$
\|p_q\|_{D/32}\le(3D)^q,\qquad
\|w_q\|_{D/32}\le\frac{3q}{2}(3D)^{q-1}.
\tag{LC318}
$$

The other $f_k$ retain their signs on the short segment, and their
product has magnitude at least
$\delta^{q-1}(1-3/(128q))^{q-1}\ge(125/128)\delta^{q-1}$.
Moreover $\widehat H(s)/\widehat H(t_0)\ge e^{-Eh/D}>1/2$.
Direct differentiation gives

$$
J'(s)=\widehat H(s)\prod_{k\ne j}f_k(s)
 \left[f_j'(s)+f_j(s)
  \left(\widehat\ell(s)+\sum_{k\ne j}\frac{f_k'(s)}{f_k(s)}\right)\right].
\tag{LC319}
$$

Here $0\le f_j(s)\le3h/2$,
$\sum_{k\ne j}|f_k'/f_k|\le3q/\delta$ and the second bracket term
has magnitude at most $3/32$. The bracket is at least $13/32$.
Thus $J'(s)$ has the sign of $J'(t_0)$ on the whole segment, with

$$
\begin{gathered}
|J'(s)|>d:=\frac18|\widehat H(t_0)|\delta^{q-1},\qquad
|J'(t_0)|\ge\frac12|\widehat H(t_0)|\delta^{q-1},\\
|G(t_0+h)|\le M:=2|\widehat H(t_0)|(3D)^{q-1}(3E+3q/2),\\
M/d\le B:=16(3E+3q/2)(3D/\delta)^{q-1}.
\end{gathered}
\tag{LC320}
$$

The endpoint estimate uses (LC318),
$G=\widehat H(\widehat s p_q+w_q)$ and
$|\widehat H(t_0+h)|<2|\widehat H(t_0)|$.
The common nonzero amplitude cancels in $M/d$; no absolute amplitude
floor or endpoint sign has been assumed.

### Keep and suppress the homogeneous contribution

Apply the original exact identity $J'=G-(t/n)G'$ from (LC280).
Integrating the derivative of $G(s)s^{-n}$ over only the short segment
gives

$$
\begin{gathered}
G(t_0)=\beta G(t_0+h)+nt_0^n
 \int_{t_0}^{t_0+h}J'(s)s^{-n-1}\,ds,\\
\beta=\left(\frac{t_0}{t_0+h}\right)^n
 \le e^{-nh/(2c)},\qquad
nt_0^n\int_{t_0}^{t_0+h}s^{-n-1}\,ds=1-\beta.
\end{gathered}
\tag{LC321}
$$

The actual endpoint term is retained. If
$nh/(2c)>\log[4(1+B)]$, then
$\operatorname{sgn}(J'(t_0))G(t_0)>3d/4$ and the original coupled
node margin is

$$
P_r'(t_0)S_r(t_0)>\frac3{64}
 \left(\frac{\widehat H(t_0)}{H(t_0)}\right)^2\delta^{2q-2}
 >\frac1{32}\left(\frac{\widehat H(t_0)}{H(t_0)}\right)^2
 \delta^{2q-2}>0.
\tag{LC322}
$$

The endpoint bound is essential: adding a homogeneous term proportional
to $t^n$ leaves the Euler identity unchanged and need not preserve sign.

### A fixed linear budget pays every larger degree parameter

Suppose the geometric certificate is available with
$\delta=D/(K\sqrt{\nu q})$ for a fixed $K\ge1$.
Write $E=C_EL$, where $C_E=128(S+3C_0)$, and define fixed constants

$$
\begin{aligned}
a&=KC_0^{3/2},& b&=\max\{1,3K\sqrt{C_0}\},\\
P&=\max\{1,48C_E+24C_0\},&
A&=\log(8P)+1+C_0(1+\log b),\qquad U=a+C_E,\\
C_*&=\max\{1,256C_E,128C_0,(1024AU)^4\}.
\end{aligned}
\tag{LC323}
$$

For every $\nu\ge C_*L$, put $\Lambda=\nu/L\ge C_*$.
The exponent and endpoint bound obey

$$
\begin{gathered}
X:=\frac{nh}{2c}
 =\frac{\nu T}{128\rho(Kq\sqrt{\nu q}+E)}
 \ge\frac{\sqrt\Lambda\,T}{16UL}
 \ge\frac{\sqrt\Lambda\,L^2}{192U},\\
B\le PL(bL\sqrt\Lambda)^{C_0L},\qquad
\log[4(1+B)]\le AL(1+\log L+\log\Lambda)
 \le AL^2(1+\log\Lambda).
\end{gathered}
\tag{LC324}
$$

Indeed $q\sqrt{\nu q}\le C_0^{3/2}L^2\sqrt\Lambda$,
$\rho\le1/8$, $L>3$ and
$T=e^L-2\ge e^L/2\ge L^3/12$. Also
$1+\log\Lambda\le4\Lambda^{1/4}$ for $\Lambda\ge1$.
The choice (LC323) ensures
$\sqrt\Lambda/(192U)\ge(1024/192)A\Lambda^{1/4}
 >4A\Lambda^{1/4}$, so $X>\log[4(1+B)]$.
Both initial thresholds are paid. This holds for every larger $\nu$,
uniformly for $T\ge32$ and all $0<\rho\le1/8$.

This gives a conditional sign route at the stated central real nodes
if growing-core branch geometry and the quantitative gap are supplied.
It does not certify reality, a gap at every node, or target-boundary
crossings. Reapplying it to $q\le3$ is reuse: (LC293)--(LC303) already
give stronger results on that paid range. Likewise (LC218) and (LC245)
remain suppliers at their larger or adaptive budgets.

The complete-kernel certificate $\mathsf K$ and this quantitative
geometric certificate are two different unpaid routes. The exact
dual-kernel reduction, common-weight transmission and Euler endpoint
estimate do not discharge either certificate at growing degree.
No local all-critical premise has been removed, no FIB ATOM bridge to
these complete signed responses has been established, and RH and

## Wider analytic room pays the original response at every target node

Retain the complete source and all local critical-zero and full-removal
premises of (LC263), the regrouping (LC284), total selected multiplicity
$r\le C_0L$, and core degree $q\le r$. Every far selected factor and
possibly nonreal infinite exterior zero remains in $\widehat A$.
The dual kernels and coupled responses are those of (LC305)--(LC308).
This analytical application reuses the common-weight and Euler interfaces;
its extra value-kernel geometry is a stated hypothesis, not a conclusion
about the actual source. No Lean or originality certification is supplied.

For $q\ge1$, use $E=C_EL=128(S+3C_0)L$ and
$\nu\ge\max\{512E,256q\}$. Retain the closed target
$\mathcal D=\{|t-c|\le D/16\}$ and its real diameter $I$, and enlarge
only the real certificate interval to
$I^+=[c-D/16,c+D/12]$. For a fixed $K\ge1$, put
$\delta=D/(K\sqrt{\nu q})$.
Assume the following quantitative value-kernel certificate:

* on $I^+$, $R_{q,t}$ has simple ordered real roots $\beta_j(t)$ with
  $|\beta_j'(t)|\le1/4$;
* its mesh is at least $\delta$ throughout $I^+$ when $q\ge2$;
* for every $t\in\mathcal D$ and every root $\beta$ of $R_{q,t}$,
  $|\Im\beta|\le|\Im t|/4$.

For $q=1$, the mesh condition is empty. No individual response residue
$\gamma_j>0$ is assumed. This certificate requires quantitative value
geometry on a wider interval than $\mathsf K$; neither certificate is
asserted to follow from the already known jets.

The paid bound $|\widehat\ell|+|\widehat s|\le E/D$ on $D/8$
and Cauchy radii $D/40$ and $D/24$ give

$$
\begin{aligned}
|\widehat\eta-1|&\le160E/\nu\le5/16
 &&(|t-c|\le D/10),\\
|\widehat\chi'-1|&\le100E/\nu<1/4
 &&(|t-c|\le D/12).
\end{aligned}
\tag{LC325}
$$

On $D/10$, $|\widehat\chi-\alpha_j|<2D$ and
$|\widehat\eta|<3/2$. Nested radii $D/10-jD/(64q)$ end at
$27D/320>D/12$. The exact recurrence norm is now
$2D+256qD/\nu\le3D$, so (LC318) holds on $D/12$.
Mesh preservation and the common speed weights (LC310) give real factors
$f_i=\widehat\chi-c-\lambda_i$ with $1/2<f_i'<3/2$ on $I^+$.
At each actual real $t_0\in I$, one factor vanishes and the others
have magnitude at least $\delta$. In (LC317),
$h\le D/(64E)<D/48=D/12-D/16$, using $E>384$.
Thus $[t_0,t_0+h]\subset I^+$ even at either target endpoint.

Apply (LC319)--(LC322) with this larger endpoint disc. The common
nonzero $\widehat H$ amplitude and its actual homogeneous endpoint
term are retained; $M/d\le B$ is unchanged. Reusing $a,b,P,A,U$
and the uniform budget argument of (LC323)--(LC324), only the initial
thresholds increase:

$$
\begin{gathered}
C_*^+=\max\{1,512C_E,256C_0,(1024AU)^4\},\qquad
\nu\ge C_*^+L,\\
P_r'(t_0)S_r(t_0)>\frac1{32}
 \left(\frac{\widehat H(t_0)}{H(t_0)}\right)^2
 \delta^{2q-2}>0
 \quad\text{at every actual real }t_0\in I.
\end{gathered}
\tag{LC326}
$$

This covers every larger $\nu$, uniformly for $T\ge32$ and
$0<\rho\le1/8$. Both original amplitudes survive the return to $P_r'S_r$.

The assumed complex strip and (LC325) exclude every nonreal target
node by (LC314). The real branches are strictly increasing, so all
actual nodes on the closed target are simple, at most $q$, and have
exactly the inclusive endpoint count (LC316). The case $q=0$ is again
$J=\widehat H\ne0$.
Thus quantitative wider value geometry would suffice for the entire
conditional local target without a separate positive-residue hypothesis
on $U_{q,t}$. This does not assert positivity of every $\gamma_j$ at every
real parameter. The wider geometry, its growth-degree uniformity, and
removal of the local all-critical premise remain unproved. The argument
supplies no actual growing-core certificate, FIB ATOM bridge, RH proof,
or strict Robin conclusion for every integer $H>5040$.

## A restricted growing-core certificate from the complete matrix pair

Retain the original source, the local critical-zero and complete-removal
premises of (LC263), and the full regrouping (LC284). In particular, every
source zero in the closed radius-$4\rho$ disc about $1/2+iT$ is assumed
critical and fully removed; no condition is imposed on exterior zeros.
Form the full selected factor $Q$ with every such multiplicity first,
then write $Q=Q_{\rm core}Q_{\rm far}$ as in (LC284).
Use the complete $\widehat A=F/Q_{\rm core}$, both nonzero amplitudes
$H,\widehat H$, and the exact kernels (LC305)--(LC308). Write
$E=C_EL$, where $C_E=128(S+3C_0)$, and retain $r\le C_0L$, $q\le r$,
$T\ge32$, $0<\rho\le1/8$, $c=T^2$, $D=T\rho$, and
$\nu=n\rho^2/T^2$ for a positive integer $n$.

The following is a repo-derived conditional analytical application, with
no Lean or originality certification. The Appell recurrence, multiplication
matrix, determinant differentiation, Hermite comparison and Riesz
perturbation argument are generic tools, not new general theorems.
For the Appell recurrence, Srivastava, Jabee and Shadab,
[*Differential equation and recurrence relations of the Sheffer-Appell
polynomial sequence: A matrix approach*, arXiv:1903.09620v1](https://arxiv.org/html/1903.09620v1),
Theorem 4, equation (3.23), applies with $h(u)=u$ and
$l(u)=M_t(u)^{-1/2}$ as a normalized local germ. Its generating factor
$[l(h^{-1}(u))l(u)]^{-1}$ is then exactly $M_t(u)$.
Finite nilpotent matrix encodings of Appell families are classical; see
Aceto, Malonek and Tomaz, [*A unified matrix approach to the representation
of Appell polynomials*, arXiv:1406.1444v1](https://arxiv.org/html/1406.1444v1),
section 3, Theorem 1, for the transfer-matrix construction. That theorem
does not supply the complete-source spectral estimates below.
The shared-weight and polarization transmission (LC309)--(LC316) is
reused without another proof.

### Quantitative range

Put $\delta=E/\nu$ and $\varepsilon=D/c=\rho/T\le1/256$.
For $q\ge1$, the sufficient conditions are

$$
\nu\ge2^{24}(E+q),\qquad
\Theta_q:=(\delta+\varepsilon)\frac{q^{3/2}}{\sqrt\nu}
\le2^{-19}.
\tag{LC327}
$$

Under these conditions the actual $R_{q,t}$ has simple real roots for
real $t\in I$, and its roots have compatible holomorphic labels on the
whole closed $\mathcal D=\{|t-c|\le D/16\}$. Every label obeys
$|\beta_j'|<1/4$ and $|\Im\beta_j(t)|\le|\Im t|/4$.
For real $t\in I$, every actual response residue is greater than $3/4$.
These conclusions are derived from the complete jets, rather than added
as a kernel certificate. The local critical-zero premise is retained.

### Preserve the value and response in one finite matrix

Define the local EGF logarithmic coefficients by
$\log M_t(u)=\sum_{m\ge2}\kappa_m(t)u^m/m!$.
They are ordinary logarithmic coefficients; no identification with
finite-free cumulants is used. Direct differentiation of (LC305) gives

$$
\partial_u\log M_t(u)
=\widehat\chi(\psi_t(u))-\widehat\chi(t),\qquad
b_t'(u)=\widehat\eta(\psi_t(u)),\qquad
\kappa_2=-\frac{t^2}{n}\widehat\chi'.
\tag{LC328}
$$

The paid jets imply
$|\widehat\chi'-1|\le68\delta$ and
$|\widehat\eta-1|\le64\delta$ on $\mathcal D$.
Thus there is a holomorphic choice
$\sigma=(t/\sqrt n)\sqrt{\widehat\chi'}$, positive on $I$, with
$D/(2\sqrt\nu)\le|\sigma|\le2D/\sqrt\nu$.

On $\mathbb C^q$ in its standard orthonormal basis, let
$Ye_j=\sqrt j\,e_{j-1}$, $Ye_0=0$. Then $Y^q=0$ and
$\|Y\|\le\sqrt q$. Define

$$
\begin{aligned}
\mathcal A_q
&=\sigma Y^*-
 \sum_{k=1}^{q-1}\frac{\kappa_{k+1}}{k!\sigma^k}Y^k
 =\sigma(Y^*+Y)+\mathcal E_q,\\
\mathcal B_q&=b_t'(Y/\sigma)
 =\widehat\eta\bigl(\psi_t(Y/\sigma)\bigr),\\
R_{q,t}(z)&=\det(zI-\mathcal A_q),\qquad
\frac{U_{q,t}(z)}{R_{q,t}(z)}
 =\operatorname{tr}\bigl[(zI-\mathcal A_q)^{-1}\mathcal B_q\bigr].
\end{aligned}
\tag{LC329}
$$

All analytic matrix functions here mean finite Taylor evaluation at a
nilpotent matrix. To check the first identity, the generating function
$e^{zu}M_t(u)$ gives
$zR_j=R_{j+1}-\sum_{k=1}^j\binom jk\kappa_{k+1}R_{j-k}$.
Multiplication by $z$ modulo $R_q$, in the basis
$R_j/(\sigma^j\sqrt{j!})$, has matrix $\mathcal A_q$.
For the second identity, vary the germ formally as $M_t e^{h b_t}$,
holding $\sigma$ fixed. The polynomial derivative is the actual $U_q$,
and the multiplication matrix becomes $\mathcal A_q-h\mathcal B_q$.
Jacobi's determinant formula gives the stated trace. This tangent
calculation preserves the original response; it does not change the
actual source or choose an Euler homogeneous term.

If $\Pi_j$ is a rank-one Riesz projection at a simple root, then

$$
\gamma_j=\operatorname{tr}(\Pi_j\mathcal B_q),\qquad
|\gamma_j-\widehat\eta|
\le\|\Pi_j\|\,\|\mathcal B_q-\widehat\eta I\|.
\tag{LC330}
$$

The trace norm of a rank-one operator equals its operator norm. No
factor $q$ is lost in this individual-residue estimate.

### Complete jets bound the finite matrices

The product rule and (LC276), with $E$ replacing $C_1L$, give

$$
\begin{aligned}
\frac{|\widehat\chi^{(j)}|}{j!}
 &\le5\delta16^jD^{1-j} &&(j\ge2),\\
\frac{|\widehat\eta^{(j)}|}{j!}
 &\le128\delta(32/D)^j &&(j\ge1).
\end{aligned}
\tag{LC331}
$$

For the first line the three product terms are at most
$\delta D^{1-j}(4\,16^j+4\,16^{j-1}+16^{j-2})$.
For the second they are at most
$\delta(16/D)^j[64(j+1)+4j+(j-1)/16]$,
which is bounded by the displayed right side.
Put $r_0=\sqrt{q/\nu}$ and $a=t/(n\sigma)$, and set

$$
\Delta=\psi_t(Y/\sigma)-tI
=-\frac{\sigma}{\widehat\chi'}Y(I+aY)^{-1},\qquad
r_0\le2^{-12},\quad
\|aY\|\le2\varepsilon r_0,\quad
\|\Delta\|\le2|\sigma|\sqrt q\le4Dr_0.
\tag{LC332}
$$

The exact value remainder and the resulting estimates are

$$
\begin{aligned}
\mathcal E_q
 &=-\sigma aY^2(I+aY)^{-1}
 -\sum_{j\ge2}\frac{\widehat\chi^{(j)}}{j!}\Delta^j,\\
\|\mathcal E_q\|
 &\le2^{15}|\sigma|(\delta+\varepsilon)q/\sqrt\nu,\\
\|\mathcal B_q-\widehat\eta I\|
 &\le2^{15}\delta r_0.
\end{aligned}
\tag{LC333}
$$

The sums terminate by nilpotence. The first value term costs at most
$3|\sigma|q/\sqrt n$. The rest costs at most
$5\delta D\sum_{j\ge2}(16\|\Delta\|/D)^j
\le20480\delta|\sigma|q/\sqrt\nu$.
The response estimate uses
$128\delta\sum_{j\ge1}(32\|\Delta\|/D)^j
\le2^{15}\delta r_0$.
All coefficients of the complete source up to the required order
remain in these finite evaluations.

For parameter differentiation, freeze $\sigma$ at the point being
evaluated. This keeps a fixed basis while the actual source parameter
changes. Differentiating (LC328) yields

$$
\begin{gathered}
\partial_t[\widehat\chi(\psi_t(u))-\widehat\chi(t)]
=\widehat\chi'(\psi_t(u))(1+tu/n)^{-2}-\widehat\chi'(t),\\
\|\dot{\mathcal A}^{\rm fr}_q\|
\le40960\delta r_0+10\varepsilon r_0
\le2^{16}(\delta+\varepsilon)r_0.
\end{gathered}
\tag{LC334}
$$

Indeed (LC331) bounds the first change of $\widehat\chi'$ by
$80\delta\sum_{j\ge1}(j+1)(16\|\Delta\|/D)^j
\le20480\delta r_0$; use
$\|(I+aY)^{-2}\|\le2$ and
$\|(I+aY)^{-2}-I\|\le4\|aY\|$.
No scalar evaluation outside the target is assumed: these are bounds
from the full jets at $t$ and finite nilpotent Taylor calculus.
They apply at closed-boundary parameters as well.

### Isolated spectrum pays every individual response

The real symmetric Jacobi matrix $Y+Y^*$ has the simple roots $h_j$
of probabilist Hermite $\mathrm{He}_q$ as eigenvalues. The standard
Hermite equation for $w=e^{-x^2/4}\mathrm{He}_q(x)$ is
$w''+(q+1/2-x^2/4)w=0$.
Integration between adjacent zeros and the Dirichlet Poincare inequality
give

$$
h_{j+1}-h_j\ge\frac\pi{\sqrt{q+1/2}}>\frac2{\sqrt q}.
\tag{LC335}
$$

For complex $t$, the matrix $\sigma(Y+Y^*)$ is still normal.
By (LC327) and (LC333),
$\|\mathcal E_q\|\le|\sigma|/(16\sqrt q)$.
The circles of radius $|\sigma|/(4\sqrt q)$ about $\sigma h_j$
are disjoint. On each circle the normal reference resolvent is bounded
by the reciprocal radius; the perturbation ratio is at most $1/4$.
The Neumann series, homotopy count and Riesz integral therefore give
one simple eigenvalue in each circle and

$$
\|\Pi_j\|\le4/3,
\qquad \operatorname{mesh}(R_{q,t})\ge\sigma/\sqrt q
\quad(t\in I,\ q\ge2).
\tag{LC336}
$$

The disjoint labels are holomorphic throughout $\mathcal D$ and a
neighborhood of its boundary. At real parameters each circle is
conjugation-invariant, so its unique root is real.
Using (LC330), (LC333) and the first condition of (LC327) gives

$$
|\gamma_j-\widehat\eta|\le2^{16}\delta r_0\le2^{-20},
\qquad |\widehat\eta-1|\le2^{-18},
\qquad \gamma_j>3/4\quad(t\in I).
\tag{LC337}
$$

For $q\ge2$, the frozen-basis eigenvalue derivative satisfies

$$
|\beta_j'|
=|\operatorname{tr}(\Pi_j\dot{\mathcal A}^{\rm fr}_q)|
\le2^{17}(\delta+\varepsilon)r_0
\le\frac1{4q}\le\frac18<\frac14.
\tag{LC338}
$$

For $q=1$, $R_{1,t}=z$, $U_{1,t}=\widehat\eta$, so
$\beta_1'=0$ and the same residue conclusion holds directly.
Integrating each label along the vertical segment from $\Re t$ to $t$
inside the closed disc gives
$|\Im\beta_j(t)|\le|\Im t|/4$.
This proves every clause of $\mathsf K$ in the restricted range (LC327).

There is also a relative signed certificate. Let
$V_{q,t}=\partial_tR_{q,t}+\widehat\chi'\partial_zR_{q,t}$ and
$\delta_j=\widehat\chi'-\beta_j'$. For real $t$,
$1/2<\delta_j<3/2$, so both $U_q/R_q$ and
$(U_q-V_q/2)/R_q$ have real simple poles and strictly positive residues.
They are strictly proper rational functions and have strictly negative
imaginary part on the upper half-plane. This is a statement about
the actual finite pair at fixed real $t$, not a Pick-closure assertion
for the infinite exterior or an iterative reciprocal gauge.

### A fixed linear budget covers an unbounded restricted degree range

Let

$$
A_*=1+C_E+C_0,\qquad C_{\rm part}=2^{30}A_*^3.
\tag{LC339}
$$

If $1\le q\le C_0L^{1/3}$ and $\nu\ge C_{\rm part}L$, then
$E+q\le(C_E+C_0)L$ pays the first condition of (LC327), and

$$
\Theta_q\le C_0^{3/2}
\left(\frac{C_E}{C_{\rm part}^{3/2}}
+\frac1{256\sqrt{C_{\rm part}}}\right)
\le2^{-45}+2^{-23}<2^{-19}.
\tag{LC340}
$$

Both inequalities improve with every larger $\nu$. The constants are
fixed in $T,\rho,n$, depending only on the supplied source constants
and $C_0$. The original total selected multiplicity may still grow
to $C_0L$; all its far factors remain in $\widehat A$.

Apply (LC310)--(LC316) to these now-certified actual kernels. At every
actual target node, the same nonnegative row weights, with
$\sum_j\omega_{ij}=1$, give the exact original amplitudes

$$
P_r'=\frac{\widehat H}{H}\partial_zC_t(\lambda_i)
 \sum_j\omega_{ij}\delta_j,\qquad
S_r=\frac{\widehat H}{H}\partial_zC_t(\lambda_i)
 \sum_j\omega_{ij}\gamma_j.
$$

For the ratio, use
$\widetilde\omega_{ij}=\omega_{ij}\delta_j/
\sum_k\omega_{ik}\delta_k$ from (LC312).
Since $\delta_j>1/2$, $\delta_j<3/2$ and $\gamma_j>3/4$,
the complete original quantities satisfy

$$
\frac{G}{J'}>\frac12,\qquad
P_r'S_r>\frac38
 \left(\frac{\widehat H}{H}\right)^2
 [\partial_z C_t(\lambda_i)]^2>0,
\qquad
N_J(\mathcal D)=\sum_{i=1}^q
 \mathbf1_{\{f_i(t_-)\le0\le f_i(t_+)\}}\le q.
\tag{LC341}
$$

Every target node is real and simple, including either endpoint;
no existence of all $q$ nodes is asserted. Both original amplitudes
are retained without a size assumption. For $q=0$, the unchanged
identity $J=\widehat H\ne0$ gives no target nodes.
The fixed source constants have not been numerically instantiated.

This restricted unbounded-degree application uses the already-paid
fixed-degree results without recertifying $q\le3$. It does not meet
the full $q\le C_0L$ target: at $q\asymp C_0L$ and $\nu=C_*L$,
the source part of $\Theta_q$ has order
$C_EC_0^{3/2}L/C_*^{3/2}$. No fixed $C_*$ makes this absolute-norm
perturbation condition small for every $L$. The loss comes from
comparison with the microscopic Hermite gap, not a counterexample
to the actual kernels. At full growth the missing step is simple real
spectrum with sufficiently bounded individual projections for the
complete matrix. The local all-critical premise, that full-growth
estimate and a FIB ATOM bridge remain unresolved.

## Matching two complete logarithmic coefficients enlarges the real range

Retain the complete source, local all-critical selection and removal,
all multiplicities, $Q=Q_{\rm core}Q_{\rm far}$, and
$\widehat A=F/Q_{\rm core}=AQ_{\rm far}$ from (LC263), (LC284)
and (LC304). All distant selected factors and every possibly nonreal
infinite exterior zero remain in $\widehat A$. Keep the nonzero original
amplitudes $H,\widehat H$, $r\le C_0L$, $q\le r$, $T\ge32$,
$0<\rho\le1/8$, $L=\log(T+2)$, $c=T^2$, $D=T\rho$,
$\nu=n\rho^2/T^2$, and $E=C_EL$, $C_E=128(S+3C_0)$.

This is a conditional analytical application, without Lean or originality
certification. The complete Appell representation (LC328)--(LC330),
classical Laguerre finite series, recurrences and differential equation,
Riesz perturbation argument and common-weight source transmission are
reused. The finite Laguerre series is already cited in (LC1) and (LC199),
the derivative in (LC6), and the recurrence and spacing proof in
(LC210). The Gaussian/Hermite limit is also reused. These suppliers are
[DLMF 18.5.12](https://dlmf.nist.gov/18.5.E12),
[18.9.13--14](https://dlmf.nist.gov/18.9#E13),
[18.9.23](https://dlmf.nist.gov/18.9.E23), and
[Table 18.8.1](https://dlmf.nist.gov/18.8#T1).
The additional estimate transports the actual complete value and response
into one Laguerre frame; it does not substitute the reference source for
$\widehat A$.

### Match the actual quadratic and cubic logarithmic coefficients

Suppress hats only on $\chi,\eta$ in this section. At a parameter
$t\in\mathcal D=\{|t-c|\le D/16\}$ put

$$
\sigma^2=v\chi',\quad v=t^2/n,\quad \tau=t/n,\quad
\delta=E/\nu,\quad\varepsilon=D/c,\quad
h=\frac{\kappa_3}{2\sigma^2}
 =\tau+\frac{v\chi''}{2\chi'},\quad
\mu=h/\sigma,\quad\vartheta=h-\tau.
\tag{LC342}
$$

Use the previous holomorphic choice of $\sigma$, positive on the real
interval $I=[c-D/16,c+D/16]$. For $h\ne0$ set $N=\mu^{-2}$ and
$M_L(u)=e^{-Nhu}(1+hu)^N$ as a germ at zero. Its logarithmic derivative
and first two nonzero logarithmic coefficients are

$$
f_L(u)=-\frac{\sigma^2u}{1+hu},\qquad
\kappa_2^L=-\sigma^2,\qquad\kappa_3^L=2h\sigma^2.
\tag{LC343}
$$

They match the actual $M_t$ exactly. At $h=0$ use
$M_L=e^{-\sigma^2u^2/2}$; every finite formula below has this regular
Gaussian limit. No integer condition on $N$ is imposed.

### Transport the reference connection into the actual Appell frame

For $h\ne0$, define
$\mathscr P_j(z)=j!h^jL_j^{(N-q)}(N-z/h)$.
The classical recurrence gives

$$
z\mathscr P_j=\mathscr P_{j+1}+h(q-1-2j)\mathscr P_j
 +j[\sigma^2-(q-j)h^2]\mathscr P_{j-1}.
\tag{LC344}
$$

This recurrence also defines the polynomials at $h=0$. Its degree-$q$
member is the reference Appell polynomial $R_q^L$ generated by
$e^{zu}M_L(u)$. The lower $\mathscr P_j$ use the fixed parameter $N-q$;
they are not the lower reference Appell polynomials $R_j^L$.
Set

$$
a_j=1-(q-j)\mu^2,\qquad
n_j=\sigma^j\sqrt{j!\prod_{k=1}^j a_k},\qquad
\frac{\mathscr P_j}{n_j}
 =\sum_{k=0}^{q-1}\mathsf T_{kj}
       \frac{R_k^L}{\sigma^k\sqrt{k!}}\quad(0\le j<q).
\tag{LC345}
$$

The square roots take their positive values at real parameters.
When $q|\mu|^2\le1/16$, they have holomorphic choices. The triangular
connection $\mathsf T$ is invertible, with diagonal
$\prod_{k=1}^j a_k^{-1/2}$.
Apply this same connection to the **actual** Appell sequence:

$$
\mathscr Q_j
 =\sum_{k=0}^{q-1}\mathsf T_{kj}
     \frac{R_{k,t}}{\sigma^k\sqrt{k!}}
 =\left(\frac{M_t}{M_L}\right)(\partial_z)
      \frac{\mathscr P_j}{n_j}.
\tag{LC346}
$$

Thus the actual basis is $\mathscr Q_j$, rather than the literal
reference polynomials $\mathscr P_j/n_j$. All germ evaluations on
polynomials or nilpotent matrices are finite Taylor evaluations.
With $D_0=Y/\sigma$ and $f_t(u)=\chi(\psi_t(u))-\chi(t)$, the supplied
Appell formula gives $\mathcal A_M-\mathcal A_L=-(f_t-f_L)(D_0)$.
The same similarity consequently preserves the complete pair:

$$
\begin{aligned}
\mathsf D&=\mathsf T^{-1}D_0\mathsf T
 =\sigma^{-1}W(I-\mu W)^{-1},
 &We_j&=\frac{\sqrt j}{\sqrt{a_j}}e_{j-1},\\
\widetilde A&=\mathsf T^{-1}\mathcal A_M\mathsf T
 =J-(f_t-f_L)(\mathsf D),
 &J_{jj}&=h(q-1-2j),\\
\widetilde B&=\mathsf T^{-1}\mathcal B_M\mathsf T
 =\eta\bigl(\psi_t(\mathsf D)\bigr),
 &J_{j,j+1}&=J_{j+1,j}=\sigma\sqrt{(j+1)a_{j+1}},\\
R_{q,t}(z)&=\det(zI-\widetilde A),
 &\frac{U_{q,t}(z)}{R_{q,t}(z)}
 &=\operatorname{tr}[(zI-\widetilde A)^{-1}\widetilde B].
\end{aligned}
\tag{LC347}
$$

Here $0\le j<q$ for the diagonal and $0\le j<q-1$ for the
superdiagonal. The derivative formula follows from
$\mathscr P_j'=\sum_{k<j}(j!/k!)h^{j-1-k}\mathscr P_k$ and (LC345).
At $h=0$, $\mathsf T=I$ and $\mathsf D=Y/\sigma$.
For real negative $h$, the Laguerre roots are reflected; the symmetric
matrix still has positive off-diagonals. This simultaneous transport
avoids introducing $\|\mathsf T\|\|\mathsf T^{-1}\|$ into the response
bound. It asserts bounds in the transported coordinates.

### The matched complete remainder has no independent binomial cost

Assume $q\ge4$ and

$$
\nu\ge2^{32}(E+q),\qquad 2^{40}\frac{Eq^2}{\nu^2}\le1.
\tag{LC348}
$$

Put $r_0=\sqrt{q/\nu}$. The first condition gives
$\delta\le2^{-32}$, $r_0\le2^{-16}$ and
$\delta+\varepsilon<2^{-7}$.
The complete jets (LC331) and (LC342) give
$|\vartheta|/|\sigma|\le8800\delta/\sqrt\nu$ and
$|\tau|/|\sigma|\le\sqrt2\varepsilon/\sqrt\nu$. Therefore

$$
|\mu|\le2^{14}(\delta+\varepsilon)/\sqrt\nu,\quad
q|\mu|^2<2^{-18},\quad
\|\sigma\mathsf D\|<2\sqrt q,\quad
\|\Delta\|<12Dr_0,
\quad \Delta=-v\mathsf D(I+\tau\mathsf D)^{-1}.
\tag{LC349}
$$

Indeed $\|W\|\le4\sqrt{q/15}$ and
$\|\mu W\|\le1/\sqrt{15}$ give
$\|\sigma\mathsf D\|\le4\sqrt q/(\sqrt{15}-1)<2\sqrt q$.
Also $\|\tau\mathsf D\|\le3\varepsilon r_0<1/4$,
$\|h\mathsf D\|\le1/2$ and
$\|\Delta\|\le(32/3)Dr_0$.
These statements also hold at complex parameters.
Taylor expansion of the actual complete $\chi$ gives the exact
cancellation

$$
(f_t-f_L)(\mathsf D)
 =\sigma^2\vartheta^2\mathsf D^3
   (I+\tau\mathsf D)^{-2}(I+h\mathsf D)^{-1}
 +\sum_{j\ge3}\frac{\chi^{(j)}}{j!}\Delta^j.
\tag{LC350}
$$

The commuting denominators verify it directly. Its first term is at
most $32\cdot8800^2|\sigma|\delta^2q^{3/2}/\nu$, which is less than
$|\sigma|Eq^{3/2}/\nu^2$ because
$32\cdot8800^2\,2^{-32}<1$. For the remaining complete tail,
$192r_0<1/2$ and (LC331) give

$$
\left\|\sum_{j\ge3}\frac{\chi^{(j)}}{j!}\Delta^j\right\|
 \le5\delta D\frac{(192r_0)^3}{1-192r_0}
 \le20\cdot192^3|\sigma|\frac{Eq^{3/2}}{\nu^2}.
$$

No actual coefficient has been discarded. In particular,

$$
\|\widetilde A-J\|
 \le2^{36}|\sigma|\frac{Eq^{3/2}}{\nu^2},\qquad
\|\widetilde B-\eta I\|
 \le2^{18}\delta r_0.
\tag{LC351}
$$

The response bound is
$128\delta(384r_0)/(1-384r_0)\le98304\delta r_0$.
Both estimates hold on the closed complex parameter disc.
The value estimate has no separate $\varepsilon$ term: its pure
binomial contribution is part of the exact reference, and the mixed
terms cancel in (LC350).

### Freeze the complete coordinate change for eigenvalue speed

At an evaluation point $t_0$, freeze both the normalization $\sigma_0$
and the connection $\mathsf T_0$. Differentiating
$\mathsf T_0^{-1}\mathcal A_M(t;\sigma_0)\mathsf T_0$
uses a constant $\mathsf D$ and gives

$$
\dot{\widetilde A}^{\rm fr}=-\partial_t f_t(\mathsf D),\qquad
\partial_t f_t(\mathsf D)
 =\chi'(tI+\Delta)(I+\tau\mathsf D)^{-2}-\chi'(t)I,
\qquad
\|\dot{\widetilde A}^{\rm fr}\|
 <2^{20}(\delta+\varepsilon)r_0.
\tag{LC352}
$$

For $x=16\|\Delta\|/D\le192r_0<1/4$, (LC331) bounds the first
change by $80\delta\sum_{j\ge1}(j+1)x^j\le61440\delta r_0$.
The inverse square has norm at most $2$, and its change from the
identity costs at most $4\|\tau\mathsf D\|$. The combined cost is
$122880\delta r_0+18\varepsilon r_0$.
Freezing these normalizations does not freeze the underlying actual
Appell family. Letting the complete coordinate change vary would add
a commutator $[\widetilde A,K]$. For a simple-root projection $\Pi_j$,
$\operatorname{tr}(\Pi_j[\widetilde A,K])=0$. Thus (LC352) gives the
exact eigenvalue speed, while its norm bound is not a bound on the
full moving-coordinate derivative.

### Real Laguerre spacing pays every individual response

For real $t$ and $h\ne0$, $J$ is self-adjoint and $N\ge16q$.
The removal of the first derivative from the classical Laguerre equation
with parameter $N-q$ gives

$$
w''+V(x)w=0,\qquad
V=-\frac14+\frac{N+q+1}{2x}
 -\frac{(N-q)^2-1}{4x^2},\qquad
V_{\max}=\frac{Nq+(N+q+1)/2}{(N-q)^2-1}\le\frac{2q}{N}.
\tag{LC353}
$$

The existing Dirichlet spacing argument therefore gives
$\Delta x\ge\pi/\sqrt{V_{\max}}$. In the reflected or unreversed
coordinate $z=h(N-x)$,
$\operatorname{gap}(J)\ge\pi\sigma/\sqrt{2q}>2\sigma/\sqrt q$.
Continuity of the real symmetric matrix gives the same bound at $h=0$.
Condition (LC348) and (LC351) put the actual perturbation below
$\sigma/(16\sqrt q)$. The reused Riesz argument on circles of radius
$\sigma/(4\sqrt q)$ gives one simple real root per circle and, in the
transported coordinates,

$$
\|\Pi_j\|\le4/3,\quad
|\gamma_j-\eta|\le\frac43\,2^{18}\delta r_0
 \le\frac43\,2^{-30},\quad
|\eta-1|\le2^{-26},\quad
\gamma_j>3/4,\quad
|\beta_j'|\le\frac43\,2^{20}(\delta+\varepsilon)r_0<1/6<1/4.
\tag{LC354}
$$

These are conclusions for real parameters, including both endpoints.
Simplicity supplies local analytic labels around each real parameter;
it does not supply labels on the entire complex disc.

### A fixed linear budget covers the square-root real degree range

Let $A_*=1+C_E+C_0$ and $C_{\rm real}=2^{48}A_*^3$. Then

$$
4\le q\le C_0\sqrt L,\qquad\nu\ge C_{\rm real}L
\tag{LC355}
$$

implies (LC348): $E+q\le(C_E+C_0)L$ and
$2^{40}Eq^2/\nu^2\le2^{-56}C_EC_0^2/A_*^6<1$.
Both improve for every larger $\nu$, uniformly in all allowed $T,\rho$.
The existing small-degree conclusions are reused.

Use the already-paid real common-weight transmission (LC310)--(LC312).
For every actual real node, put $d_j=\chi'-\beta_j'$, so
$1/2<d_j<3/2$. The same nonnegative weights of sum one give
$P_r'=(\widehat H/H)\partial_zC_t(\lambda_i)\sum_j\omega_{ij}d_j$
and $S_r=(\widehat H/H)\partial_zC_t(\lambda_i)\sum_j\omega_{ij}\gamma_j$.
Consequently, the product and ratio inequalities hold at every actual
real node in the closed interval, and the interval count is

$$
P_r'S_r>\frac38\left(\frac{\widehat H}{H}\right)^2
 [\partial_zC_t(\lambda_i)]^2>0,\qquad
\frac{G}{J'}>\frac12,\qquad
N_J(I)=\sum_{i=1}^q
 \mathbf1_{\{f_i(t_-)\le0\le f_i(t_+)\}}\le q.
\tag{LC356}
$$

Here $f_i=\chi-c-\lambda_i$ and
$f_i'=\sum_j\omega_{ij}d_j>1/2$. This count includes the two real
endpoints and does not assert existence of all $q$ nodes. Both original
amplitudes remain, without any amplitude-size premise.

The analytical increment is the real-parameter range (LC355), rather
than a new general Laguerre theorem. At $q=C_0L$, $\nu=CL$, the
sufficient perturbation budget still contains
$Eq^2/\nu^2=C_EC_0^2L/C^2$; this argument does not pay full growth.
For complex parameters $J$ is complex symmetric and need not be normal.
The complex norm bounds above do not provide uniformly bounded
projections, whole-disc root labels, a strip bound or exclusion of
nonreal actual nodes. In particular, $N_J(I)$ is not a zero count in
$\mathcal D$. The local all-critical premise, actual source constants,
full-growth certificate and the bridge to an unconditional global
statement remain unpaid.

## A complete derivative chain pays the full growing core

Retain the original source, local all-critical selection and complete
removal, all multiplicities, $Q=Q_{\rm core}Q_{\rm far}$, and
$\widehat A=F/Q_{\rm core}=AQ_{\rm far}$ from (LC263), (LC284)
and (LC304). Every far selected factor and every possibly nonreal
infinite exterior zero remains in $\widehat A$. Keep both original
nonzero amplitudes $H,\widehat H$, $T\ge32$, $0<\rho\le1/8$,
$L=\log(T+2)$, $c=T^2$, $D=T\rho$, $r\le C_0L$, $q\le r$,
$\nu=n\rho^2/T^2$, $E=C_EL$ and $C_E=128(S+3C_0)$.
Use exactly the actual kernels and responses in (LC305)--(LC308),
and the holomorphic $\sigma^2=v\chi'$ from (LC342).
Suppress hats only on $\chi,\eta$ in this section.

This is a conditional repository-derived analytical application,
without Lean or originality certification. The complete Appell matrix
and differential equation, Hermite real-root starting point,
holomorphic root continuation, coefficient majorants and finite-free
transmission are reused. The derivative-chain estimate below is
applied to the complete source, including both distinct actual
tangents. It does not estimate the condition numbers of the complex
Laguerre Jacobi matrix.

### Bound the actual finite derivative chain at its own root

For a germ $\Phi(u)=\sum_m\phi_mu^m$, let
$\|\Phi\|_a^\#=\sum_m|\phi_m|a^m$.
At a fixed parameter put $P(z)=M(\partial_z)z^q$,
$M(0)=1$, $M'(0)=0$, and

$$
f(u)=M'(u)/M(u)=-\sigma^2u+g(u),\quad g(u)=O(u^2),\quad
a=8\sqrt q/|\sigma|,\quad
e=\frac{\|g\|_a^\#}{|\sigma|^2a}\le\frac1{16}.
\tag{LC357}
$$

The Appell differential equation is
$(z+f(\partial_z))P'=qP$.
For a published form, Srivastava, Jabee and Shadab,
[*Differential equation and recurrence relations of the Sheffer-Appell
polynomial sequence: A matrix approach*, arXiv:1903.09620v1](https://arxiv.org/html/1903.09620v1),
Theorem 1, equation (2.11), give this specialization with
their $h(u)=u$ and $l(u)=M(u)^{-1/2}$; their Theorem 4,
equation (3.23), gives the corresponding recurrence.
The same equation follows from the existing coefficient recurrence
before (LC330). These general identities are reused.

First use the complete matrix (LC329) only for coarse root location:
$A=\sigma(Y+Y^*)-g(Y/\sigma)$, with
$\|Y/\sigma\|\le a/8$. Since $g$ starts at degree two,
$\|g(Y/\sigma)\|\le\|g\|_a^\#/64$. Every root $\beta$ has

$$
|\beta|\le\|A\|\le(2+e/8)|\sigma|\sqrt q
 <3|\sigma|\sqrt q.
\tag{LC358}
$$

Write the reused differential equation as
$\sigma^2P''-zP'+qP=g(\partial_z)P'$.
Its $k$th derivative at an actual root is

$$
\sigma^2P^{(k+2)}(\beta)
=\beta P^{(k+1)}(\beta)-(q-k)P^{(k)}(\beta)
 +\sum_{m\ge2}g_mP^{(k+m+1)}(\beta).
\tag{LC359}
$$

Set $d_k=P^{(k)}(\beta)/a^k$ for $0\le k\le q$,
and $D_* =\max_k|d_k|$. Monicity gives $d_q\ne0$ and
$D_*>0$, while $d_0=0$. For $0\le k\le q-2$, derivatives of
order greater than $q$ vanish, and (LC358)--(LC359) give

$$
|d_{k+2}|
\le\left(\frac38+\frac1{64}+e\right)D_*
\le\frac{29}{64}D_*<D_*.
\tag{LC360}
$$

Thus the maximum occurs only at $k=1$, also when $q=1$.
In particular every actual root is simple, and

$$
\left|\frac{P^{(m)}(\beta)}{P'(\beta)}\right|
\le a^{m-1}\quad(1\le m\le q),\qquad
\left|\frac{\Phi(\partial_z)P(\beta)}{P'(\beta)}\right|
\le\sum_{m=1}^q|\phi_m|a^{m-1}.
\tag{LC361}
$$

The constant coefficient vanishes at the root. Taylor expansion gives,
for $0<|w|\le1/a$,
$|P(\beta+w)/(P'(\beta)w)-1|\le\exp(1)-2<1$.
No other root is in that closed disc, so distinct roots are more
than $1/a$ apart. Neither this chain nor its coarse location uses
bounded individual spectral projections.

### The complete source pays the chain at a linear budget

Now use the actual $P=R_{q,t}$ and
$g_t=f_t+\sigma^2u$ for every $t\in\mathcal D$.
Assume only the sufficient budget

$$
\nu\ge2^{32}(E+q),\qquad
\delta=E/\nu\le2^{-32},\quad
r_0=\sqrt{q/\nu}\le2^{-16},\quad
\varepsilon=D/c\le2^{-8}.
\tag{LC362}
$$

The inherited complete complex jets (LC313), (LC331) and (LC342)
give $|\chi'-1|\le68\delta$, $|\eta-1|\le64\delta$,
$D/(2\sqrt\nu)\le|\sigma|\le2D/\sqrt\nu$,
$|\tau|/|\sigma|\le2\varepsilon/\sqrt\nu$ and
$|v|\le2|\sigma|^2$, with $\tau=t/n$.
Define the actual scalar displacement
$\Delta(u)=-vu/(1+\tau u)$ and put

$$
A_0=|\tau|a\le16\varepsilon r_0\le2^{-20},\quad
d=\|\Delta\|_a^\#=\frac{|v|a}{1-A_0}
 \le32|\sigma|\sqrt q\le64Dr_0,\quad
x=16d/D\le1024r_0\le1/64.
\tag{LC363}
$$

These displacement bounds keep the scalar germ within the supplied
analytic room at every parameter; the target disc is not reduced.
The actual $f_t(u)=\chi(t+\Delta(u))-\chi(t)$ gives exactly

$$
g_t(u)=\frac{\sigma^2\tau u^2}{1+\tau u}
 +\sum_{j\ge2}\frac{\chi^{(j)}(t)}{j!}\Delta(u)^j.
\tag{LC364}
$$

The full logarithmic remainder is retained. Coefficient majorants and
(LC331) give

$$
\|g_t\|_a^\#
\le|\sigma|^2a\frac{A_0}{1-A_0}
 +5\delta D\frac{x^2}{1-x},\qquad
e_t\le(2^{22}\delta+32\varepsilon)r_0
\le2^{-26}+2^{-19}<2^{-18}<1/16.
\tag{LC365}
$$

Here $|\sigma|^2a=8|\sigma|\sqrt q\ge4Dr_0$.
The geometric sums in (LC364)--(LC365) include every higher
coefficient of the complete source; no Schwarzian sign or independent
high-order cancellation is assumed. The finite-chain bound (LC361)
therefore holds at every actual root of every complex-parameter
$R_{q,t}$.

### Establish real roots before continuing the actual labels

At a real parameter, the actual coefficients and $\sigma$ are real,
with $\sigma>0$. For $0\le\lambda\le1$, use only as a proof device

$$
M_\lambda(u)=\exp\left(-\sigma^2u^2/2
 +\lambda\int_0^u g_t(w)\,dw\right),\qquad
P_\lambda=M_\lambda(\partial_z)z^q.
\tag{LC366}
$$

Its logarithmic remainder is $\lambda g_t$, so (LC357)--(LC361)
exclude multiple roots throughout this real-coefficient homotopy.
At $\lambda=0$ the roots are those of the scaled Hermite polynomial,
all simple and real. A pair of roots could leave the real axis only
through a collision. Thus the actual endpoint $R_{q,t}=P_1$ also has
$q$ simple real roots. This argument does not replace its source or
actual response by the Gaussian model.

The actual coefficients are holomorphic on a neighborhood of
$\mathcal D$, and the actual discriminant is nonzero on the whole
compact disc by (LC365). It remains nonzero on a slightly larger
disc. The existing simple-root continuation argument from (LC336)
supplies compatible holomorphic labels $\beta_j$ there, real on $I$.

### Keep the two distinct actual tangents

At fixed original $z,u$, set $a_t(u)=\partial_t\log M_t(u)$.
Since $M_t(0)=1$ and its linear logarithmic coefficient is identically
zero, $a_t(0)=a_t'(0)=0$. Exact generating functions give

$$
\partial_tR_{q,t}=a_t(\partial_z)R_{q,t},\qquad
U_{q,t}=b_t(\partial_z)R_{q,t},\qquad
a_t'=\partial_tf_t,\quad b_t'=\eta(\psi_t(u)).
\tag{LC367}
$$

The parameter tangent and original response remain different
operations. The complete kernel and its normalizations are
differentiated as actual functions, not frozen as an artificial
family. Using the same $A_0,d,x$ and full jets,

$$
\begin{aligned}
\partial_tf_t(u)
 &=\chi'(t+\Delta(u))(1+\tau u)^{-2}-\chi'(t),\\
\|\chi'(t+\Delta)-\chi'(t)\|_a^\#
 &\le80\delta[(1-x)^{-2}-1]\le320\delta x,\\
\|\partial_tf_t\|_a^\#
 &\le640\delta x+8A_0
 \le(2^{20}\delta+128\varepsilon)r_0<2^{-16},\\
\|\eta(t+\Delta)-\eta(t)\|_a^\#
 &\le128\delta\frac{2x}{1-2x}
 \le2^{19}\delta r_0\le2^{-29}.
\end{aligned}
\tag{LC368}
$$

The inverse-square majorant is below two; its change costs at most
$4A_0$. Integration of the Taylor coefficients of $a_t'$ and
$b_t'-\eta$ and application of the actual-root bound (LC361) give

$$
|\beta_j'|
=\left|\frac{a_t(\partial_z)R_{q,t}(\beta_j)}
 {\partial_zR_{q,t}(\beta_j)}\right|
\le\|\partial_tf_t\|_a^\#<2^{-16}<1/4,\qquad
|\gamma_j-\eta|\le2^{19}\delta r_0,
\quad\gamma_j=\frac{U_{q,t}(\beta_j)}
 {\partial_zR_{q,t}(\beta_j)}.
\tag{LC369}
$$

These estimates hold at every complex parameter, including the closed
boundary. For real parameters, $|\eta-1|\le2^{-26}$ gives
$\gamma_j>3/4$.
The already-established real values and whole-disc holomorphic labels
now permit integration along the vertical segment from $\Re t$ to $t$:
$|\Im\beta_j(t)|\le|\Im t|/4$.

### Reuse the original-node transmission at full growth

Equations (LC366)--(LC369) pay precisely the actual kernel certificate
$\mathsf K$ before (LC314). Apply the existing half-plane polarization
and common nonnegative weights of (LC309)--(LC316).
Every original target node in the entire closed $\mathcal D$ is real
and simple. With $d_j=\chi'-\beta_j'$, both distinct responses use
the same weights and satisfy $1/2<d_j<3/2$, $\gamma_j>3/4$.
Thus both original amplitudes remain in

$$
P_r'S_r>\frac38\left(\frac{\widehat H}{H}\right)^2
 [\partial_zC_t(\lambda_i)]^2>0,\qquad
\frac{G}{J'}>\frac12,\qquad
N_J(\mathcal D)=\sum_{i=1}^q
\mathbf1_{\{f_i(t_-)\le0\le f_i(t_+)\}}\le q.
\tag{LC370}
$$

Here $f_i=\chi-c-\lambda_i$ and $f_i'>1/2$.
Both endpoints are included, and existence of all $q$ original nodes
is not asserted. No amplitude-size premise is added. For $q=0$,
reuse $J=\widehat H\ne0$ directly.

Take $C_{\rm ker}=2^{32}(1+C_E+C_0)$. Then

$$
q\le C_0L,\qquad\nu\ge C_{\rm ker}L
\quad\Longrightarrow\quad\nu\ge2^{32}(E+q).
\tag{LC371}
$$

All sufficient estimates improve for every larger $\nu$, uniformly
in every allowed $T,\rho$. The formerly unpaid full-growth kernel
condition is supplied under the inherited local source premises.
The paid quantity is
$(2^{22}E/\nu+32\varepsilon)\sqrt{q/\nu}$, which is bounded
independently of $L$ at a fixed linear budget. This scalar route has
not established a bound on complex Jacobi spectral projections.

The local all-critical premise, complete removal of those zeros,
source constant instantiation and unconditional global transmission
remain required. The infinite exterior has not been assumed real.
No unconditional local realness, FIB ATOM arithmetic bridge, RH or
strict Robin for every integer $H>5040$ follows without the remaining
premises and global argument.

## Complete local removal does not require critical-line zeros

Keep the unchanged $F(z)=\Xi(\sqrt z)/\xi(1/2)$, $T\ge32$,
$0<\rho\le1/8$, $L=\log(T+2)$, $c=T^2$ and $D=T\rho$.
Keep $n\in\mathbb N_{>0}$ and $\nu=n\rho^2/T^2$.
In this section remove the local all-critical premise. Select instead
**every** zero $\omega$ of $\xi$ in the closed disc
$|\omega-(1/2+iT)|\le4\rho$, with its multiplicity, and set

$$
\Phi(s)=-(s-1/2)^2,\qquad
Q(z)=\prod_{\omega\ \mathrm{selected}}(z-\Phi(\omega)),\qquad
A=F/Q.
\tag{LC372}
$$

The source's functional equation and conjugation make the selection
invariant under $\omega\mapsto1-\overline\omega$.
Since $\Phi(1-\overline\omega)=\overline{\Phi(\omega)}$,
$Q$ has real coefficients, although its roots need not be real.
Every multiplicity and every closed-boundary zero is retained.
The local square map is injective and noncritical at this height,
so the multiplicities removed from $F$ are exactly those selected.
The unit-window count already used in (LC180), (LC193) gives
$r=\deg Q\le C_0L$ after fixing one sufficiently large source constant
$C_0$. No selected-root spacing or realness is used.

This is a repository-derived source-interface extension of the
existing pole-removal and full derivative-chain estimates, without
Lean or originality certification. The fixed Titchmarsh pole sum,
source count, genus-zero product, complete coefficient-circle extraction
and exponential tilt are reused. The added correspondence checks which
inputs survive complete removal of possibly nonreal local zeros.
It supplies no signed convolution estimate for a nonreal core.

### Cancel the actual poles before taking an absolute bound

For each selected $\omega$, the exact factorization is

$$
\Phi(s)-\Phi(\omega)=-(s-\omega)(s-(1-\omega)),\qquad
\frac{\Phi'(s)}{\Phi(s)-\Phi(\omega)}
=\frac1{s-\omega}+\frac1{s-(1-\omega)}.
\tag{LC373}
$$

Thus in
$g(s)=\xi'(s)/\xi(s)-\sum_{\rm selected}
\Phi'(s)/(\Phi(s)-\Phi(\omega))$
all actual near poles cancel with their multiplicities.
The second pole has negative ordinate; on the radius-$2\rho$
working disc its distance is at least $2T-6\rho>T$.
Each unremoved pole in the fixed height window is more than $4\rho$
from the center, hence more than $2\rho$ from this working disc.
The already-cited Titchmarsh Theorem 9.6(A), fixed-window replacement
and Gamma factor estimate from (LC204) therefore give

$$
|g(s)|\le C L/\rho\quad(|s-s_0|\le2\rho),\qquad
|g'(s)|\le C L/\rho^2\quad(|s-s_0|\le\rho).
\tag{LC374}
$$

This is an analytic pole-removed function across every selected zero.
The local inverse and chain rule from (LC205) give
$|A'(c)/A(c)|\le C_bL/D$ and the same local logarithmic-jet bounds,
with no reference to the real parts of the selected zeros.
Since $A,Q,F$ are real, $A(c)$ and that drift are real, including
when $c$ was a removed source zero.

For an unremoved source zero write $\zeta=t_\zeta^2$, with
$t_\zeta=\gamma+i\eta_\zeta$, $\gamma>0$ and $|\eta_\zeta|<1/2$.
Completeness of (LC372) implies $|t_\zeta-T|>4\rho$.
The same square-root clearance, unit-window count and all-height
summation in (LC262)--(LC263) consequently give

$$
\sup_{|a-c|\le D/4}
\sum_{\zeta\in Z(A)}|a-\zeta|^{-2}
\le C_{\rm abs}L/D^2.
\tag{LC375}
$$

Every unremoved zero of the infinite source remains in the sum.
The full coefficient-circle estimates (LC267)--(LC276) use only
(LC374)--(LC375), the reality of $A$, and the source drift.
They therefore supply $H=\mathscr T_nA\ne0$ on $|t-c|\le D/8$
and the same complete complex jets for all $\nu\ge32SL$,
$S=C_{\rm abs}+C_b+1$. This nonvanishing is a conclusion of the
complete source estimate, rather than an additional real-zero premise.

### Regroup the core without imposing real-rootedness

Select $Q_{\rm core}$ by $|\alpha-c|\le D$ among the actual roots of
$Q$, counting multiplicities, and put
$Q_{\rm far}=Q/Q_{\rm core}$,
$\widehat A=AQ_{\rm far}=F/Q_{\rm core}$.
Put $q=\deg Q_{\rm core}$,
$\mathcal D=\{|t-c|\le D/16\}$ and $I=[c-D/16,c+D/16]$.
Both factors have real coefficients because the cutoff is conjugation
invariant. For every $|a-c|\le D/4$, each far root is more than
$3D/4$ away. The existing estimate (LC284) consequently holds as
written, with complex far roots also included:

$$
K_{\widehat A}(a)\le(C_{\rm abs}+2C_0)L/D^2,
\qquad
|\widehat A'(c)/\widehat A(c)|\le(C_b+C_0)L/D.
\tag{LC376}
$$

This uses their absolute distances and count, not positive factors.
All original exterior and far selected zeros remain.
The actual $\widehat H,\widehat\ell,\widehat s,\widehat\chi,
\widehat\eta$ and complete kernels of (LC305) inherit their full jets
with $E=128(S+3C_0)L$ and the nonzero amplitude on the same outer disc.
Apply only the kernel steps (LC357)--(LC369): their derivative-chain,
real-coefficient homotopy and both actual tangents do not require that
$Q_{\rm core}$ itself have real roots. For
$\nu\ge2^{32}(E+q)$ the actual auxiliary kernel therefore has simple
holomorphic labels throughout the closed parameter disc, is real-rooted
on its real diameter, and obeys

$$
|\beta_j'|<2^{-16},\qquad
|\Im\beta_j(t)|\le|\Im t|/4,\qquad
|\gamma_j-\widehat\eta|\le2^{19}(E/\nu)\sqrt{q/\nu},
\quad\gamma_j>3/4\quad(t\in I).
\tag{LC377}
$$

The last inequality is restricted to real parameters.
The same fixed $C_{\rm ker}=2^{32}(1+128(S+3C_0)+C_0)$ pays this
for every $q\le C_0L$ and every larger $\nu$.
For $q=0$, $J=\widehat H\ne0$ gives no target node directly.
This gives an auxiliary-kernel certificate for complete local removal
without a local critical-line premise.

### The original convolution still needs its own sign information

The exact identities $C_t=\overline Q\boxplus_qR_{q,t}$,
$W_t=\overline Q\boxplus_qU_{q,t}$ and (LC308) survive because they
are algebraic and $\overline Q=Q_{\rm core}(c+z)$ has real
coefficients. Their sign consequences (LC314)--(LC316), (LC370)
do not follow merely from (LC377): those used the **real roots** of
$\overline Q$ for half-plane polarization and nonnegative weights.
Reality of its coefficients is not that hypothesis.

At a real actual $J$-node, with $R_j=R_{q,t}/(z-\beta_j)$, define
$a_j=(\overline Q\boxplus_qR_j)(\widehat\chi-c)$.
The existing linear convolution identities give, without dividing by
$\sum_ja_j$,

$$
J'(t)G(t)=\widehat H(t)^2
\left[\sum_j(\widehat\chi'-\beta_j')a_j\right]
\left[\sum_j\gamma_j a_j\right].
\tag{LC378}
$$

This is reuse of the signed cofactor interface, not an additional
joint lower bound. The cofactor signs, their common cancellation
and the case $\sum_ja_j=0$ remain unbounded. In particular,
$\gamma_j>0$ and $\widehat\chi'-\beta_j'>0$ alone do not decide this product.
A hyperbolic previous actual Jensen row at the first defect also
requires a separate relation to these same-source cofactors; it does
not imply real-rootedness of $Q_{\rm core}$ by definition.
No original-node nonreal exclusion, principal signed product,
all-degree Jensen hyperbolicity, RH, FIB arithmetic bridge or
all-integer Robin conclusion is supplied by (LC377) alone.

## A same-source infinite tower does not supply the missing cofactor sign

The auxiliary-kernel conclusion (LC377) and the original-node interface
(LC378) remain distinct even if the preceding actual Jensen rows are
hyperbolic. The following model preserves a whole source, its infinite
exterior zero set, strictly alternating nonzero coefficients, an arbitrarily
long zero-shift hyperbolic prefix, and every positive-shift hyperbolic row.
It nevertheless has a strictly negative response ratio at a simple node
immediately before its first nonreal-root defect. The model is not the
actual $\Xi$ source. It tests only whether these shared hypotheses supply
a universal transmission principle.

This is ordinary source-specific analytical exposition, without Lean or
mathematical-priority certification. The classical real-root and complex-zero
decreasing suppliers are reused. The added correspondence keeps the two
responses on the same infinite source and places their failure inside an
admissible full-growth chart.

### One fixed source for the entire tower

Fix $N\in\mathbb Z_{\ge2}$ and $c>0$. Set

$$
y=\frac{c}{\sqrt{N-1/2}}>0,\qquad C=c^2+y^2,\qquad
Q(z)=(z-c)^2+y^2,\qquad
B_\epsilon(z)=\frac{\sin\sqrt{\epsilon z}}{\sqrt{\epsilon z}},\qquad
f_\epsilon(z)=\frac{Q(z)}C B_\epsilon(z),\quad\epsilon>0.
\tag{LC379}
$$

The sinc expression denotes its entire power series, so no square-root
branch is selected. Its classical sine product is
$B_\epsilon(z)=\prod_{m\ge1}(1-z/\lambda_m)$ with
$\lambda_m=\pi^2m^2/\epsilon$. Thus $f_\epsilon$ is real entire of order
$1/2$, has the nonreal pair $c\pm iy$ and all these positive exterior
zeros, and satisfies $f_\epsilon(0)=1$. For fixed $N,c,\epsilon$, every
degree below uses this same function.

Write $b_j=\epsilon^j/(2j+1)!$ for $j\ge0$ and $b_j=0$ otherwise.
Then

$$
f_\epsilon(-z)=\sum_{j\ge0}a_jz^j,\qquad
a_j=b_j+\frac{2c}C b_{j-1}+\frac1C b_{j-2}>0.
\tag{LC380}
$$

Use the unchanged finite extraction
$\mathscr T_k h(t)=\sum_{j=0}^k(k)_{\underline j}h_jt^j/k^j$ for
$h(z)=\sum h_jz^j$, and define
$J_k=\mathscr T_k f_\epsilon$, $G_k=\mathscr T_k f_\epsilon'$ and
$q_k(x)=x^kJ_k(1/x)$. In particular,

$$
\begin{aligned}
q_k(0)&=(-1)^k k!a_k/k^k\ne0,\qquad \deg q_k=k,\qquad q_k\text{ monic},\\
q_k[h]&=h(\partial_x/k)x^k,\\
q_k[f_\epsilon]&=B_\epsilon(\partial_x/k)q_k[Q/C].
\end{aligned}
\tag{LC381}
$$

The differential series in (LC381) truncates on a polynomial. Its last
identity follows by multiplying the two constant-coefficient operators;
it uses all coefficients of the same source. The first line and coefficient
positivity exclude nonpositive real zeros of both $J_k$ and $q_k$. No
low-degree polynomial is being counted as a complete degree-$k$ row.

### A strict node before the first defect

At $\epsilon=0$, used only to compute a strict limit, $f_0=Q/C$. For
$k\ge2$ put $\delta_k=c^2-(1-1/k)C$. Direct extraction gives

$$
\begin{aligned}
CJ_k^{(0)}(t)&=(1-1/k)t^2-2ct+C,&
CG_k^{(0)}(t)&=2(t-c),\\
\delta_k&=\frac{c^2-(k-1)y^2}{k},&
\delta_N&=\frac{c^2}{N(2N-1)}>0,\qquad
\delta_{N+1}=-\frac{c^2}{(N+1)(2N-1)}<0.
\end{aligned}
\tag{LC382}
$$

For $k\le N$, the reflected polynomial $q_k[Q/C]$ has only real
zeros: for $k\ge2$ it is a real-root quadratic times $x^{k-2}$, while
$k=1$ is linear. For every $k>N$, it has exactly two nonreal zeros.
Let $d=\sqrt{\delta_N}$ and $t_-=(c-d)/(1-1/N)$. Since
$d<c/N$, this smaller simple root of $J_N^{(0)}$ is larger than $c$.
At this actual root,

$$
C(J_N^{(0)})'(t_-)=-2d<0,\qquad
CG_N^{(0)}(t_-)=2(t_--c)>0,\qquad
\frac{G_N^{(0)}(t_-)}{(J_N^{(0)})'(t_-)}
=-\frac1{1+\sqrt{2-1/N}}<-\frac13.
\tag{LC383}
$$

The two responses also obey the exact extraction identity
$(J_N^{(0)})'=G_N^{(0)}-(t/N)(G_N^{(0)})'$. Their opposite signs
were not obtained by assigning an independent adjacent polynomial.

### Restore every exterior zero without losing the real prefix

Bunton, Jacobs, Jenkins, McKenry, Piotrowski and Scott,
[*Non-Real Zero Decreasing Operators Related to Orthogonal Polynomials*,
arXiv:1312.2283v1](https://arxiv.org/html/1312.2283v1), Theorem 5,
recalls Piotrowski's Proposition 68. With its parameters
$(\alpha,\beta,c,d)=(1,0,0,-u)$ it states that $1-u\partial_x$
does not increase a real polynomial's number of nonreal zeros, counted
with multiplicity. The parameter called $c$ in that theorem is zero;
it is not the center in (LC379). All its sign conditions are satisfied.
Reuse that theorem for each factor in

$$
B_\epsilon(\partial_x/k)
=\lim_{M\to\infty}\prod_{m=1}^M
 \left(1-\frac{\epsilon}{k\pi^2m^2}\partial_x\right).
\tag{LC384}
$$

For fixed $k$, this is finite-dimensional coefficient convergence, with
the leading coefficient unchanged. If the limit had more nonreal roots
than the bound, disjoint small discs about its nonreal roots and the
classical continuity of polynomial roots would give the same excess in
the approximants. Thus (LC381)--(LC384) make every $q_k$, $k\le N$,
hyperbolic for every $\epsilon>0$, including the multiple-zero input at
$\epsilon=0$. No openness claim at those input multiple zeros is used.
For every $k$, the number of nonreal output roots is at most two.

At $k=N+1$, the nonreal simple pair of the limiting quadratic persists
for sufficiently small positive $\epsilon$. The exact same-source
derivative tower (LC159)--(LC160), applied to the nonzero coefficients
(LC380), makes its defect nondecreasing. Consequently, for a sufficiently
small fixed positive $\epsilon$,

$$
\Delta_k=
\begin{cases}0,&1\le k\le N,\\2,&k\ge N+1.\end{cases}
\qquad
\frac{G_N(t_\epsilon)}{J_N'(t_\epsilon)}<-\frac13
\quad\text{at a positive simple }J_N\text{ root }t_\epsilon\to t_-.
\tag{LC385}
$$

The last conclusion uses the simple-root continuation and strict margin
in (LC383); it evaluates both actual responses at the continued actual
root. It is not an approximate-node sign check.

### All positive-shift rows can also remain hyperbolic

Put $P_M(z)=\prod_{m=1}^M(1-z/\lambda_m)$ and
$f_M=(Q/C)P_M$. Choose $\epsilon$ additionally small enough that

$$
\lambda_1>4c,\qquad
\sum_{m\ge1}\frac1{\lambda_m-2c}<\frac{2c}C.
\tag{LC386}
$$

For example, when $\lambda_1\ge4c$ the sum is at most
$2\sum_m\lambda_m^{-1}=\epsilon/3$; hence these conditions can be
paid together. For every $M\ge1$, $f_M'(0)<0$ and
$f_M'(2c)/f_M(2c)=2c/C-\sum_{m=1}^M(\lambda_m-2c)^{-1}>0$.
Also $f_M'(\lambda_1)<0$. This places two distinct real roots of
$f_M'$ in $(0,2c)$ and $(2c,\lambda_1)$. Rolle's theorem supplies
$M-1$ more between consecutive exterior roots. Since
$\deg f_M'=M+1$, all its roots are positive and simple. Every higher
derivative remains real-rooted by Rolle, unless it is zero.

For a real-rooted polynomial $h$, the factorization of $h(\partial_x/k)$
into real linear differential factors, with any zero factors giving
ordinary derivatives, and the supplier above make
$h(\partial_x/k)x^k$ real-rooted or zero. Thus all finite Jensen rows
of $f_M^{(h)}$, $h\ge1$, are hyperbolic whenever nonzero. Letting
$M\to\infty$ preserves each fixed row by coefficient convergence.
For integers $h,k\ge1$, the leading coefficient is
$[t^k]\mathscr T_k f_\epsilon^{(h)}
=(-1)^{h+k}(h+k)!a_{h+k}/k^k\ne0$. Thus the limiting row
has its complete degree $k$. Therefore

$$
\mathscr T_k f_\epsilon^{(h)}\text{ is hyperbolic}
\quad\text{for every }h\ge1,\ k\ge1.
\tag{LC387}
$$

The same sufficiently small $\epsilon$ pays this whole family and
(LC385). Hyperbolicity of the adjacent response itself is therefore
insufficient to repair the strict current-node sign.

### The two actual kernel tangents fail on the same cofactors

At the strict limit $\epsilon=0$, the exterior is $A=1/C$ and
$H=\widehat H=1/C$, $\ell=s=0$, $\chi=t$ and $\eta=1$.
Use the same kernels as (LC305), at degree $n=N$ and core degree two:

$$
M_t(u)=e^{-tu}(1+tu/N)^N,\quad b_t(u)=u,\quad
R_{2,t}(z)=z^2-t^2/N,\quad U_{2,t}(z)=2z,\quad
\beta_\pm=\pm t/\sqrt N,\quad \beta_\pm'=\pm N^{-1/2},\quad
\gamma_\pm=1.
\tag{LC388}
$$

For $p=t_--c>0$ and $\sigma=t_-/\sqrt N$, the centered core is
$\overline Q(z)=z^2+y^2$ and the exact convolutions are
$C_t(z)=z^2+y^2-t^2/N$, $W_t(z)=2z$. At the actual node,
their cofactors and actual derivative weights are
$a_+=p+\sigma$, $a_-=p-\sigma$ and
$d_+=1-N^{-1/2}$, $d_-=1+N^{-1/2}$. Hence

$$
\sum_j\gamma_ja_j=2p>0,\qquad
\sum_jd_ja_j=2p-2t_-/N=-2d<0.
\tag{LC389}
$$

Even the frozen convolution $C_{t_-}$ has two simple real roots
$\pm p$. The failure is not a lack of real roots in that frozen output.
It is the opposite sign of the two correlated cofactor sums. This
realizes (LC378) without independent weights or a zero denominator.

### Arbitrarily large budgets do not exclude this thin-pair mechanism

Take $c=T^2$, $T\ge32$, $0<\rho\le1/8$, $D=T\rho$ and
$L=\log(T+2)$. Fix positive source-budget constants with $2\le C_0L$,
$E=128(S+3C_0)L$, and choose $N$ sufficiently large that

$$
\nu=N\rho^2/T^2\ge2^{32}(E+2),\qquad
\frac yD=\nu^{-1/2}\sqrt{\frac N{N-1/2}}<1,\qquad
0<t_--c<\frac c{N-1}<D/16.
\tag{LC390}
$$

Both nonreal roots belong to the core. Choose $\epsilon$ small enough
that every exterior height $\sqrt{\lambda_m}$ lies outside the complete
radius-$4\rho$ source selection. Thus $r=q=2$, all exterior zeros
remain in $A=B_\epsilon/C$, and the actual simple bad node lies in
the closed $D/16$ chart.

For these fixed parameters and each fixed $k$, $A\to1/C$,
$\mathscr T_kA\to1/C$ and $\mathscr T_k(A')\to0$
locally uniformly as $\epsilon\downarrow0$, while
$J_k\to\mathscr T_k(Q/C)$. On a larger closed
parameter disc their amplitudes are consequently nonzero, and Cauchy
estimates give convergence of the complete analytic jets with their
factorial/radius bounds. At the limit, the kernel labels in (LC388)
are explicit on that disc, their speed is $N^{-1/2}<2^{-16}$, and
$\gamma_\pm-\eta=0$. Continuation on a neighborhood of the closed disc
therefore retains their strict speed and positive-response budgets,
and any prescribed positive bound
$|\gamma_j-\eta|\le2^{19}(E/\nu)\sqrt{2/\nu}$, after choosing
$\epsilon$ sufficiently small. It also retains the full source jets,
nonzero amplitudes, infinite exterior zeros and the strict bad-node
ratio (LC385). This continuity argument fixes the chosen parameters
before selecting $\epsilon$; it does not identify the model's source
constants with those of $\Xi$.

In the source-height plane, $\tau_\pm=\sqrt{c\pm iy}$ have
$\Re\tau_\pm>T$ and

$$
|\tau_\pm-T|=\frac y{|\tau_\pm+T|}
<\frac{T}{2\sqrt{N-1/2}}.
\tag{LC391}
$$

To exclude this pair from the same-center closed radius-$4\rho$
selection requires $4\rho<|\tau_\pm-T|$, which forces
$\nu<N/[64(N-1/2)]<1/32$. This is incompatible with (LC390).
The strictly positive off-line width can tend to zero as $N$ grows.
Adaptive shrinking of the radius alone thus does not give a universal
way to avoid the pair while retaining the full-growth budget.

The construction rules out a universal first-defect bootstrap based only
on the preceding same-source hyperbolic rows, positive-shift hyperbolicity
and the auxiliary analytic/kernel certificate. It does not rule out an
additional relation specific to the actual theta coefficients of $\Xi$,
its finite extraction and its complete local/exterior factors. Such a
relation, the actual witness-location bridge and all-node coverage remain
unproved. No RH, FIB arithmetic or all-integer Robin conclusion follows.

### The model fails an unused positive-theta moment constraint

The actual normalized source has the original positive even theta measure
$d\mu(x)=\Phi(x)\,dx/\Xi(0)$, with the original normalization
$\Xi(t)=\int_{\mathbb R}\Phi(x)e^{itx}\,dx$ and
$F(z)=\Xi(\sqrt z)/\Xi(0)$. Its super-exponential tail permits
coefficient integration. If $F(-z)=\sum_{j\ge0}a_jz^j$, then

$$
\mu_j:=(2j)!a_j=\int_{\mathbb R}x^{2j}\,d\mu(x),\qquad
\mu_2^2\le\mu_1\mu_3.
\tag{LC392}
$$

The inequality directly reuses Cauchy--Schwarz for $x$ and $x^3$
in $L^2(\mu)$. Equivalently, these are moments of the pushforward
positive measure under $x\mapsto x^2$; no new moment theorem is claimed.
For the model (LC379)--(LC380), define its coefficient numbers by the
same factorial normalization, without asserting a positive measure.
At the strict limit $\epsilon=0$ they give

$$
\mu_1=4c/C,\qquad\mu_2=24/C,\qquad\mu_3=0,\qquad
\mu_1\mu_3-\mu_2^2=-576/C^2<0.
\tag{LC393}
$$

The first three coefficients are continuous in $\epsilon$ by (LC380).
For fixed $N,c$, every sufficiently small positive $\epsilon$ therefore
still violates (LC392). This requirement can be imposed together with
all the strict smallness conditions above. Thus this obstruction does
not preserve the actual positive-theta measure's joint moment constraints.

This diagnoses an additional source relation absent from the proposed
universal bootstrap; it does not supply the missing signed-cofactor
estimate. Neither this low-order constraint nor ordinary positive-measure
moment conditions have been shown to force the required sign when combined
with the actual first-defect and kernel hypotheses. The latter combined
implication remains a separate research question, with the complete
original source, its tails and every node retained.

### Positive moments and all positive shifts still leave a finite sign gap

The distinction in (LC392)--(LC393) does not by itself repair the node
sign. Reuse the classical cosine transform of a symmetric three-point
positive law, rather than claiming a new entire-function family. In the
unchanged extraction convention, take

$$
\mu=\frac7{11}\delta_0+\frac2{11}(\delta_{-1}+\delta_1),\qquad
f(z)=\frac{7+4\cos\sqrt z}{11},\qquad
f(-z)=1+\frac4{11}\sum_{j\ge1}\frac{z^j}{(2j)!}.
\tag{LC394}
$$

The square-root expressions mean their entire power series.
Then $f(t^2)=\int e^{itx}\,d\mu(x)$, and every coefficient
moment is genuinely the even moment $\mu_j=\int x^{2j}\,d\mu(x)$:
$\mu_0=1$ and $\mu_j=4/11$ for $j\ge1$.
Both ordinary and shifted Stieltjes Hankel matrices are positive
semidefinite. Indeed, their quadratic forms are integrals of a squared
polynomial, with an additional factor $x^2$ in the shifted case.
This uses the standard moment representation directly.

Set $J_k=\mathscr T_kf$, $G_k=\mathscr T_kf'$ as before. The first
three rows and the second-row derivative response are

$$
\begin{aligned}
J_1(t)&=1-2t/11,\\
132J_2(t)&=t^2-24t+132,\\
8910J_3(t)&=-t^3+90t^2-1620t+8910,\\
1320G_2(t)&=-240+40t-t^2.
\end{aligned}
\tag{LC395}
$$

The first two rows are hyperbolic with positive simple roots. The
monic cubic $-8910J_3$ has discriminant $-490106700<0$, hence
one real root and one nonreal conjugate pair. At the lower actual
second-row node $t_-=12-2\sqrt3>0$, use
$t_-^2=24t_--132$ to obtain

$$
J_2'(t_-)=-\sqrt3/33<0,\qquad
G_2(t_-)=(4t_--27)/330>0,\qquad
\frac{G_2(t_-)}{J_2'(t_-)}
=\frac{8\sqrt3-21}{10\sqrt3}<-\frac13.
\tag{LC396}
$$

The ratio uses both extractions of this same complete source.
Moreover, $f'(z)=-(2/11)\sin\sqrt z/\sqrt z$ has only positive
real zeros. Its sine-product partial products converge locally
uniformly. Their derivatives are real-rooted by Rolle's theorem,
and their finite Jensen extractions are real-rooted by the supplier
used in (LC384). Passing to each fixed derivative and extraction
preserves hyperbolicity. Every resulting row has degree $k$, since
its top coefficient is
$(-1)^{h+k}4(h+k)!/[11(2h+2k)!k^k]\ne0$ for $h,k\ge1$.
Consequently every positive-shift row $\mathscr T_kf^{(h)}$ is
hyperbolic, on this same positive-law source.

This is a parameter correspondence and direct application of classical
cosine, moment and real-root suppliers, without a priority or Lean claim.
It excludes a general finite-node implication using only positive-measure
moments, the preceding actual hyperbolic rows and all positive-shift rows.
It does not replace (LC379)--(LC391): the measure is atomic, its moment
matrices need not be positive definite, its source has infinitely many
nonreal pairs, and it does not supply that construction's arbitrarily
large full-growth budget or the original theta source's smooth density
and differential relations. No combined positive-theta/full-growth
counterexample or actual theta signed estimate is asserted.
