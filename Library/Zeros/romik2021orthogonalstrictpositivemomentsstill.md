---
bibkey: romik2021orthogonalstrictpositivemomentsstill
authors: trureturing research synthesis
year: 2026
title: "Strict positive moments still do not give a universal first-defect sign"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#strict-positive-moments-still-do-not-give-a-universal-first-defect-sign
claim: "Repository applications beginning with strict positive moments still do not give a universal first-defect sign. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../Analytic/romik2021orthogonal.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#strict-positive-moments-still-do-not-give-a-universal-first-defect-sign) records these sections in their original setting.

## Strict positive moments still do not give a universal first-defect sign

The classical positive-law comparison in (LC394)--(LC396) can be
extended to strictly positive moment matrices and arbitrary prescribed
finite prefix length. This is a source-to-extraction correspondence
using classical Bessel, beta-integral and Laguerre suppliers, without
an originality or Lean claim. It does not impose the actual theta
density, complete original exterior or full-growth local budgets.

### One Bessel probability source supplies every positive shift

For $a>0$ and $b\ge1/2$, set

$$
B_b(z)={}_0F_1(;b;-z/4)
=\sum_{j\ge0}\frac{(-1)^jz^j}{4^j j!(b)_j},\qquad
f_{a,b}(z)=\frac{a+B_b(z)}{1+a},\qquad
P_{k,b}(t)=\frac{k!}{(b)_k}L_k^{b-1}(t/(4k)).
\tag{LC397}
$$

Here $(b)_j$ is the rising factorial. Reuse the Laguerre expression
in [DLMF 18.5.12](https://dlmf.nist.gov/18.5.E12).
[DLMF Table 18.3.1](https://dlmf.nist.gov/18.3#T1) supplies weight
$e^{-x}x^\alpha$ on $(0,\infty)$ for $\alpha>-1$. Here
$\alpha=b-1$ or $b+h-1$, both $>-1$. Reuse its zero theorem in
[DLMF 18.2(vi)](https://dlmf.nist.gov/18.2.vi). Directly applying the
unchanged coefficient multiplier gives, for integers $h,k\ge1$,

$$
\begin{aligned}
J_k&=\mathscr T_kf_{a,b}=(a+P_{k,b})/(1+a),\\
\mathscr T_kf_{a,b}^{(h)}(t)
&=\frac{(-1)^h}{(1+a)4^h(b)_h}
 \frac{k!}{(b+h)_k}L_k^{b+h-1}(t/(4k)).
\end{aligned}
\tag{LC398}
$$

Thus every positive-shift row has $k$ positive simple roots for this
one fixed source. The nonzero leading coefficients preserve complete
row degrees. No simultaneous perturbation of infinitely many rows
is used. For $b=1/2$, $B_b(z)=\cos\sqrt z$. For $b>1/2$, the beta
integral [DLMF 5.12.1](https://dlmf.nist.gov/5.12.E1) gives the even
probability density

$$
d\eta_b(x)=\frac{\Gamma(b)}{\sqrt\pi\Gamma(b-1/2)}
 (1-x^2)^{b-3/2}\mathbf1_{(-1,1)}(x)\,dx,\qquad
\nu_{a,b}=\frac{a}{1+a}\delta_0+\frac1{1+a}\eta_b.
\tag{LC399}
$$

Its even moments are $(1/2)_j/(b)_j$ before mixing, so
$f_{a,b}(t^2)=\int e^{itx}\,d\nu_{a,b}(x)$. Compact support gives
every square-exponential moment. For every nonzero real polynomial
$p$ and integer $\ell\ge0$, the density part makes
$\int x^{2\ell}p(x^2)^2\,d\nu_{a,b}>0$. Hence every finite matrix
$(\mu_{i+j+\ell})_{0\le i,j\le m}$ is positive definite, with
$\mu_j=\int x^{2j}\,d\nu_{a,b}$ and $m,\ell\ge0$.

The finite coefficient relation
$P_{n,b}=(n+b)P_{n,b+1}/b+4nP_{n,b}'$ yields at every actual
$J_n$ node

$$
G_n=\mathscr T_nf_{a,b}',\qquad
G_n(t)=\frac{n}{n+b}J_n'(t)
 +\frac{a}{4(1+a)(n+b)}\quad\text{if }J_n(t)=0.
\tag{LC400}
$$

The strictly positive second term is not removed by moment positivity.

### A rational node and a repeated node with strict moment matrices

Take $a=3/5$, $b=3/2$. Then
$f=(3+5\sin\sqrt z/\sqrt z)/8$ and
$\nu=(3/8)\delta_0+(5/8)U[-1,1]$. Its moments are
$\mu_0=1$, $\mu_j=5/[8(2j+1)]$ for $j\ge1$, and
$\mu_1\mu_3-\mu_2^2=1/336>0$. The first row has one positive
simple root, and

$$
\begin{aligned}
J_2(t)&=(t-16)(t-24)/384,\\
G_2(t)&=-5/48+t/96-t^2/5376,\\
J_2'(16)&=-1/48,\qquad G_2(16)=5/336,\qquad
G_2(16)/J_2'(16)=-5/7,\\
J_3(t)&=1-5t/48+t^2/288-t^3/36288.
\end{aligned}
\tag{LC401}
$$

The critical values of $J_3$ at $42\pm6\sqrt{14}$ are
$(17\pm4\sqrt{14})/24>0$. Thus the third row has one real root
and one nonreal pair: it is the first defect. All positive shifts
remain hyperbolic by (LC398). In the same $b=3/2$ family, taking
$a=2/3$ instead gives $J_2=(t-20)^2/400$ and
$G_2(20)=1/35\ne0$. Strict moment positivity therefore also does
not force a repeated node to be a common zero of the two responses.

### Arbitrarily long real prefixes and unbounded negative node ratios

Fix an integer $N\ge2$ and a real $M>0$. There are fixed parameters
$a>1$, $b>1/2$ for which $J_k$ has $k$ positive simple roots for
every $1\le k\le N$, $J_{N+1}$ is nonhyperbolic, and some actual
positive simple node of $J_N$ has $G_N/J_N'<-M$. The source also
has all the strict moment and positive-shift properties above.

To establish this, first take $b=1/2$ and write $P_n=P_{n,1/2}$.
For each integer $n\ge2$, let $u_n$ be its first positive critical point and
$A_n=-P_n(u_n)$. The classical Laguerre equation for
$y(x)=P_n(4nx)$ is
$xy''+(1/2-x)y'+ny=0$; see
[DLMF 18.8](https://dlmf.nist.gov/18.8). It implies

$$
\frac{d}{dx}\left(y^2+\frac{x}{n}(y')^2\right)
=\frac{2x}{n}(y')^2.
\qquad A_n>1,\qquad
 a+P_n\text{ is hyperbolic}\iff a\le A_n\quad(a>0).
\tag{LC402}
$$

Indeed, the energy strictly increases between consecutive critical
points, starting at $y(0)=1$. Interlacing of the positive simple
Laguerre roots and derivative roots therefore makes the first
negative minimum the smallest absolute extremal value. A horizontal
line at $-a$ meets all $n$ monotone intervals exactly when $a\le A_n$;
for $a<A_n$ all intersections are positive and simple.
The first row is handled separately: $J_1(t)=1-t/[4b(1+a)]$,
with one positive simple root for every $a>0$.

The existing reciprocal derivative tower gives $A_{n+1}\le A_n$.
The inequality is strict. At $a=A_n$, $J_n$ has a double root $u_n$,
while (LC400) gives $G_n(u_n)>0$. The existing exact adjacent-row
identity is
$J_{n+1}(u_n/\alpha_n)=J_n(u_n)+(u_n/n)G_n(u_n)>0$,
where $\alpha_n=n/(n+1)$. Thus the next reciprocal row has a repeated
derivative root at $\alpha_n/u_n$, but is nonzero there. This is
impossible for a real-rooted polynomial: each derivative zero away
from its roots is simple, by the strictly negative derivative of
its logarithmic derivative. Consequently $A_{n+1}<A_n$.

Choose $A_{N+1}<a<A_N$ and increase $a$ toward $A_N$.
At the first minimum's left node $t_-(a)$,
$P_N'(t_-(a))\to0^-$, and (LC400) gives

$$
\frac{G_N(t_-(a))}{J_N'(t_-(a))}
=\frac{N}{N+1/2}
 +\frac{a}{4(N+1/2)P_N'(t_-(a))}\longrightarrow-\infty.
\tag{LC403}
$$

Fix $a$ with ratio below $-M$. The finitely many simple real prefix
rows, the nonreal next row and the strict actual-node ratio persist
for one fixed $b>1/2$ sufficiently close to $1/2$ by coefficient and
simple-root continuity. All infinitely many positive shifts are
supplied directly by (LC398) for that fixed $b$. Formula (LC399)
then gives all strictly positive moment matrices. The parameter
conditions are open, so rational $a,b$ can also be selected.

This excludes a universal finite-node repair based only on strict
positive-law moments, arbitrarily long preceding actual hyperbolic
rows and all positive shifts. Each prescribed $N,M$ uses its own
fixed comparison source; no uniform source across all prefixes is
claimed. Nor is an exact two-root defect claimed for every $N+1$.
These laws have an atom at zero and a compactly supported density
component; they are not the original smooth theta law. Complete
original-source local/exterior budgets, the actual moving-band
location and the signs of the cofactors at every node remain to be established
for this theta-law argument.

## Atomless primitive sources retain positive shifts but not the zero row

This is a source-interface application of the classical beta/Bessel product,
Laguerre--Polya derivative closure and Jensen criterion. It is not a new
Bessel or Fourier theorem, a priority claim, Lean verification or an
actual-theta/RH counterexample. It addresses whether excluding the
zero-frequency atom and requiring Fourier decay repair the preceding
positive-law obstruction.

For real $c\ge64$, let $k_0(x)=(1-x^2)^5$ on $[-1,1]$, put
$k_c=k_0+2k_0''/c+k_0^{(4)}/c^2$ on this interval, and define

$$
p_c(x)=-k_c'(x)/x,\qquad
Z_c=\int_{-1}^1p_c(x)\,dx
=\frac{512(c^2-36c+504)}{63c^2}.
\tag{LC404}
$$

The quotient at zero has its polynomial extension. The probability law
has density $p_c/Z_c$ on $[-1,1]$ and zero density outside it.
It has no atoms. Its density is analytic in the open interval, but
is not claimed continuous at the support endpoints or smooth on the
whole real line.

Set $y=x^2$. The polynomial $p_c$ has the degree-eight Bernstein
expansion $\sum_{j=0}^8 b_j\binom8j y^j(1-y)^{8-j}$, with

$$
\begin{aligned}
(b_0,\ldots,b_8)=c^{-2}\bigl(&10(c^2-48c+720),\
5(c^2-36c+600),\
\tfrac{15}7(c^2-56),\\
&\tfrac57(c^2+120c-3024),\
\tfrac17(c^2+720c-21840),\\
&\tfrac{60}7(9c-350),\
\tfrac{120}7(2c-105),\
480,\ 3840\bigr).
\end{aligned}
\tag{LC405}
$$

Every coefficient is strictly positive for $c\ge64$. Thus $p_c>0$
on $[-1,1]$ and $Z_c>0$. In particular, if
$\mu_j=\int x^{2j}p_c(x)/Z_c\,dx$, then every finite matrix
$(\mu_{i+j+\ell})_{0\le i,j\le m}$ is strictly positive definite,
for all nonnegative $m,\ell$: its quadratic form is the integral
of $x^{2\ell}r(x^2)^2$ against a density positive on an interval.
All square-exponential moments are finite.

Define the entire source
$$
f_c(z)=Z_c^{-1}\int_{-1}^1p_c(x)\cos(x\sqrt z)\,dx.
\tag{LC406}
$$
The cosine means its entire power series in $z$. Thus $f_c(0)=1$,
$f_c(-z)$ has strictly positive coefficients, and $f_c$ has
order at most $1/2$. Riemann--Lebesgue gives $f_c(t)\to0$ for
real $t\to+\infty$.

Let
$$
B_b(z)={}_0F_1(;b;-z/4),\qquad
\kappa_c=\frac{c^2}{22(c^2-36c+504)}.
\tag{LC407}
$$
The beta integral and integration by parts give the exact SAME-source identity
$$
f_c'(z)=-\kappa_c(1-z/c)^2B_{13/2}(z).
\tag{LC408}
$$

Indeed, $k_0$ and its derivatives through order four vanish at the
support endpoints as needed. If $K_c(w)=\int k_c(x)e^{iwx}\,dx$,
then $K_c(w)=(1-w^2/c)^2K_0(w)$, while differentiating the
density transform gives $\frac{d}{dw}f_c(w^2)=-wK_c(w)/Z_c$.
The normalized $K_0$ is $B_{13/2}(w^2)$, and
$\int k_0=512/693$. This yields the displayed coefficient,
including its factor of two.

DLMF 10.21(i), 10.21.15 supplies the positive Bessel zeros and their
canonical product for order $11/2\ge0$. Consequently $B_{13/2}$
is Laguerre--Polya; multiplication by the real-rooted factor
$(1-z/c)^2$ preserves that class. Classical derivative closure
and the Jensen criterion therefore imply that
$\mathscr T_k f_c^{(h)}$ is hyperbolic for EVERY $h,k\ge1$,
on the same fixed $c$, where $J_k=\mathscr T_kf_c$,
$G_k=\mathscr T_kf_c'$, and the finite multiplier
$\mathscr T_kh=\sum_{j\le k}(k)_{\underline j}h_jt^j/k^j$
is unchanged. Its alternating, nonzero coefficients also exclude
nonpositive roots. No separate parameter is chosen for different
shifts or degrees; simplicity of all these shifted rows is not asserted.

The zero row is not forced into this class. Set
$$
H(c)=c^2Z_cf_c(c)=\int_{-1}^1c^2p_c(x)\cos(x\sqrt c)\,dx.
\tag{LC409}
$$
This extends to an entire function of $c$, because $c^2p_c$
is polynomial in $c$ and the cosine has an entire series.
It has $H(0)=4096\ne0$. Its positive real zeros are isolated,
so arbitrarily large $c$ avoid them. For every such $c$,
$$
f_c(c)\ne0,\qquad f_c'(c)=f_c''(c)=0.
\tag{LC410}
$$
If the nonconstant $f_c$ were Laguerre--Polya, its order below
one and positive $f_c(-t)$ would give a genus-zero product with
at least one positive root. Off its roots that product obeys
$$
(f_c'/f_c)'(c)=-\sum_r m_r/(c-r)^2<0.
\tag{LC411}
$$
The two vanishing derivatives instead make it zero, a contradiction.
Thus the classical Jensen criterion forces a nonhyperbolic finite
zero-shift row for every such $c$.

Moreover, as $c\to\infty$, the coefficients of $f_c$ converge
to those of $B_{11/2}$. The latter's finite zero-shift rows are
scaled $L_k^{9/2}$, with positive simple roots. For any prescribed
finite $N$, their stability supplies a threshold beyond which all
first $N$ rows of $f_c$ are also positive and simple. Choosing
one $c$ above that threshold with $H(c)\ne0$ gives a single
atomless positive source with an arbitrarily long normal prefix,
all positive-shift rows hyperbolic, and a later zero-shift defect.
This does not assert that the first defect is exactly $N+1$.

For the explicit parameter $c=64$, the probability density is
$$
\frac{45}{5248}(256x^8-448x^6+381x^4-274x^2+109),
\qquad -1\le x\le1.
\tag{LC412}
$$
It has $Z_{64}=41/9$ and $\kappa_{64}=256/3157$.
Exact rational coefficient extraction, square-free checks and
Sturm counts give $k$ positive simple roots for $1\le k\le12$,
and eleven positive simple roots for the degree-thirteen row.
Thus its first defect is thirteen, with two nonreal roots.
At the unique actual $J_{12}$ node in
$(131/2,6551/100)$, rational Sturm signs of $G_{12}$, $J_{12}'$,
$G_{12}+\frac75J_{12}'$ and $G_{12}+\frac32J_{12}'$ give
$$
-\frac32<\frac{G_{12}}{J_{12}'}<-\frac75.
\tag{LC413}
$$
The [exact source program and rational certificate](https://github.com/the-omega-institute/trureturing-experiments/tree/22e6d97d280e17e99117cbbf2e1d8457840085da/experiments/jensen-atomless-primitive)
retain the coefficient extraction, Bernstein check, square-free checks,
root counts and the four sign certificates on the same interval.
These are computed finite facts; the infinite positive-shift statement
and arbitrarily long-prefix result follow from the preceding suppliers
and argument, not from those finite counts.

The retained combination is stricter than adding a zero-frequency atom:
it preserves absolute continuity, every strictly positive moment packet,
all square-exponential moments, order at most $1/2$, Fourier decay,
every positive derivative-shift row and an arbitrarily long finite
zero-shift prefix. It does NOT preserve the actual theta density,
whole-real-line strict positivity or smoothness, theta's quantitative
Fourier decay, the actual Xi exterior, the full-growth parameter budget,
or the original moving-band witness. Therefore the actual-source
signed cofactor target remains open; the new excluded generic
repair is only "remove atoms and impose Fourier decay".

## A smooth full-support version keeps the same infinite shifts

Retain the compact primitive source, its $c\ge64$, $k_c$,
$p_c=-k_c'/x$, $Z_c$ and $f_c$ from the preceding application.
Extend $k_c$ by zero outside $[-1,1]$. It is nonnegative, even,
continuous, absolutely continuous, strictly decreasing on $(0,1)$,
and has $k_c(\pm1)=0$. Its distributional derivative is the
ordinary function $-xp_c(x)\mathbf1_{[-1,1]}(x)$, with no boundary atom.

For $a>0$, let
$$
g_a(x)=\frac{e^{-a\cosh(2x)}}{K_0(a)},\quad
\widetilde k_{c,a}=k_c*g_a,\quad
\widetilde p_{c,a}(x)=-\widetilde k_{c,a}'(x)/x,\quad
\widetilde Z_{c,a}=\int_{\mathbb R}\widetilde p_{c,a}.
\tag{LC414}
$$
Here $K_\nu$ is the Macdonald function.
The exact integral $\int_{\mathbb R}e^{-a\cosh(2x)}dx=K_0(a)$
uses the published Macdonald integral; the divisor at zero takes
its smooth even extension. This $g_a$ is a whole probability law,
not separate smoothing for different rows.

For $x>0$,
$$
-\widetilde k_{c,a}'(x)
=\int_0^1t p_c(t)\,[g_a(x-t)-g_a(x+t)]\,dt>0,
\tag{LC415}
$$
since $g_a$ is strictly decreasing in $|x|$.
At zero its extension satisfies
$$
\widetilde p_{c,a}(0)
=-2\int_0^1t p_c(t)g_a'(t)\,dt>0.
\tag{LC416}
$$
Thus $\widetilde p/\widetilde Z$ is an everywhere positive,
even, smooth, atomless probability density on the whole real line.
Normalization is finite and positive. Each finite shifted square-moment
matrix is strictly positive definite, and all square-exponential
moments exist.

For fixed $c,a$, its tails obey
$$
\widetilde p_{c,a}(x)
\le C_{c,a}(1+e^{2|x|})
\exp[-(a/(2e^2))e^{2|x|}]
\quad(|x|\ge2).
\tag{LC417}
$$
This follows directly from $|t|\le1$,
$\cosh2(x-t)\ge e^{2(|x|-1)}/2$, the bound for $g_a'$,
and division by $|x|$. In particular, when $a>2\pi e^2$,
one may absorb the extra $e^{2|x|}$ in the stronger exponential
to obtain an upper tail $C_{c,a}\exp[-\pi e^{2|x|}]$.
This is a theta-scale upper tail, not equality with its actual density.

Define
$$
\widetilde f_{c,a}(z)
=\widetilde Z_{c,a}^{-1}\int_{\mathbb R}
\widetilde p_{c,a}(x)\cos(x\sqrt z)\,dx,\qquad
D_a(z)=\frac{K_{i\sqrt z/2}(a)}{K_0(a)}.
\tag{LC418}
$$
Both are entire in $z$, using the even Fourier power series.
The exact convolution/integration-by-parts calculation gives
$$
\widetilde f_{c,a}'(z)
=-\widetilde\kappa_{c,a}(1-z/c)^2B_{13/2}(z)D_a(z),
\qquad
\widetilde\kappa_{c,a}
=\frac{512/693}{2\widetilde Z_{c,a}}>0.
\tag{LC419}
$$

The classical Macdonald order-zero supplier is reused with argument
$a>0$ and order $i\sqrt z/2$: Sasaki, arXiv:1611.02467v2,
§2.1 and Theorem 3.1, (41), through the Dirichlet exponential
Schrödinger eigenvalue correspondence; Paris, arXiv:2108.01447v2,
(1.1) records the integral normalization. The Dirichlet spectrum
is positive and simple. Every complex order zero corresponds to
that same finite-norm eigenfunction, so its spectral square must
be positive real; this excludes nonreal $z$, not merely produces
a list of real zeros.
Explicitly, for any complex $K_\alpha(a)=0$, put
$y(s)=K_\alpha(ae^s)$. The reused Bessel equation and fixed-order
decay give a nonzero finite-norm Dirichlet eigenfunction. Integration
against its conjugate gives
$$
-\alpha^2=
\frac{\int_0^\infty(|y'|^2+a^2e^{2s}|y|^2)\,ds}
{\int_0^\infty|y|^2\,ds}>a^2.
\tag{LC420}
$$
For $D_a(z)$, $\alpha=i\sqrt z/2$, so $z=4(-\alpha^2)>0$.
This all-zero energy implication is distinct from Theorem 3.1's
assertion of infinitely many imaginary-order zeros.
 Superexponential decay bounds the square-variable
growth by $\exp[O(\sqrt{|z|}\log(|z|+2))]$, hence order at most $1/2$.
The nonzero normalized $D_a$ therefore has the genus-zero product
on its positive zeros and is Laguerre--Polya. These are the
source's classical spectral/Fourier properties, not a new
Hilbert--Pólya construction for Xi.

The product in the exact derivative is consequently Laguerre--Polya.
Derivative closure and the classical Jensen criterion give
$\mathscr T_k\widetilde f_{c,a}^{(h)}$ hyperbolic simultaneously
for every $h,k\ge1$. The smoothed source still has strictly alternating
nonzero coefficients. Its square-variable order is at most $1/2$.

There is also exponential Fourier decay. For fixed
$0<\eta<\pi/4$, shifting the contour of
$\widetilde p_{c,a}$ by $i\eta$ is justified: its possible
division singularity at zero is removable, $\cos(2\eta)>0$,
and the whole shifted density has integrable superexponential tails.
Thus
$$
|\widetilde f_{c,a}(w^2)|\le C_{c,a,\eta}e^{-\eta|w|}
\quad(w\in\mathbb R).
\tag{LC421}
$$
The exact critical rate $\pi/4$, its prefactor, lower asymptotics
and the theta modular identity are not asserted.

As $a\to\infty$, $g_a$ is an approximate identity and tends
to the point mass at zero. The resulting unnormalized density
converges locally away from the two original support endpoints;
its total mass and every fixed even moment converge to those of
$p_c$. One way to justify total-mass convergence without division
at zero is
$$
\int_{\mathbb R}\frac{-k'(x)}x\,dx
=2\int_0^\infty\frac{k(0)-k(x)}{x^2}\,dx.
\tag{LC422}
$$
Apply this to $k_c*g_a$, using a uniform second-derivative bound
near zero and the uniformly bounded $k_c$ elsewhere. Fixed moments
of positive order follow directly by integration by parts:
$\int x^{2j}(-k'/x)=(2j-1)\int x^{2j-2}k$.
For all $a\ge A>0$, the shifted compact-support convolution admits
a superexponential tail majorant uniform in $a$. It gives locally
uniform convergence of the transforms in $z$, including their
normalization, as $a\to\infty$.

Choose first a fixed $c$ for which the compact source has an arbitrary
prescribed number of initial simple positive rows and $f_c(c)\ne0$,
as supplied above. Then choose one sufficiently large finite $a$.
Coefficient/root stability retains those rows, and
$\widetilde f_{c,a}(c)\ne0$. The same exact derivative still gives
$\widetilde f'(c)=\widetilde f''(c)=0$, so the strict
genus-zero logarithmic derivative again excludes Laguerre--Polya
membership of the zero row. A later finite row must be nonhyperbolic.
No first-defect index is inferred merely from this existence argument.

For the compact parameter $c=64$, the preceding finite Sturm
certificate gives twelve simple positive initial rows, a simple
degree-thirteen defect and a simple actual $J_{12}$ node with
$-3/2<G_{12}/J_{12}'<-7/5$.
All these open finite conditions persist at ONE sufficiently large
finite $a$, including that actual moving root and its same-source
response. Hence there also exists a smooth everywhere positive,
full-support, atomless, theta-upper-tail source with exactly this
finite first-defect pattern and a negative actual response ratio,
while every positive shift remains hyperbolic.
No explicit finite $a$ threshold or numerical smooth-source
certificate is claimed.

This combined construction rules out the generic repair that adds
whole-real-line positivity/smoothness, absence of atoms, all
square-exponential moments, theta-scale upper tails, every subcritical
Fourier exponential-decay rate, all shifted moment positivity and all
positive-shift hyperbolicity to a long zero-row prefix. It does NOT
preserve the exact theta density, its modular/differential identity,
the actual Xi exterior, the original full-growth budget or the required
moving-band witness. The actual-source cofactor sign and the FIB arithmetic bridge remain unresolved. Ordinary source
applications and existence continuity are distinguished from the
finite exact compact-source computations; no Lean or priority claim
is made.

## Exact theta testing and the limit of a linear positive lift

The original source remains
$F(z)=\Xi(\sqrt z)/\Xi(0)$ and
$dP_\Phi(x)=\Phi(x)\,dx/\Xi(0)$ from Romik (1.6)--(1.11).
Use $\mathbb E=\mathbb E_\Phi$ and define, on this same full source,

$$
h(x)=-x\Phi'(x)/\Phi(x),\quad
k(x)=\Phi''(x)/\Phi(x),\quad
\tau(x)=\frac{\int_{|x|}^\infty y\Phi(y)\,dy}{\Phi(x)}.
\tag{LC423}
$$

For the unchanged $n\ge1,t>0,\mathscr T_n$, let

$$
B_{n,t}(x)=
\sum_{j=0}^n\frac{(-1)^j(n)_{\underline j}}{n^j(2j)!}t^jx^{2j}
={}_1F_1(-n;1/2;tx^2/(4n)).
\tag{LC424}
$$

Finite coefficient extraction, Fubini and integration by parts give

$$
J_n(t)=\mathbb EB_{n,t},\quad
G_n(t)=-\tfrac12\mathbb E[\tau B_{n,t}],\quad
2tJ_n'(t)=\mathbb E[(h-1)B_{n,t}].
\tag{LC425}
$$

Indeed
$\mathbb E[\tau X^{2j}]=\mathbb E[X^{2j+2}]/(2j+1)$;
combine this with
$(j+1)/(2j+2)!=1/[2(2j+1)(2j)!]$ for $G_n$.
Also $x\partial_xB=2t\partial_tB$.
These identities use $G_n=\mathscr T_nF'$, not $G_n=J_n'$.
The exact Laguerre differential equation, with
$\alpha_t=t/(2n)$, is
$B''-\alpha_t xB'+tB=0$.
At an actual node $\mathbb EB=0$, it yields
$\mathbb E[(k-\alpha_t h)B]=0$, and

$$
J_n'(t)G_n(t)
=-\frac1{4t}\mathbb E[hB_{n,t}]\mathbb E[\tau B_{n,t}].
\tag{LC426}
$$

All boundary terms vanish by the original theta tail. This is an
exact parameter correspondence: $\alpha_t=(t/T^2)\rho^2/(2\nu)$
in the existing local height variables. At the real actual nodes of
LC378, its signed cofactor product is precisely the last expression
divided by $\widehat H(t)^2$. No exterior, multiplicity, nonreal
core zero or response is discarded. The representation itself pays
no new sign bound.

It does, however, permit a source-faithful test of a proposed *linear*
positive lift. For any fixed finite $\alpha>0$, let

$$
\mathcal V_\alpha=
\{b\in L^2_{\mathrm{even}}(P_\Phi;\mathbb R):
\mathbb Eb=0,\ \mathbb E[(k-\alpha h)b]=0\},
\quad
\mathcal Q_\Phi(b)=-\mathbb E[hb]\mathbb E[\tau b].
\tag{LC427}
$$

The form $\mathcal Q_\Phi$ on this actual-source space has both
strictly positive and strictly negative directions. To see this,
the complete original series and its first-summand tail give

$$
h(x)\sim2\pi xe^{2x},\qquad
k(x)\sim4\pi^2e^{4x},\qquad
\tau(x)\sim x/(2\pi e^{2x})\to0
\quad(x\to+\infty).
\tag{LC428}
$$

For the first two expressions, differentiate the normally convergent
original theta series, retaining the exponentially smaller summands;
do not differentiate an unbounded asymptotic remainder. For the
third, compare the tail integral with
$x\Phi(x)/(2\pi e^{2x})$ by the derivative-ratio limit.
The same tail shows these three functions belong to $L^2(P_\Phi)$.
They are smooth, $\tau>0$, and
$1,h,k,\tau$ are linearly independent: successively compare the
$e^{4x}$, $xe^{2x}$, constant and vanishing positive terms.
Almost-everywhere equality here becomes pointwise equality because
the actual density is positive and the functions are continuous.

Let $P_\alpha$ be orthogonal projection onto $\mathcal V_\alpha$,
$u=P_\alpha h$, $v=P_\alpha\tau$. Independence implies
$u,v$ are nonzero and independent: any relation would put
a combination of $h,\tau$ in
$\operatorname{span}\{1,k-\alpha h\}$.
Set $\zeta=\langle u,v\rangle/(\|u\|\|v\|)\in(-1,1)$ and
$b_\pm=u/\|u\|\pm v/\|v\|$. Then

$$
\mathcal Q_\Phi(b_+)=-\|u\|\|v\|(1+\zeta)^2<0,\qquad
\mathcal Q_\Phi(b_-)=\|u\|\|v\|(1-\zeta)^2>0.
\tag{LC429}
$$

Thus no linear lifting $L$ and positive operator $A$ can
represent this exact form as
$\langle Lb,ALb\rangle$ for *every*
$b\in\mathcal V_\alpha$. The common kernel of the two response
functionals inside this infinite-dimensional space also contains
nonzero vectors. This stronger linear relaxation supplies neither
strict sign nor common-zero exclusion.

These are classical integration, Laguerre and projection suppliers
applied to the actual theta source. The added inference excludes only
the proposed lift on the whole linear root-and-curvature constraint
space. It is not a negative actual Jensen-node witness: the displayed
$b_+$ need not be $B_{n,t}$ or satisfy its full differential
equation/coefficient recurrence. Those nonlinear actual-test
restrictions and all previous-row real-root conditions must still
be used. No implication about the sign on those actual tests is
inferred from indefiniteness of their larger containing space.

The same first-defect source, moving-band localization, actual
cofactor/common-zero control and Robin's complete same-clock signed
response remain unpaid. No Lean, original-source node counterexample,
mathematical-priority, RH or strict all-integer Robin claim is made.
