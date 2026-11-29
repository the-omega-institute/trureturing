---
bibkey: trureturing2026pricegapconvexityactualcontactsetexcludes
authors: trureturing research synthesis
year: 2026
title: "The actual contact set excludes primes and pays both energy bulk terms"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#the-actual-contact-set-excludes-primes-and-pays-both-energy-bulk-terms
claim: "Repository applications beginning with the actual contact set excludes primes and pays both energy bulk terms. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](trureturing2026pricegapconvexity.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#the-actual-contact-set-excludes-primes-and-pays-both-energy-bulk-terms) records these sections in their original setting.

## The actual contact set excludes primes and pays both energy bulk terms

Reuse PG1, CQ1, AO5--AO6 and FCT1--FCT5 on their original conditional
RH-failure source, every original full window and maximizing tie, and
every originally fixed $1-\Theta<\eta<1/2$, including $\Theta=1$.
Keep the complete future account $\mathsf H=sJ$,
$J(x)=\int_x^\infty E(v)k(v)dv$, and the original positive compensation
parameter unchanged. This is a `repo-derived` paper application of the
existing integer-competitor interface, finite Stieltjes integration by
parts and the already used bounded-variation quadrature. It asserts no
new generic theorem, literature priority or Lean/kernel verification.

### Every active real clock avoids the first-prime measure

Suppose an original active core $u$ at a real parameter $t$ has total
clock $A=t+\log u=q$ prime. PG1 gives $q>11$, $q\le R_X$ and
$u=N_q^{\rm str}$. Its first $q$-layer reward per logarithmic mass is
strictly below $\lambda(q)$, since
$\log(1+1/q)<1/q$. Thus $q\nmid u$. PG1's existing headroom makes
$uq$ a literal legal competitor in the same finite core domain.
But its objective cost satisfies exactly

$$
f(q+\log q)-f(q)
=\log\left(1+\frac{\log(1+\log q/q)}{\log q}\right)
<\log(1+1/q)=W(uq)-W(u),
$$

by $\log(1+y)<y$ for $y>0$. Hence $\Phi_t(uq)>\Phi_t(u)$,
a contradiction. This argument treats every original real parameter
and every active tie, including all trace endpoints. Consequently,
with $\vartheta$ the first-power Chebyshev function,

$$
\boxed{D_X\cap\mathbb P=\varnothing,\qquad
\int_{D_X}g\,d\vartheta=0.}
\tag{CE1}
$$

The second equality holds for every real-valued test $g$ on this finite
range. It is an exact source selection constraint, not a statement
that $D_X$ has zero Lebesgue measure or that proper prime powers are
excluded. Real $t$ remains an interpolation parameter; $e^t$ is not
reclassified as an original prime label.

### Keep the exact boundary and proper-prime-power pairing

CQ1 makes $D_X$ a finite union of intervals, possibly with isolated
trace points. For Stieltjes integrals choose the half-open representative
$D_X^*=\bigcup_j(r_j,z_j]$ of its positive-length components. This
leaves $\int_{D_X}\mathsf H(x)dx$ unchanged. Keep this representative
explicitly at every proper-prime-power endpoint; no equality between
atom sums for different endpoint conventions is assumed.

The complete $\mathsf H$ is continuous and locally absolutely
continuous, whereas $E=x-\psi$ is right-continuous and locally of
bounded variation. Since $J'=-Ek$ almost everywhere, finite integration
by parts on each $(r_j,z_j]$ gives

$$
\int_{(r_j,z_j]}\mathsf H\,dE
=[E\mathsf H]_{r_j}^{z_j}
-\int_{r_j}^{z_j}\frac{s'}sE\mathsf H\,dx
+\int_{r_j}^{z_j}skE^2\,dx.
$$

Define the actual signed component boundary sum, proper-power pairing
and two bulk terms by

$$
\begin{aligned}
B_D&=\sum_j[E\mathsf H]_{r_j}^{z_j},&
C_D^{\rm pp}&=\sum_{\substack{p^k\in D_X^*\\k\ge2}}
 (\log p)\mathsf H(p^k),\\
M_D&=\int_{D_X}\frac{s'}sE\mathsf H\,dx,&
Q_D&=\int_{D_X}skE^2\,dx\ge0.
\end{aligned}
$$

Using $dE=dx-d\psi$ and CE1, with every proper power retained, yields

$$
\boxed{\mathcal I_X^H=B_D+C_D^{\rm pp}-M_D+Q_D.}
\tag{CE2}
$$

All occurrences of $\mathsf H$, including those at atoms and component
endpoints, retain their original infinite future integral.

### The same source pays both bulk terms relatively

Put $S_H=\mathcal H_X^B$, $b_X=\min_tB(t)$ and
$\epsilon_X^{\rm en}=\rho_X+b_X^{-1/2}\to0$, where
$\rho_X=\sup_t t/B(t)\to0$ on the whole real window as in PE2.
The original uniform floor and all-choice ordering supply $b_X\to\infty$;
no clock-ratio ceiling or bounded $S_H/(M_XL_X)$ is imposed.

Absolute value does not increase variation. Apply FCT4's existing
quadrature to $|\mathsf H|$ composed with the same tagged monotone
selector. FCT2--FCT3 give positivity only at the original labels,
which is sufficient for

$$
\int_{D_X}|\mathsf H|dx
=\sum_{i<m}\delta_i\mathsf H(A_i)+o(1)\sim S_H.
$$

For $h(t)=t/\sqrt{B(t)}$, monotonicity of the finite step function $B$
gives tagged variation at most $(2t_m+L_X)/\sqrt{b_X}$.
The original mesh $\varepsilon_X^{\rm lab}\le e^{-5\ell_X/12}$ and
$t_m\le2\ell_X$ therefore pay its quadrature as well. FCT2's same
coercivity gives

$$
\int_{t_0}^{t_m}\frac{t}{\sqrt{B(t)}}dt
=\sum_{i<m}\delta_i\frac{t_i}{\sqrt{B_i}}+o(1)\ll S_H,
\qquad L_X\ll S_H/M_X=o(S_H).
\tag{CE3}
$$

The absolute-value quadrature in this argument does not infer a sign
at every real point or proper-power atom.
For almost every $x=A(t)\in D_X$, reuse exactly
$E(x)=t+Q(x)$, $|Q(x)|\le H_Q\sqrt x$ and $A/B\to1$.
Since $s'/s=1/(2x)+1/(x\log x)$ and $s_xk(x)\le2x^{-3/2}$,

$$
\left|\frac{s'}sE\right|\ll\epsilon_X^{\rm en},
\qquad
0\le s_xk(x)E(x)^2
\ll\frac{t^2}{B^{3/2}}+\frac1{\sqrt B}
\ll\epsilon_X^{\rm en}\left(\frac t{\sqrt B}+1\right).
\tag{CE4}
$$

The exact visited-set pushforward, CE3 and absolute-value quadrature
now pay both complete bulk terms:

$$
\boxed{|M_D|+Q_D\ll\epsilon_X^{\rm en}S_H=o(S_H).}
\tag{CE5}
$$

In particular the positive square term was estimated, rather than
dropped from an upper comparison. CE2 and FCT4 give

$$
\boxed{\frac{|\mathcal I_X^H-B_D-C_D^{\rm pp}|}{S_H}\longrightarrow0,
\qquad
\frac{B_D+C_D^{\rm pp}}{\mathcal I_X^H}\longrightarrow1.}
\tag{CE6}
$$

CE1 supplies actual arithmetic information about the selected set;
CE5 pays both bulk components on that same source. Neither asserts
absolute $o(M_XL_X)$ error. Every component boundary and the proper-power
pairing in CE6 still need their joint signed upper estimate, with no
separate sign assigned to either term. The original FH weighted
first-prime test uses its different nonlocal weight and remains unpaid;
CE1 must not be substituted for a bound on that test. The original
compensated $G_a$, DR baseline/exterior account and its strict upper
obligation retain their stated scopes. No favorable cofinal sequence,
all-integer Robin inequality or RH proof is supplied.


## The proper-power pairing and stock boundary have a vanishing joint remainder

Reuse CE1--CE6 on their entire original conditional RH-failure source:
every original full window and active tie, every originally fixed
$1-\Theta<\eta<1/2$, including $\Theta=1$, and the complete future
$\mathsf H=s\int_x^\infty Ek$. Keep the original positive compensation
parameter unchanged. The estimate below is a `repo-derived` application
of the already used finite Stieltjes identity to the actual stock error;
it asserts no new generic theorem, literature priority or Lean verification.

### Keep the same stock and the same proper-power endpoint atoms

Use exactly CE2's representative $D_X^*=\bigcup_j(r_j,z_j]$. By
PG1 and PG9, $K$ is constant on every closed positive-length component,
including its actual trace endpoints. On each such component put

$$
Q=K-\psi,\qquad \tau(x)=x-K(x),\qquad
B_Q=\sum_j[Q\mathsf H]_{r_j}^{z_j},\qquad
B_\tau=\sum_j[\tau\mathsf H]_{r_j}^{z_j}.
$$

At each actual trace endpoint, $\tau$ is the original real source
parameter. In particular no endpoint value is replaced by a free clock
or an independently selected trace. The same $C_D^{\rm pp}$ from CE2
retains all proper-prime-power atoms in this explicit half-open set.

On each component $Q$ is right-continuous and locally of bounded
variation, with $dQ=-d\psi$. Since $\mathsf H$ is continuous and locally
absolutely continuous, finite Stieltjes integration by parts and CE1 give

$$
\begin{aligned}
B_Q
&=\int_{D_X^*}\mathsf H\,dQ+
  \int_{D_X}Q\mathsf H'\,dx\\
&=-C_D^{\rm pp}+\int_{D_X}Q\mathsf H'\,dx.
\end{aligned}
$$

Thus the exact joint identity, with the same endpoints on both sides, is

$$
\boxed{B_Q+C_D^{\rm pp}=\int_{D_X}Q\mathsf H'\,dx,
\qquad B_D=B_\tau+B_Q.}
\tag{SB1}
$$

### The original stock error controls this joint component

The complete future derivative is
$\mathsf H'=(s'/s)\mathsf H-skE$ almost everywhere. Reuse CE4's
$Q(x)=O(\sqrt x)$, $E(A(t))=t+Q(A(t))$, $A/B\to1$ and
$sk\ll x^{-3/2}$. For almost every $x=A(t)\in D_X$ these give

$$
|Q\mathsf H'|(A(t))
\ll\frac{|\mathsf H(A(t))|}{\sqrt{B(t)}}
   +\frac{t}{B(t)}+\frac1{\sqrt{B(t)}}.
$$

Use the same $b_X$, $\rho_X$ and
$\epsilon_X^{\rm en}=\rho_X+b_X^{-1/2}\to0$ as CE3--CE5.
The exact pushforward $A_\#dt=\mathbf1_{D_X}dx$ and the existing
bounds $\int_{D_X}|\mathsf H|dx\sim S_H$ and
$L_X\ll S_H/M_X$ now yield

$$
\boxed{\begin{aligned}
|B_Q+C_D^{\rm pp}|
&\ll b_X^{-1/2}S_H+\epsilon_X^{\rm en}L_X\\
&\ll\left(b_X^{-1/2}+
       \frac{\epsilon_X^{\rm en}}{M_X}\right)S_H=o(S_H).
\end{aligned}}
\tag{SB2}
$$

This bounds the proper-power and stock-boundary combination. This joint
estimate alone neither bounds the terms separately in absolute value nor
assigns either sign.
Every proper-power endpoint atom and the infinite future of every
$\mathsf H$ remain. No bound on $S_H/(M_XL_X)$ is imposed.

Combining SB1--SB2 with CE2 and CE5 gives the consequence

$$
\boxed{\begin{aligned}
|\mathcal I_X^H-B_\tau|
&\ll\left(\epsilon_X^{\rm en}+b_X^{-1/2}+
       \frac{\epsilon_X^{\rm en}}{M_X}\right)S_H=o(S_H),\\
\frac{B_\tau}{\mathcal I_X^H}&\longrightarrow1.
\end{aligned}}
\tag{SB3}
$$

SB2 supplies the quantitative joint remainder; SB3 is its consequence,
not an independent signed upper estimate or a new criterion. The actual
lag boundary $B_\tau$ still requires a strict signed upper on the
original qualifying source. These errors are relative to $S_H$, not
absolute $o(M_XL_X)$. The original nonlocal FH first-prime test remains
unpaid. No favorable cofinal sequence, equality with compensated $G_a$,
strict all-integer Robin inequality or RH proof is supplied.


## Original compensation pays a one-sided actual lag-boundary transfer

Keep the original conditional RH-failure source, every full window and
maximizing tie, every originally fixed $1-\Theta<\eta<1/2$ including
$\Theta=1$, and the original fixed $a>0$. Reuse PG1/PG9, PE2,
CQ5, FCT2--FCT4 and CE/SB on their stated domains. The complete future
$\mathsf H$ and CE2's explicit half-open representative $D_X^*$ remain
unchanged. This `repo-derived` paper application uses the existing
bounded-variation quadrature and finite component integration by parts;
it asserts no new generic theorem, literature priority or Lean verification.

### The original positive labels pay the integrated negative response

Write $\mathsf H_-(x)=\max\{-\mathsf H(x),0\}$ and

$$
q_X=\varepsilon_X^{\rm lab}\sqrt{R_X}\log(eR_X)=o(1).
$$

FCT4 retains the absolute $O(q_X)$ quadrature allowance, in addition
to its displayed relative comparisons. The negative-part map is
$1$-Lipschitz, so $\operatorname{Var}(\mathsf H_-)$ is at most
$\operatorname{Var}(\mathsf H)$. FCT2--FCT3 give
$\mathsf H_-(A_i)=0$ at every original label and allowed tie beyond
one common start. Apply that same tagged monotone-selector quadrature
and the exact visited-set pushforward to obtain

$$
\boxed{N_X:=\int_{D_X}\mathsf H_-(x)dx=O(q_X)=o(1).}
\tag{SB4}
$$

This is an integrated sign estimate. It does not assert pointwise
positivity at every real clock, proper-power atom or trace endpoint.
The mesh and coarse clock ceiling are exactly those already used in FCT4.

### Bound the lag-boundary error in one direction before taking a norm

On each original positive-length component, $\tau=x-K(x)$ is the
actual source parameter, with $\tau'=1$. Its endpoints and $B_\tau$
are exactly those of SB1. Using the complete derivative
$\mathsf H'=(s'/s)\mathsf H-skE$ gives the exact finite identity

$$
\mathcal I_X^H-B_\tau
=-\int_{D_X}\tau\frac{s'}s\mathsf H\,dx
 +\int_{D_X}\tau skE\,dx.
$$

The first coefficient is nonnegative and at most $C\rho_X$, where
$\rho_X=\sup_t t/B(t)\to0$. Hence its upper contribution is at most
$C\rho_XN_X$. For the other term, reuse $E(A(t))=t+Q(A(t))$,
$|Q(x)|\le H_Q\sqrt x$, $A/B\to1$ and $sk\ll x^{-3/2}$:

$$
\int_{D_X}\tau skE\,dx
\ll\int_{t_0}^{t_m}\left(\frac{t^2}{B(t)^{3/2}}+
                              \frac{t}{B(t)}\right)dt.
$$

Retain the original nonnegative credit

$$
V_X^K=\int_{t_0}^{t_m}\frac{\Delta(A(t))}{\sqrt{B(t)}}dt,
\qquad \Delta(A)=B-K(B)\ge0.
$$

PE2's existing two-case estimate bounds $t^2/B^{3/2}$ by one when
$t\le B^{3/4}$, and otherwise by
$(200/9)\rho_X\Delta(A)/\sqrt B$. Also
$\int t/B\,dt\le\rho_XL_X$. Thus, for a fixed source constant $C$,

$$
\boxed{\mathcal I_X^H
\le B_\tau+C\rho_XV_X^K+O(L_X)+O(\rho_Xq_X).}
\tag{SB5}
$$

This one-sided error bound imposes no ceiling on $S_H/(M_XL_X)$ or
$V_X^K/(M_XL_X)$. It does not replace SB3's distinct two-sided,
source-relative comparison by an absolute norm bound.

### Consume the original compensation once

Keep CQ5's original continuous account
$\mathcal J_X=\int_{t_0}^{t_m}G_a(B(t))dt$. PE2, with any fixed
$0<\epsilon<a$, says

$$
G_a(B(t))\le\frac{s_{B(t)}}{s_{A(t)}}\mathsf H(A(t))
 -(a-\epsilon)\frac{\Delta(A(t))}{\sqrt{B(t)}}+C_\epsilon.
$$

For $0<q\le1$, $q\mathsf H\le\mathsf H+\mathsf H_-$ for either
sign of $\mathsf H$. Since $s_B/s_A\le1$, SB4 and the same exact
pushforward therefore give

$$
\boxed{\mathcal J_X
\le\mathcal I_X^H-(a-\epsilon)V_X^K+O_\epsilon(L_X)+O(q_X).}
\tag{SB6}
$$

Combining SB5 and SB6 retains the correction to the credit coefficient:

$$
\boxed{\mathcal J_X
\le B_\tau-(a-\epsilon-C\rho_X)V_X^K
       +O_\epsilon(L_X)+O(q_X).}
\tag{SB7}
$$

No boundedness of the normalized credit is used to discard that correction.
For a fixed fraction, take $\epsilon=a/4$ and enlarge the common start
until $C\rho_X\le a/4$. CQ5 then transports this bound to every
original allowed tie assignment $\mathcal T$:

$$
\boxed{\begin{aligned}
\mathcal J_X&\le B_\tau-\frac a2V_X^K+O_a(L_X)+o(1),\\
\mathcal G_{X,\mathcal T}
&\le B_\tau-\frac a2V_X^K+O_a(L_X)+o(1).
\end{aligned}}
\tag{SB8}
$$

Because $M_X\to\infty$, the uncredited allowance in SB8 is absolute
$o(M_XL_X)$. The compensation is the existing fixed source credit;
this account and DR/BV/LC do not provide two independently spendable
copies of it. All original proper powers, gaps, ties, trace conventions
and infinite future endpoints remain.

SB4--SB8 pay the one-sided original compensated-source-to-boundary
transfer without a ceiling on its complete response. They do not extend
WRC's two-sided $G_a$ transport beyond its stated $\eta<13/30$ range,
identify $G_a$ with $\mathsf H$, or pay the nonlocal FH first-prime test.
The same-source signed boundary-minus-credit still needs its strict
upper against the original lower margin. No favorable cofinal sequence,
strict all-integer Robin inequality or RH proof is supplied.


## All real active contacts control the proper-power atom signs

Keep the original conditional RH-failure source, every full window and
active tie, and every originally fixed $1-\Theta<\eta<1/2$, including
$\Theta=1$. Reuse N1--N2, PG1/PG9, FCT1 and CE2's actual half-open
representative. The complete future $\mathsf H$, all proper powers and
trace endpoints remain. This `repo-derived` paper application uses the
existing unrestricted pressure and reserve identities; it asserts no
new generic theorem, literature priority or Lean verification.

### The endpoint envelope supplies height at every real parameter

Use the same finite integer-core envelope $V_X(t)$ from PG1, and put
$c_m=\log(1+1/p_m)\le e^{-\ell_X}$. N1--N2's exact correspondence
at the original right boundary gives

$$
V_X(t_m)=F(N_{p_m}^{\rm mult})-c_m
\ge\gamma+\frac d2X^{-\eta}-c_m.
$$

Every $\Phi_t(u)=W(u)-f(t+\log u)$ decreases in $t$, so its finite
maximum decreases as well. Consequently every real parameter in the
same window and every active tie satisfy

$$
\boxed{V_X(t)-\gamma\ge h_X^{\rm env}:=
\frac d2X^{-\eta}-c_m>0,
\qquad h_X^{\rm env}X^\eta\longrightarrow d/2.}
\tag{APC1}
$$

Real $t$ is still an interpolation parameter; $e^t$ is not asserted to
be a prime label or an additional integer source.

### Apply the existing pressure formula at the actual total clock

Write $R_{\rm pp}(x)$ for the unrestricted reserve $R(x)$ in
[GAK29/GAK38 and AVB32--AVB34](../ArithSums/nicolas2025comparison.md),
distinct from the source-window ceiling. Reuse its full-real positivity
and zero-at-infinity normalization. In particular, AVB33 and the existing
full-real $Q(x)=(\sqrt2-1)\sqrt x+o(\sqrt x)$ give
$R_{\rm pp}(x)=\int_x^\infty Q(v)w(v)dv>0$ eventually.
Uniform source escape pays this real start; no numeric witness start
is asserted.

For any real active core put $B=\log u$ and $A=B+t$ as before.
PG1 gives $u=N_A^{\rm str}$, so the unrestricted pressure at
$\lambda(A)$ is $W(u)-\lambda(A)B$. The existing pressure and tail
identities, with every reference atom retained, therefore give inside
this application

$$
\begin{aligned}
\frac{\mathsf H(A)}{s_A}=-I_\psi(A)
&=V_X(t)-\gamma+R_{\rm pp}(A)+t\lambda(A),\\
\mathsf H(A)
&=s_A[V_X(t)-\gamma+R_{\rm pp}(A)]+\frac t{\sqrt A}.
\end{aligned}
$$

The zero pressure defect is at $A$; the different own-price defect
at $B$ has not been set to zero. This uses the existing pressure-margin
identity, without extending CR43 or the compensated WRC transport.
APC1 now yields, uniformly over every real active tie and trace endpoint,

$$
\boxed{\mathsf H(A)\ge
h_X^{\rm env}\sqrt A\log A+\frac t{\sqrt A}>0.}
\tag{APC2}
$$

FCT2's existing scalar coercivity applies directly at $A$. Indeed
$t\ge\ell_X=(d/8)X^{1-\eta}\log X$. If $A/X\to0$, the lag term
in APC2 divided by $M_X$ diverges; if $A/X\to\infty$, its height term
diverges. On a compact positive range of $z=A/X$,
$\log A/\log X\to1$, and

$$
\frac d2\sqrt z+\frac d8\frac1{\sqrt z}\ge\frac d2.
$$

Thus for every fixed $\epsilon>0$, beyond one common original source
start,

$$
\boxed{\mathsf H(A)\ge(d/2-\epsilon)M_X,
\qquad \frac d2X^{-\eta}s_A+\frac t{\sqrt A}+1
\ll\mathsf H(A).}
\tag{APC3}
$$

These bounds hold at all real active clocks, including unsampled
contacts and all active cores at a multiple tie. They give no sign on
skipped open gaps or inactive clocks, and no uniformity as
$\eta\uparrow1/2$ is asserted.

### Keep the actual proper-power atoms in the signed boundary account

Use exactly $D_X^*=\bigcup_j(r_j,z_j]$ from CE2/SB1. Every point in
these components, including its retained trace endpoints, has its
actual active core by PG1/PG9. APC3 therefore applies at every retained
proper power. Define its complete unweighted mass only for this account:

$$
Z_X^{\rm pp}=\sum_{\substack{q^k\in D_X^*\\k\ge2}}\log q\ge0.
$$

For every fixed $0<\epsilon<d/2$, the existing pairing satisfies

$$
\boxed{C_D^{\rm pp}\ge(d/2-\epsilon)M_XZ_X^{\rm pp}\ge0.}
\tag{APC4}
$$

All powers, multiplicities and the actual half-open endpoint atoms
remain. No positive occupancy or lower count of these atoms is asserted;
the sum can be empty. SB1--SB2 then supply the separate one-sided
stock-boundary constraint, for a fixed existing SB2 constant $C_{\rm SB}$,

$$
\boxed{B_Q\le C_{\rm SB}
\left(b_X^{-1/2}+\frac{\epsilon_X^{\rm en}}{M_X}\right)S_H
 -(d/2-\epsilon)M_XZ_X^{\rm pp}.}
\tag{APC5}
$$

This does not assign a sign to $B_Q$, or bound either term in absolute
value. APC5 uses SB2's source-relative allowance; that estimate alone
does not give an absolute $o(M_XL_X)$ bound. On the same actual contacts $\mathsf H_-=0$, so
SB4's integrated allowance can also be replaced by zero there. That
simplification supplies no additional credit or improvement of SB8's
already paid target scale.

APC1--APC5 supply pointwise contact coercivity and an actual proper-power
atom sign, using the endpoint envelope and exact pressure correspondence.
They do not pay the complete $B_D+C_D^{\rm pp}$ or boundary-minus-credit
strict upper, the original nonlocal FH first-prime test, all-integer
Robin or RH. Every original source condition and the single-use
compensation remain.


## The stock-boundary and proper-power remainder has an absolute payment

Keep SB1 and APC1--APC5 on the original conditional RH-failure source,
every full window and allowed tie, and every originally fixed
$1-\Theta<\eta<1/2$, including $\Theta=1$. Use exactly the same
$D_X^*=\bigcup_j(r_j,z_j]$, complete future $\mathsf H$, proper-power
atoms and trace endpoints. This `repo-derived` paper application reuses
CQ4's full-integral majorant and the existing source derivative. It
asserts no new generic estimate, literature priority or Lean verification.

### Use the existing full-integral majorant before taking a source norm

CQ4 already evaluates the complete improper-integral majorant from the
unconditional coarse PNT input. Apply that existing bound, without the
local compensation, at the real clock $x=A(t)$:

$$
|\mathsf H(x)|\le C_{\rm PNT}\sqrt x
\left[\frac1{2\log x}+\frac1{3\log^2x}\right].
$$

Its input $|E(v)|\le C_{\rm PNT}v/\log^2v$ holds for every future
$v\ge x$ after the same real start. No horizon truncation or bound on
$\mathsf H/M_X$ or $S_H/(M_XL_X)$ is used.

Use the complete derivative from SB1--SB2 and its exact coefficients:

$$
\mathsf H'=\frac{s'}s\mathsf H-skE,
\qquad \frac{s'}s=\frac1{2x}+\frac1{x\log x},
\qquad s_xk(x)=\frac{1+1/\log x}{x^{3/2}}.
$$

On every actual visited branch, the existing full-real bound
$|Q(x)|\le H_Q\sqrt x$ and identities $x=A(t)=B(t)+t$,
$E(A(t))=t+Q(A(t))$ therefore give almost everywhere

$$
|Q(x)\mathsf H'(x)|
\le C\left[\frac1{\log x}+\frac t x+\frac1{\sqrt x}\right]
\le C\omega_X,
\qquad
\omega_X:=\frac1{\log b_X}+\rho_X+b_X^{-1/2}\longrightarrow0.
$$

Here $b_X=\min_tB(t)$ and $\rho_X=\sup_t t/B(t)$ are exactly the
original uniformly escaping clock floor and vanishing lag ratio.
Use PG9's exact pushforward and $|D_X|=L_X$, retaining the local clock
in the majorant before integration. This yields the absolute payment

$$
\boxed{\int_{D_X}|Q\mathsf H'|dx
\le C\omega_XL_X=o(L_X).}
\tag{ASP1}
$$

No maximum-to-minimum clock ratio or normalized response ceiling enters.
This is an integral of $|Q\mathsf H'|$, not the total variation of
$Q\mathsf H$; the latter still contains the actual proper-power jumps.

### Keep the cancellation with the actual endpoint atoms

Apply the existing exact SB1 identity with its unchanged half-open
representative. ASP1 gives

$$
\boxed{\begin{aligned}
|B_Q+C_D^{\rm pp}|&\le C\omega_XL_X=o(L_X),\\
|B_D+C_D^{\rm pp}-B_\tau|&\le C\omega_XL_X.
\end{aligned}}
\tag{ASP2}
$$

The second line uses $B_D=B_\tau+B_Q$ and the same single remainder.
Since $M_X\to\infty$, this is also an absolute $o(M_XL_X)$ allowance
for these boundary expressions. It does not bound either cancelling
term in absolute value or consume any compensation credit.

For every fixed $0<\epsilon<d/2$, consume APC4's actual atom sign in
this same account to obtain

$$
\boxed{B_Q\le C\omega_XL_X
 -(d/2-\epsilon)M_XZ_X^{\rm pp}.}
\tag{ASP3}
$$

The proper-power mass $Z_X^{\rm pp}$ is unchanged and may be zero.
No sign for $B_Q$, positive atom occupancy or separate absolute component
bound is asserted. ASP3 pays the allowance in this one-sided constraint
absolutely, strengthening APC5's source-relative allowance.

ASP1--ASP3 pay this exact stock-boundary/proper-power remainder at the
original target scale, with the complete future and every endpoint
retained. They do not pay the separate pure-future energy terms, supply
a two-sided absolute comparison of $\mathcal I_X^H$ and $B_\tau$, or
establish the strict upper for the complete boundary-minus-credit.
The original nonlocal FH first-prime test remains unproved. No uniformity as $\eta\uparrow1/2$ is asserted.

## The actual envelope descent strictly raises the full-window lower margin

Keep JM1--JM7's complete original conditional source, every originally
fixed $1-\Theta<\eta<1/2$, including $\Theta=1$ when allowed, and all
original full windows, outgoing weights and maximizing ties. Put
$\tau=1-\eta$, $Q=Q_\eta$, $b=1-aQ>0$ and
$R_\eta=(d/2)\sqrt b$. Reuse N2's finite actual integer-core envelope,
CR17--CR19, APC1, HC2 and CQ5. The existing capacity suppliers are used
only at original prime labels, with JM5--JM6's unchanged strict cuts.
This is a `repo-derived` paper application, with no new generic inequality,
prime theorem, literature-priority claim or Lean/kernel verification.

### Retain the changing height in the same own-core pressure account

Write $B(t)=\mathcal B_X(t)$, $A(t)=B(t)+t$ and
$s_B=\sqrt B\log B$. N2's finite envelope calculus gives

$$
\Delta V(t):=V_X(t)-V_X(t_m)
=\int_t^{t_m}\lambda(A(v))\,dv\ge0,
\qquad \lambda(x)=\frac1{x\log x}.
\tag{EDH1}
$$

The derivative formula holds off the finite switch set; choosing another
active tie at those points leaves the integral unchanged. At an original
tag $t_i$, let $B_i=\log U_i$ be any original maximizing core, and put
$h_m=V_X(t_m)-\gamma$ and $D_t(B)=f(B+t)-f(B)$ as in CR18. The exact
own-core account used in CR19 yields

$$
\begin{aligned}
\mathcal R_i&:=G_a(B_i)-s_{B_i}\Delta V(t_i)\\
&=s_{B_i}[h_m+D_{t_i}(B_i)+R_{\rm pp}(B_i)+d_{B_i}(U_i)]
-\frac{aE(B_i)}{\sqrt{B_i}}.
\end{aligned}
\tag{EDH2}
$$

Here $F(U_i)=V_X(t_i)+D_{t_i}(B_i)$, and both displayed reserves are
the original nonnegative ones. APC1 gives
$h_m\ge(d/2)X^{-\eta}-c_m$ with $c_m\le e^{-\ell_X}$.
Removing the changing height has not removed the terminal height or lag.

Fix $C_0>8/5$ with $aC_0<1$, and set
$\alpha=d\tau/8$ and $\beta=d(1-aC_0)/16>0$.
CR17, the original-tag capacity bound and the same price comparison as
CR18 give, for $z_i=B_i/X$,

$$
\frac{\mathcal R_i}{M_X}
\ge\alpha\sqrt{z_i}+\frac\beta{\sqrt{z_i}}-o(1).
\tag{EDH3}
$$

Indeed eventually $h_m\ge(d/4)X^{-\eta}$,
$\log B_i/\log X\ge\tau/2$ and
$s_{B_i}D_{t_i}(B_i)=(1+o(1))t_i/\sqrt{B_i}$; after subtracting the
capacity term the latter coefficient is at least $(1-aC_0)/2$.
The fixed capacity allowance divided by $M_X$ tends to zero. All errors
are uniform over original labels and ties.

A bounded normalized residual is therefore in a fixed compact positive
range of $B_i/X$. On that range reuse JM5--JM6's localized capacity
and $\log B_i/\log X\to1$. The same AM--GM argument gives
$\mathcal R_i/M_X\ge R_\eta\sqrt{t_i/\ell_X}-o(1)$ there.
Any violating sequence would have bounded residual, so EDH3 localizes it
and proves this estimate uniformly on the whole original family.
In particular $G_a(B_i)\ge\mathcal R_i>0$ eventually.

The full-window facts $L_X\sim\ell_X$, $t_0\ge\ell_X$ and
$t_m\le2\ell_X$ imply $t_0/\ell_X\to1$, $t_m/\ell_X\to2$.
The paid label mesh gives the ordinary scalar left-sum limit

$$
\frac1{L_X}\sum_{i<m}\delta_i\sqrt{t_i/\ell_X}
\longrightarrow c_{\rm av}:=\frac23(2\sqrt2-1).
$$

Set $R_{\rm stat}=c_{\rm av}R_\eta$. This static averaging alone does
not account for the additional height in EDH2.

### The same ordered trajectory supplies a positive dynamic contribution

Choose fixed constants

$$
\begin{gathered}
K=2R_{\rm stat},\qquad
r=\min\{1/2,(\beta/(4K))^2\},\qquad
R=\max\{2,(4K/\alpha)^2\},\\
g_{\rm env}=\frac{d\sqrt r}{64R}>0,\qquad
\delta_{\rm env}=\frac12\min\{R_{\rm stat},g_{\rm env}\}>0.
\end{gathered}
\tag{EDH4}
$$

The fixed $R$ here is a compact-localization constant, not a replacement
for the original source ceiling $R_X$. If
$\mathcal G_{X,\mathcal T}/(M_XL_X)\le K$, EDH3 bounds the residual
below by $2KM_X$ outside $rX\le B_i\le RX$ beyond a common start.
Positivity of every original response then implies that tags inside this
range carry at least $L_X/2$ of the outgoing weight.

By N2's ordering for every choice of ties these tags form a consecutive
block $k,\ldots,l$. On the open interval $(t_k,t_l)$ every real active
core lies between the two tagged cores, hence in $[rX,RX]$. This suffices
almost everywhere for the integral; no constraint on other tied cores
at either endpoint is asserted. Dropping only the last outgoing
good interval leaves length
$T_{\rm good}=t_l-t_k\ge L_X/2-\varepsilon_X^{\rm lab}$.
The case $k=l$ is impossible eventually by this inequality and the mesh.
For $k\le i<l$, EDH1 consequently gives
$\Delta V(t_i)\ge(t_l-t_i)\lambda(RX+t_m)$.
The exact finite triangular-sum identity now yields

$$
\begin{aligned}
\sum_{i<m}\delta_i s_{B_i}\Delta V(t_i)
&\ge\sqrt{rX}\log(rX)\lambda(RX+t_m)
 \sum_{i=k}^{l-1}\delta_i(t_l-t_i)\\
&\ge\left[\frac{\sqrt r}{R\sqrt X}+o(X^{-1/2})\right]
\frac{T_{\rm good}^2}{2}.
\end{aligned}
$$

Since $L_X/(M_X\sqrt X)\to d/8$, this proves the additional estimate

$$
\boxed{
\frac1{M_XL_X}\sum_{i<m}\delta_i s_{B_i}\Delta V(t_i)
\ge g_{\rm env}-o(1)
\quad\text{whenever }\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}\le K.}
\tag{EDH5}
$$

Both factors in this ordered pair estimate belong to the same actual
envelope. There is no global assumption $B_i\asymp X$, independent
selection of clocks or new real-parameter capacity estimate. Only a
nonnegative part of the changing height was bounded below; the complete
future and all original terms remain in $G_a$.

Combining EDH5 with the uniform residual lower sum, and including the
alternative $\mathcal G_{X,\mathcal T}/(M_XL_X)>K$, gives

$$
\boxed{
\liminf\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}
\ge R_{\rm stat}+\min\{R_{\rm stat},g_{\rm env}\}
=R_{\rm stat}+2\delta_{\rm env}>R_{\rm stat}>R_\eta.}
\tag{EDH6}
$$

The lower limit is uniform over all original qualifying full windows and
tie assignments. HC2 and CQ5 have $o(M_XL_X)$ errors, so beyond one
common source start the same eventual lower bound
$(R_{\rm stat}+\delta_{\rm env})M_XL_X$ holds for each original
compensated sum, every admissible-height head and $\mathcal J_X$.
The strict extra gain therefore comes from the actual changing envelope,
beyond the complete static averaged margin.

BV1--BV3 bound variation of the source price $\lambda(A)$; EDH5 bounds
the integrated envelope height in the own-core pressure. These accounts
share a source and are not independent copies of a reserve. No credit is
spent again here. The full same-source boundary-minus-one-use-credit
expression still needs its strict upper below an available lower margin
on a common cofinal family. No favorable windows, real-parameter CR43
extension, WRC scope extension, strict all-integer Robin inequality or RH
proof follows.

## A published reverse Opial inequality gives an explicit full-source margin

Keep EDH1--EDH6's entire original conditional source, every originally
fixed $1-\Theta<\eta<1/2$, including allowed $\Theta=1$, every full
window and maximizing tie, and the original mesh and coarse ceiling.
Put $b=1-aQ_\eta\in(0,1)$. The analytic supplier below is an existing
published theorem. The additional project content is its full-source
interface, which permits clocks outside every fixed compact scale and
uses capacity only at original prime labels. This is a paper application,
without a new generic inequality, literature-priority claim or Lean/kernel
verification.

### Import the existing inequality with its actual parameters

P. R. Beesack and K. M. Das, *Extensions of Opial's inequality*,
Pacific Journal of Mathematics **26**(2) (1968), 215--232,
[primary publisher PDF](https://msp.org/pjm/1968/26-2/pjm-v26-n2-p02-s.pdf),
Theorem 3, printed pp.222--223, gives the lower inequality (22); its
constant $K_1$ is defined by (7), printed p.216. Take their exponents
$p=1$, $q=-2$, weights $r(z)=z^2$, $s(z)=1$, interval $[0,h]$ and
$y(z)=\int_0^z f(v)\,dv$. For measurable $0<c\le f\le C<\infty$,
the primitive is absolutely continuous, its derivative is positive
almost everywhere, and all required weight and negative-power integrals
are finite. Formula (7) gives $K_1=4(4h)^{-1}=1/h$. Direct application,
without reproving that theorem, therefore supplies

$$
\int_0^h\frac{\int_0^z f(v)\,dv}{f(z)^2}\,dz
\ge\frac1h\int_0^h\frac{z^2}{f(z)}\,dz.
\tag{OSP1}
$$

The cited theorem does not itself supply a statement about original
prime tags, source-selected cores or escaping clock scales.

### Prefix and suffix moments localize the interior of the actual source

It suffices to consider any cofinal sequence of original windows and tie
assignments with $\mathcal G_{X,\mathcal T}/(M_XL_X)\le K$ for some
fixed finite $K$. Any sequence violating a proposed fixed lower margin
would have this property. Define

$$
x_i=t_i/\ell_X,\quad h_i=\delta_i/\ell_X,\quad
u_i=\sqrt{B_i/X},\quad u_X(x)=\sqrt{\mathcal B_X(\ell_Xx)/X},
\qquad P_X^\pm=\sum_{i<m}h_i u_i^{\pm1}.
$$

EDH3 and $G_a(B_i)\ge\mathcal R_i$ give
$\alpha P_X^++\beta P_X^-\le(K+o(1))L_X/\ell_X$.
Thus both moments are bounded by one fixed $C_K$. N2 orders all active
cores at distinct parameters, including arbitrary original tie tags.
For a real parameter $x$, preceding tags have $u_i\le u_X(x)$, while
strictly later tags have $u_i\ge u_X(x)$. Their actual outgoing weights
therefore imply

$$
\frac{x-t_0/\ell_X}{P_X^-}
\le u_X(x)\le
\frac{P_X^+}{t_m/\ell_X-x-\varepsilon_X^{\rm lab}/\ell_X}.
\tag{OSP2}
$$

The upper inequality is used only when its denominator is positive.
The same comparisons hold for every other active choice at that real
parameter; they use tags at strictly different parameters. Fix
$0<\theta<1/2$, and put
$a_\theta=1+\theta$, $b_\theta=2-\theta$,
$I_\theta=[a_\theta,b_\theta]$ and $h_\theta=1-2\theta$.
Because the original endpoints tend to 1 and 2 after normalization,
OSP2 gives $0<c_{K,\theta}\le u_X\le C_{K,\theta}<\infty$
on this entire interior interval, uniformly in every active tie.
This is a consequence of the bounded-response sequence, not a global
assumption $B\asymp X$ or a change to the original source ceiling.

### Pay the source-to-integral interface before using the theorem

Only at original labels $x_i\in I_\theta$, reuse EDH2 and JM5--JM6's
localized capacity suppliers, with all their strict cuts. They give

$$
\frac{\mathcal R_i}{M_X}
\ge\frac d2u_i+\frac d8\frac{b x_i}{u_i}-o(1).
$$

For the changing height, EDH1's nonnegative integral may be restricted
to $[t_i,\ell_Xb_\theta]$. On this compact range,
$\log B/\log X\to1$ and $A/B\to1$ uniformly. Here
$\ell_X/X\to0$ because the original fixed $\eta>0$, and
$\ell_X/(M_X\sqrt X)=d/8$. Consequently

$$
\frac{s_{B_i}\Delta V(t_i)}{M_X}
\ge\frac d8u_i\int_{x_i}^{b_\theta}u_X(v)^{-2}\,dv-o(1).
\tag{OSP3}
$$

No capacity estimate has been used at an unsampled real parameter.
To integrate these original tagged bounds, reuse CQ2's published
arbitrary-partition bounded-variation supplier with the new readouts.
The monotone function $u_X$ and its reciprocal have uniformly bounded
variation on $I_\theta$. The function
$F_X(x)=\int_x^{b_\theta}u_X(v)^{-2}\,dv$ is uniformly bounded and
Lipschitz there. The product variation bound therefore controls
$u_XF_X$ and $x/u_X$ by constants depending only on $K,\theta$ and
fixed source parameters. Inserting any original tagged $u_i$ between
its one-sided monotone limits preserves these variation bounds; the
combined readout itself need not be monotone. Both boundary fragments
cost $O(\varepsilon_X^{\rm lab}/\ell_X)$, and the interior quadrature
error tends to zero uniformly in all ties.

All original responses are positive by EDH3 and its compact refinement.
Dropping outside tags for this lower comparison and using
$L_X/\ell_X\to1$ thus gives

$$
\begin{aligned}
\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}
\ge{}&\frac d2\int_{I_\theta}u_X(x)\,dx
+\frac d8b\int_{I_\theta}\frac{x}{u_X(x)}\,dx\\
&+\frac d8\int_{a_\theta\le r<v\le b_\theta}
\frac{u_X(r)}{u_X(v)^2}\,dr\,dv-o(1).
\end{aligned}
\tag{OSP4}
$$

This is an auxiliary interior integral cutoff. The final target still
uses the full original window, label list and outgoing weights. The
complete future in $G_a$ remains; only the positive envelope-height
integral and already positive outside responses were restricted.
No pointwise sign for the future arithmetic error is asserted.

### Apply the supplier and then remove the analytic cutoff

Apply OSP1 to $f(z)=u_X(a_\theta+z)$ on $[0,h_\theta]$.
OSP2 supplies all its function hypotheses, without taking a limit of
$u_X$. Its right side is
$h_\theta^{-1}\int_{I_\theta}(x-a_\theta)^2/u_X(x)\,dx$.
The same pointwise AM--GM inequality used in JM then gives from OSP4

$$
\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}
\ge\frac d2\int_{1+\theta}^{2-\theta}
\sqrt{b x+\frac{(x-1-\theta)^2}{1-2\theta}}\,dx-o(1).
$$

First take the source lower limit with $\theta$ fixed, and then let
$\theta\downarrow0$. The displayed scalar integrands are bounded for
small $\theta$ and converge almost everywhere. Bounded convergence
therefore proves the explicit full-source margin

$$
\boxed{
R_{\rm Op}:=\frac d2\int_1^2\sqrt{b x+(x-1)^2}\,dx,\qquad
\liminf\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}\ge R_{\rm Op}.}
\tag{OSP5}
$$

The result is uniform on all original full windows and tie assignments:
any violating cofinal sequence would be a bounded-response sequence to
which the argument applies. HC2 and CQ5 give the same lower limit for
every original admissible-height head and $\mathcal J_X$, with an
arbitrarily small fixed loss at the eventual-bound level.

Rationalizing the scalar square-root difference and integrating
$(x-1)^2$ gives the explicit further estimate

$$
\boxed{
R_{\rm Op}\ge R_{\rm stat}
+\frac{d}{6(\sqrt{2b+1}+\sqrt{2b})}>R_{\rm stat}.}
\tag{OSP6}
$$

For the original $0<b<1$, the displayed increment exceeds $d/24$,
whereas EDH4 gives $g_{\rm env}\le d/(128\sqrt2)<d/24$.
OSP5 therefore improves EDH6 without its auxiliary $C_0,r,R$ constants
in the final margin. These estimates use the full positive functional
without requiring an optimizing arithmetic source. The published inequality supplies
the analytic input; OSP2--OSP5 supply its source-specific application.
Neither supplies a second credit, a full-real capacity extension or the
missing strict upper of the complete same-source boundary-minus-credit
expression. That upper remains unproved.

## The same-source response admits a larger joint variational margin

Keep OSP1--OSP6's entire original conditional RH-failure source, all
fixed parameters $1-\Theta<\eta<1/2$, including allowed $\Theta=1$,
all original full windows and maximizing ties, the complete future,
original mesh and coarse ceiling. Keep the original one-use $a$ and
$b=1-aQ_\eta\in(0,1)$. Reuse OSP4's existing actual-source interface and the classical
convex supporting inequality. The resulting full-functional analytic
infimum supplies a larger source margin. This is a paper derivation;
no literature-priority or Lean/kernel verification is claimed.

### A scalar constant for the complete positive functional

Define

$$
D_b(v)=2b+3(1-b)v-6v^2,\qquad
\nu_b=\frac{3(1-b)+\sqrt{9(1-b)^2+48b}}{12},
$$

and, on $0\le v<\nu_b$,

$$
\Phi_b(v)=\int_0^v\frac{2b+6s}{D_b(s)}\,ds.
$$

This is strictly increasing, starts at zero and diverges at $\nu_b$.
Let $v_b$ be its unique solution of $\Phi_b(v_b)=\log2$, and put

$$
\mathcal C_b=8v_b^2(b+2v_b),\qquad
R_{\rm joint}(b)=\frac d2\sqrt{\mathcal C_b}.
\tag{JVM1}
$$

For a measurable $u$ bounded above and away from zero on $[1,2]$, set

$$
A=\int_1^2u(x)dx,\qquad U(x)=\int_1^x u(r)dr,
$$

$$
\mathcal D_b[u]=b\int_1^2\frac{x}{u(x)}dx
                  +\int_1^2\frac{U(x)}{u(x)^2}dx.
$$

The analytic value is

$$
\inf_u A\mathcal D_b[u]=\mathcal C_b,\qquad
\inf_u\frac d8\bigl(4A+\mathcal D_b[u]\bigr)
       =R_{\rm joint}(b).
\tag{JVM2}
$$

The infima are attained by smooth positive increasing functions; this
is an assertion about the analytic class, not arithmetic attainability.

### Convex sufficient comparison for the actual functional

By scaling $u$ it suffices to minimize $\mathcal D_b$ subject to $A=1$.
Use $y=\sqrt{U(x)}\in[0,1]$, write its inverse as $x=x(y)$ and set
$z(y)=x(y)^{3/2}$. Change of variables gives exactly

$$
\mathcal D_b[u]=\int_0^1\mathscr L_b(y,z,z')dy,\qquad
\mathscr L_b(y,z,p)=\frac{2b}{9y}p^2+\frac2{27}\frac{p^3}{z},
\quad z(0)=1,\ z(1)=2\sqrt2.
\tag{JVM3}
$$

The integrand is convex in $(z,p)$ for $z>0,p\ge0$. For $p>0$,
the Hessian of $p^3/z$ has entries
$2p^3/z^3$, $-3p^2/z^2$, $6p/z$ and determinant $3p^4/z^4>0$;
the first term is convex in $p$ as well. For global sufficiency, apply
R. T. Rockafellar, *Conjugate convex functions in optimal control and
the calculus of variations*, Journal of Mathematical Analysis and
Applications **32** (1970), 174--222,
[author-hosted primary paper](https://sites.math.washington.edu/~rtr/papers/rtr034-ConjConFnsOptimalControl.pdf),
Corollary 1, printed p.210. Its basic assumptions (A)--(D) are on
pp.179--180; extremality is (9.3) and (9.5), printed p.208.

Here extend $\mathscr L_b$ by $+\infty$ outside
$1\le z\le2\sqrt2$, $p\ge0$. At $y=0$ use the indicator of
$[1,2\sqrt2]\times\{0\}$. The endpoint function is the indicator
of $(z(0),z(1))=(1,2\sqrt2)$. These are proper lower semicontinuous
convex data. The integrand is Borel and hence Lebesgue-normal; its
nonnegativity supplies the zero affine minorant in (C), and the
constant measurable selection $(z,p)=(1,0)$ with zero value supplies
(D). Thus the singular $1/y$ coefficient satisfies the published
hypotheses. Only the classical global sufficiency statement is
imported; the following curve and its value are computed for JVM3.

Construct $v(x)=\Phi_b^{-1}(\log x)$ for $1\le x\le2$. Let
$w(x)>0$ solve

$$
\frac{w'(x)}{w(x)}=\frac{b+3}{x(2b+6v(x))},
\qquad\int_1^2 w(x)dx=1.
\tag{JVM4}
$$

Its normalization is possible because the differential equation is
linear for $\log w$ with a finite coefficient. It is smooth and
increasing. Direct differentiation, using
$xv'=D_b(v)/(2b+6v)$, gives

$$
W(x):=\int_1^xw(r)dr=xw(x)v(x),\qquad
w'=\frac{(b+3)w^2}{2bxw+6W}.
$$

In particular $w(2)=1/(2v_b)$. If
$P=-bx/w^2-2W/w^3$, the same equation gives $P'=1/w^2$, which
is the Euler equation for $bx/W'+W/(W')^2$.

For the corresponding $z_*$ in JVM3, put
$m=\partial_p\mathscr L_b(y,z_*,z_*')$. Differentiation gives
$m'=\partial_z\mathscr L_b=-2(z_*')^3/(27z_*^2)$.
Near $y=0$, $z_*(y)=1+O(y^2)$, $z_*'=O(y)$ and
$m(y)\to4b/(3w(1))$. Thus $m$ extends to an absolutely continuous
coextremal on $[0,1]$. The constructed curve lies in the interior of
the state and positive-velocity constraints almost everywhere, so
these derivatives give the published subgradient condition (9.3).
The fixed endpoint function imposes no further restriction in (9.5).
Rockafellar's Corollary 1 therefore gives global minimality among the
feasible absolutely continuous curves.

For every measurable bounded positive $u$ above, the inverse map is
Lipschitz, with $z(y)=1+O(y^2)$ near zero, and belongs to that feasible
class. This verifies the comparison on the entire stated analytic
class. The constructed equality profile $w$ has no zero or singular
endpoint. No general existence or dual-attainment theorem is needed.

Finally $(WP)'=-bx/w-W/w^2$. Thus

$$
\mathcal D_b[w]=-[WP]_1^2
 =\frac{2b}{w(2)^2}+\frac2{w(2)^3}
 =8v_b^2(b+2v_b)=\mathcal C_b.
$$

This proves the first assertion of JVM2. For arbitrary $A$, scaling
gives $A\mathcal D_b[u]\ge\mathcal C_b$; minimizing
$4A+\mathcal C_b/A$ proves the second. Its optimizer is
$u_*=(\sqrt{\mathcal C_b}/2)w$.

### Strict gain over the already retained Opial margin

The known Beesack--Das application OSP1 and pointwise AM--GM imply
$R_{\rm joint}\ge R_{\rm Op}$, with the latter defined in OSP5.
If equality held, apply those two inequalities to $u_*$. The
pointwise nonnegative AM--GM gap would have integral zero, forcing

$$
u_*(x)=\frac12\sqrt{bx+(x-1)^2}\quad(1\le x\le2).
$$

This profile has logarithmic derivative $1/2$ at $x=1$.
JVM4 instead gives $u_*'(1)/u_*(1)=(b+3)/(2b)>1/2$.
Both profiles are smooth, so they cannot agree almost everywhere.
Consequently, for every fixed original $0<b<1$,

$$
\boxed{R_{\rm joint}(b)>R_{\rm Op}(b).}
\tag{JVM5}
$$

No numerical approximation to $v_b$ or uniform positive gain as
$b\downarrow0$ is asserted.

### Consume the constant on the original full source

Use OSP4 without changing its proof. On its fixed interior interval
$[a_\theta,b_\theta]=[1+\theta,2-\theta]$ of length
$h=1-2\theta$, substitute $x=a_\theta+h(z-1)$ and
$u_X(x)=\sqrt h\,\widetilde u(z)$, $1\le z\le2$.
The source clock remains on its existing compact interior range,
so JVM2's analytic hypotheses hold. Since $x=hz+3\theta\ge hz$,
the right side of OSP4 is at least

$$
h^{3/2}\frac d8\left[4\int_1^2\widetilde u
  +b\int_1^2\frac z{\widetilde u(z)}dz
  +\int_{1\le r<v\le2}
       \frac{\widetilde u(r)}{\widetilde u(v)^2}drdv\right]-o(1)
\ge h^{3/2}R_{\rm joint}(b)-o(1).
$$

Take the source lower limit at fixed $\theta$, then
$\theta\downarrow0$. Exactly the existing bounded-response
contradiction in OSP2--OSP5 therefore yields

$$
\boxed{\liminf\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}
\ge R_{\rm joint}(b)>R_{\rm Op}(b).}
\tag{JVM6}
$$

The bound is uniform over the original windows and tie assignments.
HC2 and CQ5 give the same margin for every original admissible-height
head and $\mathcal J_X$. The analytic infimum is not an assertion
that any prime-selected source attains it. No real-parameter capacity
extension, global clock bound, second compensation credit or pointwise
future-error sign is introduced. The independent same-source strict
upper remains open.

## A cited density theorem extends the original high-frequency range

Reuse Mark Lewko, *Zero-density estimates from an improved large-values
bound*, at pinned source
[`ee2a8a32be49a4f73c7386e9dffdea24d7e3d8c0`](https://github.com/mrklwk/zeta-density-39-over-17-lean/tree/ee2a8a32be49a4f73c7386e9dffdea24d7e3d8c0).
The production theorem
[`GuthMaynard.Improvement.global_density_uniform`](https://github.com/mrklwk/zeta-density-39-over-17-lean/blob/ee2a8a32be49a4f73c7386e9dffdea24d7e3d8c0/lean/GuthMaynard/Improvement/GlobalDensity.lean)
and its literal actual-zero formulation
[`GuthMaynardStatement.global_uniform`](https://github.com/mrklwk/zeta-density-39-over-17-lean/blob/ee2a8a32be49a4f73c7386e9dffdea24d7e3d8c0/lean/Solution.lean)
supply the following external input:

$$
\forall\epsilon>0\ \exists C_\epsilon>0\
\forall\sigma\in[1/2,1]\ \forall T\ge2,\qquad
N(\sigma,T)\le C_\epsilon
 T^{(39/17)(1-\sigma)+\epsilon}.
\tag{LDS1}
$$

Here the finite set consists of actual `riemannZeta` zeros in
$0<\operatorname{Re}\rho<1$, with
$\operatorname{Re}\rho\ge\sigma$ and $|\operatorname{Im}\rho|\le T$,
counted with `analyticOrderNatAt` multiplicities. This bounds the existing
positive-ordinate count as well. The endpoint's proof has no additional
analytic hypothesis. It is cited from an unrefereed proof repository:
the pinned compatibility migration's closure checks are source-reported,
not kernel replay by this project. Earlier-version receipts do not certify
that migration. This application takes LDS1 as a literature input; it is
neither a new density theorem nor a local Lean certification of that input.

With this cited supplier, keep FHA1--FHA5's original conditional source,
all full windows, maximizing ties, actual coefficients and multiplicities,
positive outgoing weights and legal upper heights. Replace only FHA1's
additional restriction by

$$
\boxed{1-\Theta<\eta<
 \min\!\left\{\frac12,
 \frac{2-\min\{\Theta,9/13\}}3\right\}.}
\tag{LDS2}
$$

To apply the existing proof directly, let $D_0$ denote FHA2's continuous
Ingham--Guth--Maynard exponent and set
$D_*(\sigma)=\min\{D_0(\sigma),(39/17)(1-\sigma)\}$.
Its normalized coefficient, for $1/2\le\sigma<1$, is

$$
\frac{D_*(\sigma)}{1-\sigma}=
\begin{cases}
3/(2-\sigma),&\sigma\le9/13,\\
39/17,&9/13\le\sigma\le46/65,\\
15/(3+5\sigma),&\sigma\ge46/65.
\end{cases}
\tag{LDS3}
$$

The joins agree. Its maximum over $1/2\le\sigma\le\Theta$, with
$\sigma<1$, is $3/(2-\min\{\Theta,9/13\})$. On the same compact
middle range $[u,v]$, where $u=1-\eta>1/2$ and
$v=\min\{\Theta,\sigma_\circ\}<1$, one has $0<D_*<1$ and, with
$E_*=\sigma-1+D_*/2$,

$$
\mu D_*(\sigma)-E_*(\sigma)
=1-\sigma-\eta D_*(\sigma)>0,\qquad \mu=1/2-\eta>0.
$$

Thus the strict compact gap in FHA2 holds with $D_*,E_*$. At each fixed
bin endpoint use whichever cited estimate supplies the minimum; include
$9/13$ and $46/65$ as endpoints when present. The existing finite-bin
choice absorbs the positive density loss. Apply FHA3--FHA5 without
changing their proof, including both $B\le X$ and $B>X$ branches and the
latter's actual source-height account. They give the same
$\mathcal R_X^{\rm high}/\mathcal G_X\to0$ and remaining-head margin
on LDS2. The common polynomial-height raw-head consumer following FHA5
uses that same gap and its existing near-one estimate, so it transfers
to LDS2 as well. No supplied exponent or height assignment is reselected.

For $\Theta\ge7/10$, including $\Theta=1$, the additional original
parameter class is $13/30\le\eta<17/39$. Its upper endpoint increases
by $1/390$. This is a consumed application of the cited density theorem.
WRC's additional short-interval input is supplied in the application
below. FCT's full-range uncompensated future account is already available. No uniformity as $\eta$ approaches the new endpoint,
signed remaining-head upper, full original-range compensation estimate,
strict Robin for every integer above 5040, or RH follows.


## The same density inputs extend the complete compensated clock transport

Keep LDS2's original conditional RH-failure source and WRC's original
$0<a<5\kappa/8$, complete response $G_a$, full windows, maximizing ties,
positive outgoing weights and endpoint conventions. Write

$$
c_\Theta=\frac3{2-\min\{\Theta,9/13\}},\qquad
r_\Theta=1-\frac1{c_\Theta}
=\frac{1+\min\{\Theta,9/13\}}3.
\tag{DST1}
$$

The following is a consumed paper application of the cited density
inputs and [Guth--Maynard, arXiv:2405.20552v2, Section 13.2](https://arxiv.org/html/2405.20552v2#S13.SS2).
It supplies WRC4's short-interval input on LDS2; it does not reprove a
general density theorem, prime-counting theorem or transport theorem.

### Supply a uniform proportional-loss input to the published proof

For every fixed $\delta>0$, the existing inputs imply

$$
N(\sigma,T)\ll_{\Theta,\delta}
T^{(c_\Theta+\delta)(1-\sigma)}\log^{15}T
\qquad(1/2\le\sigma\le1,\ T\ge51).
\tag{DST2}
$$

For $\Theta\ge9/13$, put $\sigma_0=9999/10000$ and take
$\epsilon=\delta(1-\sigma_0)$ in LDS1. On
$1/2\le\sigma\le\sigma_0$ this gives
$\epsilon\le\delta(1-\sigma)$. On $\sigma_0\le\sigma\le1$,
NE1 gives $N(\sigma,T)\ll T^{1-\sigma}\log^{15}T$ because
$58.05\sqrt{1-\sigma}\le0.5805<1$. Thus the fixed LDS1 loss is
not silently made proportional as $\sigma\uparrow1$: Ford's separately
owned uniform bound supplies that part.

For $1/2<\Theta<9/13$, use the already cited fixed-real-part Ingham
bound on a finite grid in $[1/2,\Theta]$. Choose one
$\epsilon=\delta(1-\Theta)/4$ and maximum grid width
$\omega\le\delta(1-\Theta)/(4c_\Theta)$. At a left gridpoint
$\sigma_j\le\sigma\le\sigma_j+\omega$, monotonicity of the count and
$3/(2-\sigma_j)\le c_\Theta$ give

$$
N(\sigma,T)\le N(\sigma_j,T)
\ll_j T^{c_\Theta(1-\sigma_j)+\epsilon}
\le T^{(c_\Theta+\delta)(1-\sigma)}.
$$

Only finitely many fixed constants occur. For $\sigma>\Theta$ the
actual count is zero by the definition of $\Theta$. This proves DST2
without a moving-$\sigma$ uniformity assumption or a zero attaining
$\Theta$. The original source has $\Theta>1/2$.

### Consume the variable-length short-interval consequence

In the cited Section 13.2 proof, fix
$r_\Theta<r<99/100$ and choose $\delta>0$ so that
$c(1-r)<1$, where $c=c_\Theta+\delta$. For
$x^r\le h\le x^{99/100}$ its same truncation

$$
T=(x/h)\exp\bigl(2(\log x)^{1/4}\bigr)
$$

has $T^c/x\le x^{-\kappa_r}$ eventually, for a fixed
$\kappa_r>0$. Apply that proof with DST2 in place of its (13.3).
The same explicit formula, total zero count in the left half and global
Vinogradov--Korobov cap for zeros below this $T$ apply. The latter cap
$1-\sigma\gg(\log T)^{-5/7}$ yields decay on the scale
$\exp[-C_r(\log x)^{2/7}]$, which absorbs its fixed logarithmic
factors and the stated $(\log x)^{1/4}$ loss. Bounded-height zeros
are absorbed into the fixed start. Remove proper prime powers from the
Mangoldt sum, with allowance $O(\sqrt x\log^2x)$, negligible since
$r>r_\Theta>1/2$. With the original right-continuous convention this
supplies, uniformly in the full indicated length range,

$$
\theta_1(x+h)-\theta_1(x)
=h\left(1+O_{\Theta,r}\!\left(e^{-(\log x)^{1/4}}\right)\right),
\qquad x^r\le h\le x^{99/100}.
\tag{DST3}
$$

This is the Chebyshev consequence of the Mangoldt proof itself; no
unaccounted loss is introduced by only multiplying a prime-counting
error by $\log x$. The cap is the global zero-free statement at the
new truncation $T$, not NE3's specialized original-mask height.

### Pay WRC4 and reuse the complete transport

LDS2 permits a single fixed
$r_\Theta<r<\min\{1-\eta,99/100\}$. For each fixed finite $R>1$
and every original core $B\le RX$, the unchanged floor gives

$$
\frac{t}{B^r}\ge\frac{d}{8R^r}
 X^{1-\eta-r}\log X\longrightarrow\infty.
$$

Together with the original uniform $t/B\to0$, DST3 supplies SI2's
variable blocks. Its same disjoint covering and full endpoint correction
$K-\theta_1=O(\sqrt x)$ therefore give WRC4 for this fixed $R$.
For every retained $B>RX$, WRC5's source-capacity and positive-height
bound remains $C_4/R+C_5/M$ without any short-interval input or global
clock ceiling. First choose $R$, then the common source start. WRC2--WRC3
and WRC6--WRC7 now apply unchanged on the entire LDS2 region:

$$
\boxed{
\sup_{\text{original labels and ties}}
 \frac{|G_a(A)-G_a(B)|}{G_a(B)}\longrightarrow0,
\qquad
\frac{\mathcal G_X^A}{\mathcal G_X}\longrightarrow1,
\qquad
\frac{\displaystyle\int_{D_X}G_a(v)\,dv}{\mathcal G_X}
 \longrightarrow1.}
\tag{DST4}
$$

The complete future response and original compensation are both
retained. LDS's common raw-head consumer and WRC7 give the same relative
common-head comparison on this range. For $\Theta\ge9/13$, including
$\Theta=1$, the upper bound is $\eta<17/39$; for
$1/2<\Theta<9/13$, it is $\eta<(2-\Theta)/3$, always retaining
$1-\Theta<\eta<1/2$. The cited unrefereed LDS1 input is needed for the
former extension; the latter uses the classical Ingham input.

Constants and starts may depend on the fixed $\Theta$, $\eta$ and $r$.
No uniformity at the boundary of LDS2, absolute $o(M)$ recentering error,
normalized-response ceiling, second compensation credit or signed upper
on the selected set follows. This application has no host Lean
verification. Full original-range compensation remains unproved.

## The actual total-clock pressure supplies a joint margin without capacity loss

Keep the complete original conditional RH-failure source, every fixed
$1-\Theta<\eta<1/2$, all full windows, outgoing weights, maximizing ties
and trace conventions. Keep the original positive $a<1$ unchanged.
Reuse APC2's all-real pressure identity, EDH1's envelope descent,
AO5's complete-response variation and JVM1--JVM4's analytic infimum.
The additional consumer is the full compensated response at the actual
total clock, before transporting any estimate back to the own-core clock.
There is no new generic variational theorem, prime-counting input,
literature-priority claim or Lean verification.

### Use the exact total-clock lag before any capacity estimate

Write $A(t)=\mathcal A_X(t)$, $h_m=V_X(t_m)-\gamma$ and
$\Delta V(t)=V_X(t)-V_X(t_m)$. APC1, APC2 and EDH1 give at every real
active clock, including every active tie,

$$
\begin{aligned}
G_a(A(t))={}&s_{A(t)}
 \bigl[h_m+\Delta V(t)+R_{\rm pp}(A(t))\bigr]
 +(1-a)\frac{t}{\sqrt{A(t)}}
 -a\frac{Q(A(t))}{\sqrt{A(t)}},\\
\Delta V(t)={}&\int_t^{t_m}\lambda(A(v))\,dv,\qquad
h_m\ge(d/2)X^{-\eta}-c_m.
\end{aligned}
\tag{TJV1}
$$

Here $c_m\le e^{-\ell_X}$, $R_{\rm pp}\ge0$ eventually and
$|Q(x)|/\sqrt x\le H_Q$. The complete future and original compensation
remain. In particular the total-clock lag coefficient is $1-a$;
no estimate of $B-K(B)$ has entered this identity.

Put $v_i=\sqrt{A_i/X}$ and
$\mathcal S_i=G_a(A_i)-s_{A_i}\Delta V(t_i)$. The same coarse
coercivity calculation as EDH3 gives

$$
\frac{\mathcal S_i}{M_X}
\ge\frac{d(1-\eta)}8v_i+
       \frac{d(1-a)}{16v_i}-o(1).
$$

Indeed $A_i\ge\ell_X$ implies
$\log A_i/\log X\ge(1-\eta)/2$ eventually; use
$h_m\ge(d/4)X^{-\eta}$ and the original $t_i\ge\ell_X$.
The bounded stock allowance divided by $M_X$ tends to zero.
Thus both $\mathcal S_i$ and $G_a(A_i)$ are uniformly positive
eventually. This proof also applies to every real active clock.

### Reuse the full functional with the actual total-clock trajectory

Consider any cofinal sequence on which
$\mathcal G_X^A/(M_XL_X)$ is bounded. With
$x_i=t_i/\ell_X$, $h_i=\delta_i/\ell_X$ and
$v_X(x)=\sqrt{A(\ell_Xx)/X}$, the preceding residual bound controls
both tagged moments $\sum h_i v_i$ and $\sum h_i/v_i$.
N2's all-choice ordering applies to $A$ as well as $B$. OSP2's same
prefix/suffix argument therefore bounds $v_X$ above and away from zero
on every fixed $I_\theta=[1+\theta,2-\theta]$, uniformly in every tie.
This uses no global bound on $A/X$ or normalized response.

On this interior range $\log A/\log X\to1$. TJV1 gives the tagged
static terms
$(d/2)v_i+(d/8)(1-a)x_i/v_i-o(1)$, while its retained envelope integral
gives exactly OSP3 with $s_A,v_X$ in place of $s_B,u_X$.
Use the same bounded-variation product bounds and original mesh as
OSP3--OSP4, retaining every outgoing weight. Positivity permits dropping
only outside tags for this lower comparison. Consequently

$$
\begin{aligned}
\frac{\mathcal G_X^A}{M_XL_X}\ge{}&
 \frac d2\int_{I_\theta}v_X(x)\,dx
 +\frac d8(1-a)\int_{I_\theta}\frac{x}{v_X(x)}\,dx\\
&+\frac d8\int_{1+\theta\le r<z\le2-\theta}
       \frac{v_X(r)}{v_X(z)^2}\,dr\,dz-o(1).
\end{aligned}
$$

Apply JVM2 and JVM6's existing interval rescaling, first fixing
$\theta$ and then taking $\theta\downarrow0$. Any sequence violating
the resulting lower bound would be a bounded-response sequence, so the
argument covers the whole original family. AO5 and the same tagged
monotone-selector quadrature give
$\mathcal I_X^A-\mathcal G_X^A=o(1)$ throughout the original range;
this absolute quadrature statement needs no WRC6 comparison with $B$.
It follows that

$$
\boxed{\liminf\frac{\mathcal G_X^A}{M_XL_X}
=\liminf\frac{\mathcal I_X^A}{M_XL_X}
\ge R_{\rm joint}(1-a).}
\tag{TJV2}
$$

All lower limits are uniform over the original full windows and ties.
This strengthens AO4's scalar margin with the complete changing height,
without a short-interval hypothesis.

### Consume the pure-future and original-core comparisons on their own ranges

For the already existing uncompensated $\mathsf H$, APC2's same exact
account has lag coefficient $1$ and no local stock subtraction. The
preceding argument applies to it with $b=1$. Use JVM1's same formulas to
define $R_{\rm joint}(1)$: here $D_1(v)=2-6v^2$ and
$\nu_1=1/\sqrt3$. The positivity, logarithmic divergence, convex
integrand and smooth extremal in JVM3--JVM4 all hold at this endpoint,
so their same sufficient comparison and value apply. This verifies the
parameter interface; it introduces no new variational problem or
optimizing arithmetic source. FCT3--FCT5 then consume the margin on the
entire original range:

$$
\boxed{\liminf\frac{\mathcal P_X^H}{M_XL_X}
=\liminf\frac{\mathcal H_X^B}{M_XL_X}
=\liminf\frac{\mathcal I_X^H}{M_XL_X}
\ge R_{\rm joint}(1)>\frac d2.}
\tag{TJV3}
$$

The displayed lower limits may be infinite. Their equality follows
from the positive source-relative comparisons already proved in FCT;
it does not assert absolute $o(M_XL_X)$ differences.

On LDS2, DST4 transports TJV2 back to the original compensated response.
HC2 and CQ5 retain every original admissible-height head and the actual
continuous core account. Thus on that range

$$
\boxed{\liminf\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}
\ge R_{\rm joint}(1-a),}
\tag{TJV4}
$$

with the same lower margin for every original admissible-height head
and $\mathcal J_X$. The upper branch of this transport takes the
unrefereed LDS1 theorem as its cited input, exactly as in DST; TJV2--TJV3
themselves need no additional density input.

For $0<b_1<b_2\le1$, insert JVM2's positive optimizer for $b_2$ in the
$b_1$ comparison. Its extra term is
$(d/8)(b_2-b_1)\int_1^2x/u(x)\,dx>0$, so
$R_{\rm joint}(b_2)>R_{\rm joint}(b_1)$. Therefore TJV4 strictly raises
JVM6's margin wherever $Q_\eta>1$ in LDS2. Likewise
$R_{\rm joint}(1)>R_{\rm joint}(1-a)$, and the same comparison with
OSP5 at $b=1$ gives $R_{\rm joint}(1)>d/2$.

The original $a$ and its one-use credit have not been changed or spent
again. TJV3 concerns the original pure-future head; TJV4 concerns the
original compensated head only on its paid transport range. No fixed
clock-ratio ceiling, extra source, favorable window, or arithmetic
attainment is asserted. The selected signed upper remains unproved.

## The original witness comparator raises the full response margin

Keep the same original witness, fixed $d,\eta$, window, ceiling, all prime labels, weights and maximizing ties as in TJV. No new density or arithmetic sign input is used.

Let $m$ be the original witness, $\log m=X$, $F(m)\ge\gamma+dX^{-\eta}$, and let $m_0=\operatorname{lcm}(5040,m)$ with $d_0=\log(m_0/m)\in[0,\log5040]$. Reuse N1.1's literal legal comparator $p m_0$, including when $p\mid m_0$. For each original label $p$, $t=\log p$, N1.1 and nonnegative Euler increments give

$$
F(N_p)\ge\gamma+dX^{-\eta}-[f(X+d_0+t)-f(X)].
$$

Since $V_X(t)=F(N_p)-c_p$ and $c_p\le e^{-\ell_X}$, in particular at the original last label

$$
h_m=V_X(t_m)-\gamma\ge dX^{-\eta}-\frac{d_0+t_m}{X\log X}-e^{-\ell_X}
\ge(3d/4-\epsilon_X)X^{-\eta},\qquad\epsilon_X\to0.
\tag{WPH1}
$$

Here the decreasing derivative $f'=\lambda$ gives the first displayed cost bound, $t_m\le2\ell_X=(d/4)X^{1-\eta}\log X$, and $X^\eta/(X\log X)\to0$. This does not assume that $m_0$ belongs to the finite core domain or that $p$ is absent from it. The original full-domain maximization supplies the comparison. The original ceiling $R_X$ is unchanged.

Consume this stronger terminal height in the exact EDH2/TJV1 pressure identities. The old coarse coercivity and compact interior localization remain valid. On each fixed localized interior, the normalized static height term is now $(3d/4)v_X-o(1)$ instead of $(d/2)v_X-o(1)$; all other terms and the complete envelope-descent integral remain unchanged.

For the existing JVM notation $A=\int_1^2u$, the already proved identity $\inf_u A\mathcal D_b[u]=\mathcal C_b$, together with its attained scaling family, directly yields

$$
\inf_u\frac d8[6A+\mathcal D_b[u]]
=\frac d4\sqrt{6\mathcal C_b}
=\sqrt{3/2}\,R_{\rm joint}(b).
\tag{WPH2}
$$

This is reuse of JVM2's homogeneity, not a new generic variational theorem. In the existing interior substitution $x=hz+3\theta$, $u_X(x)=\sqrt h\,\widetilde u(z)$, the changed first term and both retained terms have the same lower factor $h^{3/2}$; $x\ge hz$ pays the lag term as before. First take the original source lower limit at fixed $\theta$ and then $\theta\downarrow0$. The bounded-response contradiction and all-tie quadrature are exactly those of OSP/TJV; the $\epsilon_X$ loss is $o(1)$ on this fixed compact interior.

Thus throughout the full original range $1-\Theta<\eta<1/2$, TJV2 and TJV3 improve to

$$
\liminf\frac{\mathcal G_X^A}{M_XL_X}
=\liminf\frac{\mathcal I_X^A}{M_XL_X}
\ge\sqrt{3/2}\,R_{\rm joint}(1-a),
\tag{WPH3}
$$

$$
\liminf\frac{\mathcal P_X^H}{M_XL_X}
=\liminf\frac{\mathcal H_X^B}{M_XL_X}
=\liminf\frac{\mathcal I_X^H}{M_XL_X}
\ge\sqrt{3/2}\,R_{\rm joint}(1).
\tag{WPH4}
$$

On the same full original range, EDH2/OSP4/JVM6 give for the original own-core compensated source

$$
\liminf\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}
\ge\sqrt{3/2}\,R_{\rm joint}(1-aQ_\eta).
\tag{WPH5}
$$

The same bound holds for the original admissible-height heads and $\mathcal J_X$ by the already paid HC2/CQ5 comparison. Only on LDS2 does DST4 additionally improve this to

$$
\liminf\frac{\mathcal G_{X,\mathcal T}}{M_XL_X}
\ge\sqrt{3/2}\,R_{\rm joint}(1-a),
\tag{WPH6}
$$

with the same admissible-height and integral consequences. WPH5 retains the original positive $1-aQ_\eta$ and the existing count suppliers' strict cuts. WPH6 retains DST's explicitly attributed unrefereed density input on its upper branch; WPH3--WPH4 use no such input.

All limits remain uniform over the original full windows and ties. This is a fixed-parameter quantitative strengthening for the same $d,\ell_X,M_X$; it does not obtain the gain by renaming the witness constant and thereby changing the original source. No compensation is spent twice, no source clock or future horizon is replaced, and the analytic minimizer is not asserted to be arithmetically attainable. The actual same-source boundary-minus-credit upper remains unresolved. No Lean/kernel verification or literature-priority claim is made.
