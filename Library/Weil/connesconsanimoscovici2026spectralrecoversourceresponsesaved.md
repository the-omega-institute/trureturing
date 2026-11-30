---
bibkey: connesconsanimoscovici2026spectralrecoversourceresponsesaved
authors: trureturing research synthesis
year: 2026
title: "Recover a source response from saved finite outputs"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/connesconsanimoscovici2026spectral.md#recover-a-source-response-from-saved-finite-outputs
claim: "Repository applications beginning with recover a source response from saved finite outputs. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](connesconsanimoscovici2026spectral.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/connesconsanimoscovici2026spectral.md#recover-a-source-response-from-saved-finite-outputs) records these sections in their original setting.

### Recover a source response from saved finite outputs

The previous response interval uses common Hilbert norms and a signed
old/new Gram. The original computation also retains the complete finite
Cauchy output and old approximate jet on modes $M+1$ through $2M$,
$M=32768$. These are stronger observations of the same source. Reuse them
before asking for another source, elementary sine or tail-moment supplier.
The new interface applies ordinary algebra and polynomial interpolation;
it asserts no new generic inequality or algorithm.

Keep the original real weighted space $W_F=w_FI$, $\kappa=33/32$, and

$$
u_F=v+r+C_{\rm phys}\ell,\qquad
v_m=\frac{(-1)^m}{2}C(m),\qquad
C(m)=\sum_{n=1281}^{M}\frac{z_n}{m+n},\qquad
\sum_n|z_n|\le Z.
$$

The saved source intervals and the exact384-bit source integers define
these same $z_n$. The smooth remainder has its existing bound
$\|r\|_{W_F}\le\epsilon_{\rm sm}$. Retain the old and zero-coordinate
directions $b=\mathsf Bv_b,d=\mathsf Bv_d$, with complete short features
$h_b,h_d$. Their actual jets are

$$
j_h(m)=\frac{2(-1)^m}{\pi m}
\left[xB_h(x^2)-s_mA_h(x^2)\right],\qquad x=M/m.
$$

The desired response is $\zeta=\kappa\langle u_F,d\rangle_{W_F}$.
The physical source, lift, reference form, weights and errors remain
unchanged. No relation between independently chosen interval endpoints
is asserted.

#### Eliminate the shared approximate symbol

The stored old finite jet $\widetilde j_b(m)$ uses the original
approximate symbol $\widetilde s_m$. It is not the actual physical
operator. All its coefficient and output uncertainty is retained.
For $0\le t\le1$, a coefficient bound supplies

$$
|A_b(t)|\ge
|h_{b,A_0}|-\sum_{k=1}^{55}|h_{b,A_k}|>0.
$$

Consequently each already saved finite jet determines an enclosing
interval for the SAME approximate symbol by

$$
\widetilde s_m=
\frac{xB_b(x^2)-\pi m(-1)^m\widetilde j_b(m)/2}{A_b(x^2)}.
$$

Use it with $h_d$ and the already saved $C(m)$ to evaluate one new
finite functional

$$
\widetilde\mu_{d,\rm fin}
=\frac{\kappa w_F}{\pi}
\sum_{m=M+1}^{2M}\frac{C(m)}m
\left[xB_d(x^2)-\widetilde s_mA_d(x^2)\right].
$$

This is a new contraction of old outputs. It does not repeat their
Cauchy convolution, old jet evaluation or elementary sine evaluations.
Failure to certify the nonzero denominator stops this interface;
there is no midpoint division or precision retry.

#### A tail interpolation from the same saved source outputs

Set $U(x)=\sum_nz_n/(1+(n/M)x)$, so that $C(m)=U(M/m)/m$.
Use exactly13 saved sample modes

$$
m_i=M+1+\left\lfloor\frac{i(M-1)}{12}\right\rfloor,
\quad x_i=M/m_i,\quad U_i=m_iC(m_i),\quad 0\le i\le12.
$$

Their rational nodes satisfy $1/2\le x_i<1$ and are distinct. Let
$P_{12}$ be their explicit Lagrange interpolation polynomial. Every
coefficient retains the saved sample uncertainty, including its
amplification by the interpolation bases.

Apply the classical reciprocal-kernel difference formula in Carl de Boor,
[*Divided Differences*](https://arxiv.org/abs/math/0502036v1),
section7 Example8 equations(38)–(39), together with the interpolation
remainder in section1 Example6 equation(16). With $a_n=n/M\in(0,1]$,

$$
U(x)-P_{12}(x)=
(-1)^{13}\prod_{i=0}^{12}(x-x_i)
\sum_n\frac{z_na_n^{13}}
{(1+a_nx)\prod_{i=0}^{12}(1+a_nx_i)}.
$$

For one kernel $1/(1+ax)$, multiply its interpolation error by
$1+ax$. The resulting degree13 polynomial vanishes at every $x_i$;
evaluation at $x=-1/a$ determines its leading factor as
$(-a)^{13}/\prod_i(1+ax_i)$. Summing over the signed source coefficients
gives the displayed identity. This uses no positivity of those coefficients.

For $0\le x\le1/2$, each $|x-x_i|\le x_i$, and
$a/(1+ax_i)$ increases on $0\le a\le1$. Thus

$$
|U(x)-P_{12}(x)|\le
E_U:=Z\prod_{i=0}^{12}\frac{x_i}{1+x_i}.
$$

This bound uses signed source coefficients through their absolute sum;
it assumes neither positivity nor a fitted empirical remainder.
For $m>2M$, replacing $C(m)$ by $P_{12}(M/m)/m$ therefore has weighted
principal-source error at most

$$
\delta_v=\frac{\sqrt{w_F}E_U}{2\sqrt{2M}},
$$

because $\sum_{m>2M}m^{-2}\le(2M)^{-1}$. The finite band is unchanged.
The old source-power polynomial was not retained and is not regenerated;
this polynomial is obtained directly from the saved outputs.

#### Reuse the saved real kernels and physical errors

Write $L(x)$ for the original approximate smooth symbol polynomial,
and set

$$
F_0=P_{12}\bigl(xB_d(x^2)-L(x)A_d(x^2)\bigr),\qquad
F_1=P_{12}A_d(x^2).
$$

The original archived real kernels use the normalization

$$
K_q=M^{q-1}\sum_{m\ge2M+1}m^{-q}.
$$

Their saved range covers every coefficient used here. The nonoscillatory
tail term is exactly

$$
\widetilde\mu_{d,\rm tail}
=\frac{\kappa w_F}{\pi M}\sum_p(F_0)_pK_{p+2}.
$$

The existing phase-gap cap and Abel estimate bound the omitted oscillatory
part by

$$
R_{\rm osc}=\frac{2\kappa w_F}{\pi(2M+1)^2}
\left[\sum_p|(F_1)_p|\left(\frac M{2M+1}\right)^p\right]
\mathrm{PhaseCap}.
$$

No new phase, logarithm, sine or Hurwitz kernel is supplied.
The global approximate-symbol error still has to be paid. The inherited
uniform symbol allowance gives a jet error $\beta_d$; use the original
Hilbert error contract

$$
R_{\rm fun}=\kappa\left[J_d\delta_v+(P+\delta_v)\beta_d\right],
\quad J_d\ge\|j_d\|_{W_F},\quad P\ge\|v\|_{W_F}.
$$

Here $J_d$ denotes a norm upper, rather than the squared-norm upper used
in the earlier Gram sections. In this application it is bounded by the
saved physical norm plus the saved sharp forward error. Thus the actual
principal pairing is enclosed by the finite and nonoscillatory terms
with radius $R_{\rm fun}+R_{\rm osc}$.

For the mixed source, reuse the saved $a=P_0\ell$ and weighted physical
kernel $K_0$. One new cached action $a^TK_0$, followed by its contraction
with $h_d$, supplies $\kappa a^TK_0h_d$. Its physical Gram error is paid
using the original homogeneous error coefficient and the saved lift
norm. Add the separate smooth and proxy-forward allowances. The kernel
already contains the original far weight and is not assumed PSD.
These operations give an enclosure of the actual $\zeta$; intersect it
with the previous interval and stop on inconsistency.

The fixed1024-working/640-export application gives the following
outward displays; the packet's exact rational bounds and640-bit
interval endpoints remain authoritative.

| Quantity | Enclosure or directed bound |
|---|---:|
| Nonzero old $A_b$ absolute lower |$>1037.446293$|
| Source absolute-sum upper $Z$ |$<2161.865701$|
| Uniform interpolation error $E_U$ |$<0.016074441$|
| Principal-source tail norm error $\delta_v$ |$<0.000017270703$|
| Functional interpolation/symbol error $R_{\rm fun}$ |$<0.000066044862$|
| Oscillatory tail allowance $R_{\rm osc}$ |$<0.000584639478$|
| Physical mixed error allowance |$<4.458569\times10^{-65}$|
| Smooth remainder allowance |$<5.240841\times10^{-12}$|
| Proxy forward allowance |$<3.723887\times10^{-67}$|
| Previous $\zeta$ |contained in$[-8.423006305,0.178343401]$|
| New $\zeta$ |contained in$[-7.591449537,-7.590148168]$|
| Previous fixed all-real lower, rounded down |$-0.484608778$|
| Retained fixed all-real lower, rounded down |$-0.472489776$|
| Previous energy-endpoint all-real lower, rounded down |$-0.687084970$|
| Retained energy-endpoint all-real lower, rounded down |$-0.674685242$|

The actual same-source response interval is strictly narrower, and both
retained paid lower bounds strictly improve. Both exclusion flags remain
false. All four saved bounding quadratics select the new lower zeta
endpoint; this constructs no source realizing that endpoint and supplies
no negative actual paid value. Even after the response is localized to
this narrow negative interval, these particular paid estimates do not
establish positivity. Further sharpening of this scalar alone has not
been shown sufficient.

The application binds16 invoked and66 inherited paths. Stored assembly
time is<1.118949seconds, excluding serialization. The old producers and
accepted fixtures are reused without replay.

The reusable packet retains the recovered approximate finite symbols,
13 interpolation coefficients and nodes, and physical left-kernel
action. They remain observations and enclosures of the same source;
they do not identify arbitrary interval choices with realizable rows.
The [source, exact packet and README](https://github.com/the-omega-institute/trureturing-experiments/tree/d4741a6243a16170ee2634c7cb6e9f18fc34fb0c/docs/reports/weil-c27) retain source
SHA256 `da93886e4aa00ef58ab4c446486c671996f6f22eaed8d251b7fa8d6d064d94d2` and packet SHA256 `2f6fa2f46f91dfa0449d5bec2523cdbd91a0e7587284f8e417ccb5bd2068ee03`.

The application uses one fixed13-node interpolation and the original
finite band, at1024 working/640 export bits. It repeats no old producer
or accepted fixture and performs no source/parameter/precision/cutoff
scan. It reuses the previous plane bound with the new response interval
and the same saved transported theta and actual-row positive-energy
upper. Stronger earlier floors remain retained. A positive paid floor
would exclude only the specified recipe or monotone pricing family;
a negative lower remains inconclusive for its actual sign. No claim is
made about an actual smaller-charge center, full-border or cofinal
positivity, Robin or RH. This is an application of known interpolation,
scalar algebra and the existing physical certificates; no generic
theorem, novelty or Lean proof is asserted.


### Bound the value of further response-only refinement

The cached-source response is now localized, but both paid lower
certificates remain negative. Before requesting a narrower response,
keep the same source, finite parameters, transported-theta endpoints,
prices and directed quadratic coefficients. Only a nonempty closed
subinterval $J\subseteq I=[z_-,z_+]$ may change, including a singleton.
This restriction defines the certificate algorithm being tested; it
places no new restriction on the actual source.

For each saved theta endpoint $e$ and each of the two saved recipes,
write its rational coefficient lower model as

$$
q_{e,J}(z)=A_ez^2+2B_ez+C_e-2R_e\sup_{u\in J}|u|,
\qquad A_e>0,\quad R_e\ge0.
$$

Whenever the actual response also satisfies $\zeta\in J$, the
previous derivation gives a valid LOWER certificate

$$
L(J)=\min_e\min_{z\in J}q_{e,J}(z).
$$

The algebraic ceiling below holds for every such subinterval, including
ones that are not established to contain the actual response. Those
unjustified subintervals do not supply actual energy lower bounds.

Removing the nonnegative linear-radius debit gives the more optimistic
polynomial $p_e(z)=A_ez^2+2B_ez+C_e$. For every $z\in I$, write
$z=(1-t)z_-+tz_+$, $0\le t\le1$. Direct expansion yields

$$
p_e(z)=(1-t)p_e(z_-)+tp_e(z_+)
-A_et(1-t)(z_+-z_-)^2
\le U_e:=\max\{p_e(z_-),p_e(z_+)\}.
$$

Thus, for EVERY allowed refinement, without choosing its endpoints,

$$
L(J)\le\min_eU_e.
$$

If $L_0$ is the already retained lower certificate for that recipe,
retaining it after a refinement gives

$$
\boxed{
\max\{L_0,L(J)\}
\le C_{\rm cert}:=\max\{L_0,\min_eU_e\}.
}
$$

The right side bounds the output strength of this unchanged LOWER
certificate algorithm. It is not an upper bound for the actual energy,
a constructed negative row or an exclusion of the paid family itself.
A strictly negative $C_{\rm cert}$ excludes positive certification by
response-only narrowing, even with exact knowledge of the response.
A nonnegative ceiling leaves this diagnostic inconclusive. Recomputing
coefficients, changing theta constraints, prices, projections or joint
source information lies outside this statement.

The exact-rational application gives the following directed displays.
Lower certificates round down; certificate CEILINGS round up. The
saved fractions remain authoritative.

| Quantity | Fixed recipe | Energy-endpoint recipe |
|---|---:|---:|
| Current retained lower, rounded down |$-0.472489776$|$-0.674685242$|
| Optimistic ceiling at lower theta endpoint |$<-0.472470198$|$<-0.674665225$|
| Optimistic ceiling at upper theta endpoint |$<-0.460850945$|$<-0.663035940$|
| Retained scalar-refinement certificate ceiling |$<-0.472470198$|$<-0.674665225$|

Both recipe flags are true: with the specified coefficients and all
other inputs fixed, no response-only interval refinement can make
these lower certificates positive. This includes a hypothetical exact
response and even waives the nonnegative linear-radius debit. The
result does not exclude actual paid positivity or yield a negative
physical source. It gives no restriction on a new bound that changes
the projection, directed coefficients, prices or joint source
constraints.

The single exact-rational application stores assembly time<0.041523
seconds, excluding serialization. Its eight endpoint evaluations and
two retained caps are new; the original plane and source suppliers
are not repeated.

The [source, exact rational packet and README](https://github.com/the-omega-institute/trureturing-experiments/tree/b4c455e129b6958ab07493ce78847369b5c56f16/docs/reports/weil-c27)
retain source SHA256 `bc523a5b5392e37f6cbcbb8da27151a39cd3f2e216633e01bb51ff03cd1e1baf` and packet SHA256
`f4e444527b6e471b710734e702d9d31067a73eac59cab985a358900213729f1a`. The new application reads only the accepted response
packet and uses exact rational endpoint arithmetic. It performs eight
new polynomial endpoint evaluations and two recipe caps, with no
plane-floor call, old scientific producer/accepted fixture replay or
parameter/source/precision/cutoff scan. This applies elementary
convexity; no generic theorem, novelty or Lean proof is claimed.

#### A source-dependent complement is a different missing supplier

The preceding ceiling does not constrain an improved projection using
new joint information. To specify one such missing quantity, keep the
SAME actual finite form $Q=Q_\varepsilon$, $b=-Q(y_0,y_0)>0$ and
$v=\rho+(g/b)y_0$, with $a=Q(v,v)>0$. In this subsection write
$\theta:=Q_\varepsilon(f,y_0)=\theta_\varepsilon$ for the transported
response, rather than the earlier $Q_R$ response. Set

$$
s=Q(f,v)=\gamma\zeta+\omega\theta,\qquad
f_\perp=f+(\theta/b)y_0-(s/a)v.
$$

Then $f_\perp$ is $Q$-orthogonal to $y_0,v$. Under the inherited
negative-index-one contract its complement is nonnegative, and

$$
Q(f,f)=-\theta^2/b+s^2/a+R,\qquad
R=Q(f_\perp,f_\perp)\ge0.
$$

Reuse the full comparison before projection, not merely its weaker
lower bound $\mathcal E_{D,k}\ge F$. For $u=\alpha-\alpha_0$ and
$x=y_0+f+u\rho$, the existing actual-form comparison is

$$
\mathcal E_{D,k}(\alpha)\ge k\alpha^2+D+Q(x,x).
$$

Keep $H=k+h>0$ and $A_0=k\alpha_0+g+c\theta+\gamma\zeta$.
The exact square completion is

$$
k\alpha^2+D+Q(x,x)
=H\left(u+\frac{A_0}{H}\right)^2+F(\theta,\zeta)+R.
$$

The old projection discards $R$. Since steering by $\rho$ stays in
the retained plane, the same residual remains after minimizing the
real steering coefficient, so

$$
\mathcal E_{D,k}(\alpha)\ge F(\theta,\zeta)+R.
$$

Consequently an independently certified common-source lower
$R\ge r>0$ with $L(I)+r>0$ would make that paid comparison positive
for every real steering coefficient. This condition is sufficient;
no positive $r$ is supplied here, and it is not a necessary condition
for positivity of the actual comparison. Here $L(I)$ must lower this
same $F$; the residual cannot be added to a separate earlier bound
whose derivation did not retain this decomposition.

For a concrete further real reference row $e$ in this controlled form
domain, remove its SAME-plane
components:

$$
e_\perp=e+\frac{Q(e,y_0)}b y_0-\frac{Q(e,v)}a v,
\qquad T=Q(e_\perp,e_\perp)>0.
$$

On the nonnegative complement, the standard Cauchy inequality gives

$$
R\ge\frac{|Q(f,e_\perp)|^2}{T},
$$

with the common-source cross

$$
Q(f,e_\perp)=Q(f,e)+\frac{\theta}bQ(y_0,e)
-\frac{s}aQ(v,e).
$$

Thus a common-realization enclosure $\ell\in[\ell_-,\ell_+]$ for
this cross and a positive upper $T\le T_{\rm up}$ would supply
$r=\operatorname{dist}(0,[\ell_-,\ell_+])^2/T_{\rm up}$, provided
the actual $T>0$ and all original form/source/physical conditions hold.
If the cross interval contains zero this route supplies only $r=0$.
The additional signed source response and the nondegenerate complement
row are missing; assigning independent interval endpoints or naming a
nonnegative residual does not supply either. A counterexample row from
the older scalar relaxation lay in the retained plane and had $R=0$;
its already documented exclusion does not prove a positive lower for
the actual source's residual.

This is the existing negative-index-one projection and Cauchy argument
applied to a stated missing interface. It neither constructs a new
physical row nor proves actual paid/center/full-border/good-block or
cofinal positivity, Robin or RH.


#### Use the saved raw-coordinate cap as a complement response

The existing absolute-coordinate certificate can be tested against the
same projection without supplying a new physical far row. Keep the real
finite form and all common-source/domain assumptions above. In the
original block factorization, the tail of $T$ is the identity and its
first row is $-\Sigma_{0,\mathrm{tail}}/\Sigma_{00}$. Therefore the real row

$$
n=(1,\Sigma_{0,\mathrm{tail}}/\Sigma_{00})
$$

satisfies $Pn^*=0$ and $n[0]=1$. With $\delta=-\Sigma_{00}>0$, define
$\xi=-\delta n$. Since $Q=\gamma P-e_0e_0^*/\delta$,

$$
Q\xi^*=e_0,\qquad Q(\xi,\xi)=-\delta,\qquad Q(f,\xi)=f[0].
$$

This is a reference row in the same full finite real form domain; it is
not asserted to be a new source-generated far row. Write
$\lambda=y_0[0]$ in the RAW original coordinate, so $v[0]=\lambda\omega$.
Removing the same $y_0,v$ components gives

$$
\begin{aligned}
T_\xi&=Q(\xi_\perp,\xi_\perp)
=-\delta+\frac{\lambda^2}{b}-\frac{\lambda^2\omega^2}{a}
=-\delta+\frac{\lambda^2t}{ba},\\
\ell_\xi&=Q(f,\xi_\perp)
=f[0]+\lambda\left(\frac{t\theta}{ba}
-\frac{\gamma\omega\zeta}{a}\right).
\end{aligned}
$$

Here $\theta=\theta_\varepsilon$ is still the transported response.
The accepted cap $C\ge|f[0]|$ and $\lambda$ use the same raw units,
with no division by $\sqrt\delta$. This follows from the saved
$\lambda=\alpha_0\rho[0]+\beta_J[0]$ definition and the original
homogeneous coordinate-cap derivation. A cap for source energy would
not be interchangeable with $C$.

Let $I_d$ enclose the second term of $\ell_\xi$ using the saved
common-source responses and shared finite parameters. Then
$I_\ell=[-C,C]+I_d$ encloses the actual $\ell_\xi$. Under a certified
$0<T_\xi\le T_{\xi,\mathrm{up}}$, the preceding PSD Cauchy estimate gives

$$
r_\xi=\frac{\operatorname{dist}(0,I_\ell)^2}{T_{\xi,\mathrm{up}}}
\le R.
$$

The implementation requires a strictly positive directed lower for
$T_\xi$ before division. A zero-containing cross gives $r_\xi=0$;
an unresolved norm sign also supplies no positive gain. Algebraic
identities come from the same reference form, not overlap of separately
evaluated scalar intervals.

For each paid recipe let $L_F$ be the saved lower for precisely the
$F$ in the full $F+R$ decomposition. The augmented lower is $L_F+r_\xi$;
only afterward take its maximum with the previously retained lower.
Adding $r_\xi$ directly to an unrelated older lower would not follow
from that decomposition.


The single saved-scalar application certifies that this projected
coordinate direction is nondegenerate, but its cross interval contains
zero:

| Quantity | Outward range or exact result |
|---|---|
| $T_\xi$ | $[3.460702373153308560,3.460702373153308561]\cdot10^{-31}$ |
| $I_d$ | contained in $[-2.135953295,-2.133377122]\cdot10^{-16}$ |
| $I_\ell$ | contained in $[-6.503116871,2.233786454]\cdot10^{-16}$; exact saved interval contains0 |
| Certified $r_\xi$ | $0$ |
| Fixed retained lower | unchanged, $-0.472489775052793370265\ldots$ |
| Energy-endpoint retained lower | unchanged, $-0.674685241069653953208\ldots$ |

Thus this use of the saved absolute coordinate cap supplies no positive
residual gain. It does not show that the actual residual is zero or
that an actual paid energy is negative.

The entire saved $I_d$ is inside $[-C,C]$, where the accepted cap is
$C>4.367163575891468984\cdot10^{-16}$. To see the resulting limitation
of these particular observations, use the exact common plane row

$$
f_H=-\frac{\theta}{b}y_0+
\frac{\gamma\zeta+\omega\theta}{a}v.
$$

It satisfies $Q(f_H,y_0)=\theta$ and $P(f_H,w)=\zeta$; the latter
follows from $w=v-\omega y_0$ and $w[0]=0$. It also has
$f_H[0]=-d$ and $R(f_H)=0$. Consequently the two responses and this
absolute-coordinate cap ALONE permit zero residual for every common
realization covered by these enclosures. This does not assert that
$f_H$ satisfies every earlier scalar constraint, a paid sign or the
original source-to-row image condition. A positive residual lower for
the actual source still needs a noncancellation relation for
$f[0]+d=f_\perp[0]$, or another residual direction.

The [source, directed interval packet and README](https://github.com/the-omega-institute/trureturing-experiments/tree/d7497eef7232569ed88113c4d1cdc7e2ec7342ef/docs/reports/weil-c27)
retain source SHA256
`47f34f89cfddfecb581fe626415d303df64de0b5c5004935ebfb0c42285c0a19`
and packet SHA256
`7f6c5d4dc3175e4cd508aadef54d65588bf4c003fddfd01f1c22f8b1748198bb`.
The one1024-working/640-export application stores assembly time<0.580244
seconds, excluding serialization. It reads four accepted scalar
packets, makes one coordinate-complement application and two lower
additions, with no old plane-floor/source/matrix/inverse/solve/tail
supplier or accepted scientific fixture replay and no parameter,
source, precision or cutoff scan/retry.

This applies the existing projection and PSD Cauchy inequality. No new
generic theorem, literature novelty or Lean proof is claimed. All
original common-form, source-energy and physical-error premises remain;
actual paid/center/full-border/good-block/cofinal positivity remains unresolved.

#### Supply a signed raw coordinate from the same cached source

The missing observation can be supplied without regenerating the source.
Keep the original physical map $f=\kappa u_F^*W_FB$ with $B=R_FV$ and
$\kappa=33/32$. Let $e_0$ be the first coordinate of the same18-column
lift, $b_0=Be_0$, and $h_0=(P_0D_{\rm phys}V)e_0$. Then

$$
f[0]=\kappa\langle u_F,b_0\rangle_{W_F}.
$$

This is the raw coordinate used above, with no division by $\sqrt\delta$.
The saved full physical Gram bound supplies
$N_0=\sqrt{G_{00,\mathrm{up}}}\ge\|b_0\|_{W_F}$; its original weight
already belongs to $W_F$ and it contains no $\kappa$ factor. The lift
cap is $L_0=\sqrt{(V^*V)_{00}}$. The accepted forward and mixed-error
certificates are uniform coefficients times a lift norm cap. Their
transport by $L_0/L_b$ therefore applies to this new direction;
it is not an empirical scaling of an error measured on one vector.

Use the stored approximate symbols, source interpolation polynomial
and left physical-kernel action on the first feature column. The
finite principal pairing and analytic tail are evaluated only for
this new column. The mixed term is one new112-component dot product
of the stored left-kernel row with $h_0$, multiplied once by $\kappa$.
No kernel positivity is assumed.

Write $N_{\mathrm{pr}}$ for the saved principal-source norm cap, $\Delta$ for the
saved source-tail interpolation error, $\epsilon_0$ for the transported
physical forward error and $\epsilon_{\rm sm}$ for the saved smooth
source remainder. If $A_{0,k}$ are the new first-column
jet coefficients and $\sigma$ is the original uniform symbol error,
the new symbol-jet allowance is

$$
\beta_0=\operatorname{UP}\frac{2\sqrt w\,\sigma}{\pi\sqrt M}
\sum_{k=0}^{55}|A_{0,k}|\left(\frac M{M+1}\right)^{2k},
\qquad M=32768.
$$

The actual-symbol jet norm is at most $N_0+\epsilon_0$. Consequently
the source/symbol allowance is

$$
\kappa\bigl((N_0+\epsilon_0)\Delta+(N_{\mathrm{pr}}+\Delta)\beta_0\bigr).
$$

Pay the new analytic-tail Abel allowance and transported two-sided
physical mixed error separately, together with
$\kappa\epsilon_{\rm sm}N_0$ and $\kappa N_{\mathrm{pr}}\epsilon_0$.
The approximate symbols are not substituted for actual symbols
without this allowance. The smooth polynomial uses its640-bit export
grid; the uniform symbol error uses its832-bit analytic grid.

Intersect the resulting signed interval $I_0$ with the original
$[-C,C]$. The same-source residual observation is now
$I_{\ell,\mathrm{new}}=(I_0+I_d)\cap I_\ell$, using the SAVED plane
offset and complement norm. An empty intersection stops the application.
With the inherited positive norm certificate, reuse

$$
R\ge r_{\xi,\mathrm{new}}=
\frac{\operatorname{dist}(0,I_{\ell,\mathrm{new}})^2}
{T_{\xi,\mathrm{up}}}.
$$

As before, add this only to the lower of the SAME $F$, then take the
maximum with the previously retained lower. Signed-coordinate
separation, residual gain and paid positivity are separate tests.


The single1024-working/640-export application gives these outward
results; exact saved fractions remain authoritative:

| Quantity | Directed range or lower certificate |
|---|---|
| Raw $f[0]$ | $[2.200218370,2.201145838]\cdot10^{-16}$ |
| New $f_\perp[0]$ enclosure | $[6.426507665,6.776871553]\cdot10^{-18}$ |
| Residual lower $r_{\xi,\mathrm{new}}$ | $\ge0.0001193399383345589672>0$ |
| Fixed retained lower | $\ge-0.472370436$; exact saved lower is still negative |
| Energy-endpoint retained lower | $\ge-0.674565902$; exact saved lower is still negative |

Both paid recipes improve by the same saved residual lower, but neither
certificate is positive. Under the inherited common-source/form and
physical-error premises, this additional signed observation rules out
zero residual for the actual row in this direction. It does not assert
that every row satisfying the older observations has positive residual;
the older zero-residual plane construction remains valid for those
older observations alone. A negative retained lower does not establish
negative actual paid energy.

The source and packet retain SHA256
`a8f9133a4dd8a574fc9a3b7db27cfc1e2d9722764b444fc31cdd636fcd653a12`
and
`12cd1ff9de20ab9083d27ddae812d415ec37c95520de619a6f9813304c2081a5`.
Assembly time is<1.073261seconds, excluding serialization. The consumer
reads ten accepted packets, makes one new finite principal functional,
one new cached analytic-tail application and one new short mixed dot.
It makes no source recovery/interpolation, physical left-kernel action,
quadratic/matrix/inverse/solve/moment/sine/phase supplier or plane-floor
call. No old producer or accepted scientific fixture is replayed;
there is no parameter/source/precision/cutoff scan or retry.

This is a new source-specific application of the existing projection,
error transport and PSD Cauchy argument, with no new generic theorem,
literature novelty or Lean claim. Actual paid/center/full-border/good-block
and cofinal positivity remain unresolved.

The [source, directed interval packet and README](https://github.com/the-omega-institute/trureturing-experiments/tree/3366fa48c777581c99fdb0d5c132b1615285cfd0/docs/reports/weil-c27) retain this application and its original input bindings.


#### Replace one coordinate by the complete same-source far row

Further precision on a single coordinate cannot supply arbitrary
residual gain. Keep the saved cross interval $I_\chi$ and positive
norm interval $[T_{\xi,\mathrm{lo}},T_{\xi,\mathrm{up}}]$. Set
$U_\chi=\max_{x\in I_\chi}|x|$. For any justified refinement $J$ and
norm upper $T_{\mathrm{up,new}}$ enclosing the SAME actual quantities,

$$
\frac{\operatorname{dist}(0,J)^2}{T_{\mathrm{up,new}}}
\le C_\xi:=\frac{U_\chi^2}{T_{\xi,\mathrm{lo}}}.
$$

Indeed $\operatorname{dist}(0,J)\le|f_\perp[0]|\le U_\chi$ and
$T_{\mathrm{up,new}}\ge T_\xi\ge T_{\xi,\mathrm{lo}}>0$.
With the SAME saved plane lower $L_F$ and all other inputs fixed,
the retained LOWER certificate can therefore be no greater than
$\max\{L_{\mathrm{previous}},L_F+C_\xi\}$. This bounds the strength
of this one-coordinate certificate; it is not an upper bound on the
actual residual or paid energy. A negative ceiling rules out positive
certification by that refinement alone, including exact knowledge of
the coordinate and its dual norm.

The full fixed row is a different observation. Keep
$f=\kappa u_F^*W_F B$ in its original18-coordinate lift. The first
coordinate is already saved. Each remaining original basis column is
now supplied once from the SAME accepted source caches, yielding a
joint containing box for $f$. Completeness here means all18entries in
this fixed reduced lift; the unbounded support/source family remains
separate. This constructs no new source and makes
no assertion that independently chosen box endpoints are jointly
attainable. Shared source and error terms do not invalidate a containing
box; evaluating the finite expressions on that box remains conservative.

For each $j=1,\ldots,17$, use the saved feature column $h_j$, lift norm
cap $L_j=\sqrt{(V^*V)_{jj}}$, and physical norm cap

$$
N_j=\sqrt{(G_{\mathrm{far,up}})_{jj}}\ge\|Be_j\|_{W_F}.
$$

The accepted FULL physical Gram Loewner majorant supplies each diagonal
bound. Its original weight is already included, with no factor of
$\kappa$. Reuse the established symbol/source/forward/smooth/mixed
allowances on the new columns, including each new Abel allowance.
The uniform physical errors scale by the SAME $L_j/L_b$ contract.
The stored left-kernel row supplies all17 mixed centers in one matrix
product. The masked kernel is not assumed PSD. Coordinate0 is reused
without another finite or analytic-tail evaluation.

Let $R_{\mathrm{ref}}$ be the saved positive reference inverse and use
the original elimination map $T$, whose first row is
$-\Sigma_{0,\mathrm{tail}}/\Sigma_{00}$ and whose tail is the identity.
Keep

$$
P=TR_{\mathrm{ref}}T^*,\quad
\delta=-\Sigma_{00}>0,\quad
Q=Q_\varepsilon=\gamma P-e_0e_0^*/\delta\le Q_{\mathrm{true}}.
$$

This is the SAME lower comparison form, rather than a newly computed
inverse. The finite rows $\rho,\beta_J$, reference $\alpha_0$ and
$y_0=\alpha_0\rho+\beta_J$ remain unchanged. With $z=fT$, one new
reference action $R_{\mathrm{ref}}z^*$ supplies three contractions:

$$
\begin{aligned}
p_{ff}&=zR_{\mathrm{ref}}z^*,\\
p_{fy}&=(y_0T)R_{\mathrm{ref}}z^*,\\
p_{f\rho}&=(\rho T)R_{\mathrm{ref}}z^*.
\end{aligned}
$$

They give the joint same-source observations

$$
\begin{aligned}
q_{ff}&=Q(f,f)=\gamma p_{ff}-f[0]^2/\delta,\\
\theta_*&=Q(f,y_0)=\gamma p_{fy}-f[0]y_0[0]/\delta,\\
r_*&=Q(f,\rho)=\gamma p_{f\rho}-f[0]\rho[0]/\delta.
\end{aligned}
$$

These use the raw coordinate with its original $\kappa$ factor.
The new $\theta_*$ encloses the SAME actual transported response;
it is supplied directly from the full row and comparison form.
Saved-interval overlap checks detect inconsistencies. The shared
source/form construction supplies the identities; overlap alone does
not establish them.

Reuse $b=-Q(y_0,y_0)>0$, $g=Q(\rho,y_0)$, $h=Q(\rho,\rho)$ and
$a=h+g^2/b>0$. With $s_*=r_*+(g/b)\theta_*$, the complete positive
orthogonal residual is

$$
R_{\mathrm{full}}=q_{ff}+\theta_*^2/b-s_*^2/a\ge0.
$$

Its directed lower is combined with the saved coordinate residual
lower by a MAXIMUM, since both bound the SAME residual. Only afterward
is it added to the cached SAME-$F$ plane lower. The two residual
lower bounds are never added to each other.

There is also a direct route retaining the joint row throughout the
all-real steering completion. For $u=\alpha-\alpha_0$, the SAME
comparison quadratic is

$$
\begin{aligned}
k\alpha^2+D+Q(y_0+f+u\rho,y_0+f+u\rho)
={}&(k+h)u^2+2A_*u+C_*,\\
A_*={}&k\alpha_0+g+r_*,\\
C_*={}&k\alpha_0^2+D-b+2\theta_*+q_{ff}.
\end{aligned}
$$

Under $k+h>0$, its minimum over all real steering coefficients is
$C_*-A_*^2/(k+h)$. A directed interval lower gives another valid
lower for the original paid comparison. Keep the maximum of this
new direct lower, the complete-residual plane lower and the previous
retained lower. They are alternative lower estimates, not summands.
An upper endpoint for the minimum of this LOWER comparison form is
not an upper bound for the actual paid energy.

The single1024-working/640-export application separates three outcomes:
the saved-coordinate ceiling is negative for both retained recipes,
the complete fixed row is supplied, and this rectangular row enclosure
does not improve either paid lower. Exact saved fractions are
authoritative; the following displayed intervals are outward.

| Quantity | Directed range or lower certificate |
|---|---|
| Coordinate-only residual-certificate ceiling $C_\xi$ | $[0.000132707130189352722726116,\ 0.000132707130189352722726117]$ |
| Fixed coordinate-only retained-certificate ceiling | $[-0.472357067922604017542290,\ -0.472357067922604017542289]$ |
| Energy-endpoint coordinate-only retained-certificate ceiling | $[-0.674552533939464600486126,\ -0.674552533939464600486125]$ |
| Complete-row residual interval | contained in $[-7.352650,\ 7.352650]\cdot10^{194}$ |
| Retained residual lower | unchanged, $\ge0.0001193399383345589672$ |
| Fixed direct all-real lower | exact saved lower lies in $[-1.393700,\ -1.393699]\cdot10^{193}$ |
| Energy-endpoint direct all-real lower | exact saved lower lies in $[-1.398417,\ -1.398416]\cdot10^{193}$ |
| Fixed retained paid lower | unchanged; exact lower lies in $[-0.472370435114458811297816,\ -0.472370435114458811297815]$ |
| Energy-endpoint retained paid lower | unchanged; exact lower lies in $[-0.674565901131319394241652,\ -0.674565901131319394241651]$ |

Thus exact refinement of this one coordinate and its dual norm cannot
certify a positive paid lower while the other saved inputs are fixed.
This conclusion concerns the specified lower algorithm, not the actual
residual or paid energy. It does not exclude another joint observation
or a stronger plane lower.

The rectangular joint row remains a valid containing set, but it loses
useful accuracy under the reference contractions. All17 new raw
coordinate widths are at most $1.281033\cdot10^{-19}$. Their stored
finite-evaluation widths are below $2.490399\cdot10^{-43}$, whereas the
separately paid source and Abel allowances are on the $10^{-22}$ to
$10^{-20}$ scales. The resulting positive-reference quadratic interval
is contained in $[-5.871461,\ 5.871461]\cdot10^{96}$; even its sign is
not resolved by interval evaluation. The exact quadratic is nonnegative
under the inherited reference-form premises. Its wide interval does not
contradict that fact.

This diagnoses failure of the present rectangular error transport, not
negative actual energy or failure of the common source. Merely reducing
arithmetic roundoff while keeping these analytic error allowances and
the same rectangular contraction does not remove those allowances.
A stronger use of the row would need a justified estimate preserving
shared-source relations through the reference metric, or another
independently stronger bound. No such improvement is certified here,
and no retry or direction/precision/parameter scan is performed.

The source and packet retain SHA256
`74e900b9d40834c07bc2dc4fd7b37e1bb025542933a1c48073d08a8265bffc41`
and
`00b9e4bdd8a99da4d6fdafc696d313bd43e4060e1ba7d8cec316f7cc5bcb7707`.
The packet is42121bytes; assembly time is<9.746238seconds, excluding
serialization. It reads16 immediate accepted packets, reuses coordinate0,
and makes17 new finite functionals,17 new cached analytic-tail
applications, one17-output mixed product, one reference action, three
reference contractions and two direct minima. It makes no source
recovery/interpolation, physical left-kernel action, old reference
quadratic, inverse, solve or old plane-floor call. Accepted producers,
scientific helpers' tests and fixtures are not replayed.

This is a source-specific application of existing interval enclosure,
projection and scalar square completion, with no generic theorem,
literature novelty or Lean proof claim. All inherited common-source,
physical-error, reference-form and paid-comparison premises remain.
Actual paid/center/full-border/good-block and cofinal positivity remain unresolved.

The [source, directed interval packet and README](https://github.com/the-omega-institute/trureturing-experiments/tree/7f62b16b30d65c182492885e6f78bed549ffce06/docs/reports/weil-c27) retain the full fixed-row application and the original input bindings.


#### Bound the complete residual before another source query

The full-row rectangular enclosure does not require another source query
to obtain a sharper residual UPPER. Reuse the SAME real comparison form,
raw coordinate, accurate transported response and positive-plane response:

$$
Q=\gamma P-e_0e_0^*/\delta,\quad
R=\gamma P(f,f)-f[0]^2/\delta+\theta^2/b-s^2/a,\quad
s=\gamma\zeta+\omega\theta,\quad \omega=\chi+g/b.
$$

Here $\chi$ denotes the saved coordinate ratio, $b,a,\delta>0$, and the saved scalar
$A_{\rm up}$ bounds precisely $P(f,f)$ for the same fixed18-coordinate
row. The original raw $\kappa=33/32$ normalization is already in $f$;
no additional $\kappa$ or pivot normalization is inserted.
Let $I_0,I_\theta,I_s$ enclose $f[0],\theta,s$ for one common realization.
Set $d_0=\operatorname{dist}(0,I_0)$,
$d_s=\operatorname{dist}(0,I_s)$ and
$m_\theta=\max_{x\in I_\theta}|x|$. Directed denominator bounds give

$$
0\le R\le U_R:=
\gamma A_{\rm up}
-\frac{d_0^2}{\delta_{\rm up}}
+\frac{m_\theta^2}{b_{\rm lo}}
-\frac{d_s^2}{a_{\rm up}}.
$$

Every termwise inequality holds for the actual common realization.
Correlations need not be discarded from the model or asserted to attain
separate interval endpoints. A negative $U_R$, or an upper below the
accepted positive residual lower, is inconsistent and stops the
application. The smaller of $U_R$ and the saved full-row upper remains
an upper for that SAME residual.

This upper can screen a different question from actual paid-energy
sign. Keep a saved lower $L_F$ of the SAME $F$, and an already retained
paid lower $L_{\rm previous}$, fixed. Any valid future lower $r$ of
this residual satisfies $r\le R\le U_R$. Therefore

$$
\max\{L_{\rm previous},L_F+r\}
\le C_R:=\max\{L_{\rm previous},L_F+U_R\}.
$$

A negative $C_R$ prevents positive certification by refining this
residual alone, even with exact knowledge of $R$. A nonnegative $C_R$
is inconclusive. The statement does not bound actual paid energy from
above and does not exclude a stronger joint $F$ estimate or changed
recipe. In particular, $L_F$ is a LOWER for $F$, so substituting it
into an actual-energy upper would reverse the role of the available
information.


The saved-scalar application gives the outward enclosure

$$
0.0001193399383345589672\le R\le
2.364814143855336105831392.
$$

The upper replaces the previous rectangular upper of approximately
$7.35265\cdot10^{194}$. This is an upper-enclosure improvement, not
an improvement of a residual or paid LOWER certificate. With the SAME
saved $L_F$ and previous paid lower, the resulting fixed and
energy-endpoint certificate ceilings respectively lie in

$$
\begin{aligned}
C_{R,\rm fixed}&\in
[1.892324368802542735566375,\ 1.892324368802542735566376],\\
C_{R,\rm endpoint}&\in
[1.690128902785682152622539,\ 1.690128902785682152622541].
\end{aligned}
$$

Both are positive, so this diagnostic does not rule out further
residual estimation. It also certifies no positive paid lower. It uses
only saved scalars; no physical source, feature, matrix, reference,
inverse, solve, analytic tail or previous producer is reevaluated.

#### One common-source covector before bounding errors

Fix exactly one trial by a prescribed rule. Let $e$ be the exact
dyadic midpoint of the saved complete18-coordinate row. Let
$\Sigma_0$ be the exact symmetric midpoint of the original saved core,
and construct $T_0,\delta_0$ from it. Keep the same exact positive
$R_{\rm ref}$ and exact $\gamma$. Define

$$
Q_0=\gamma T_0R_{\rm ref}T_0^*-e_0e_0^*/\delta_0,
\qquad c=Q_0e^*,\qquad z=eT_0.
$$

One exact reference action constructs $c$. This uses $Q_0$ only to
choose a fixed exact covector. It neither replaces the actual $Q$ by
$Q_0$ nor asserts $Q_0\preceq Q_{\rm true}$.
There is no inverse or solve, alternative direction, parameter scan,
precision scan or cutoff change.

The abstract actual-$Q$ Riesz representer of $x\mapsto xc$ is
$u=(Q^{-1}c)^*$. It is used in the proof, not computed. The original
form has inertia one negative and17positive directions, since

$$
Q(x,x)=\gamma(x_{\rm tail}+x[0]t)R_{\rm ref}
(x_{\rm tail}+x[0]t)^*-x[0]^2/\delta,
$$

where $t$ is the first row of $T$. Removing the timelike $y_0$ and
orthogonal spacelike $v=\rho+(g/b)y_0$ leaves a positive definite
space. Define

$$
\begin{aligned}
d_y&=y_0c,& d_v&=\rho c+(g/b)d_y,\\
L_c&=fc+(\theta/b)d_y-(s/a)d_v,\\
D_c&=c^*Q^{-1}c+d_y^2/b-d_v^2/a\ge0.
\end{aligned}
$$

These are the cross and squared norm of the representer projected
to the SAME positive residual space. The Hilbert variational identity
therefore gives, for every real $\tau$,

$$
R\ge2\tau L_c-\tau^2D_c.
$$

Thus an enclosure $L_c\in I_c$ and positive upper $D_c\le U_D$
supply

$$
R\ge r_c:=\frac{\operatorname{dist}(0,I_c)^2}{U_D}.
$$

No positive numerical LOWER for $D_c$ is required. If $U_D<0$, the
inputs contradict structural nonnegativity and the application stops.
If $U_D=0$, then $D_c=L_c=0$ and there is no gain, so no physical
functional need be queried. An interval $I_c$ containing0 gives
$r_c=0$.

The actual-core dependence in the dual norm has an explicit block
formula. Because $c_{\rm tail}=\gamma R_{\rm ref}z^*$,

$$
c^*Q^{-1}c=\gamma zR_{\rm ref}z^*
-\delta(c[0]-t c_{\rm tail})^2.
$$

This supplies no new inverse. Anchor its cancellation exactly at

$$
q_{\rm inv,0}=ec,\qquad
k_0=c[0]-t_0c_{\rm tail}=-e[0]/\delta_0,\qquad
\Delta k=-(t-t_0)c_{\rm tail}.
$$

Then the interval implementation uses

$$
c^*Q^{-1}c=q_{\rm inv,0}
-(\delta-\delta_0)k_0^2
-\delta\bigl(2k_0\Delta k+(\Delta k)^2\bigr).
$$

Finite row actions are also anchored at exact midpoint products, with
all original interval variations retained. The actual $g/b$ remains
in $d_v$; neither the plane nor its readouts are replaced by midpoint
values. The projected cross reuses the saved accurate $\theta$ and $s$;
the fixed $c$ and finite row actions retain their inherited same-source
bindings.

For the one new physical quantity $fc$, use linearity to form $Hc$
from the saved112-by18feature map BEFORE estimating any errors.
The complete physical contract is applied to this one aggregate.
A safe lift cap is

$$
L_c^{\rm lift}=\sum_{j=0}^{17}|c_j|
\sqrt{(V^*V)_{jj,\rm up}}\ge\|Vc\|.
$$

The existing uniform sharp-forward and raw mixed allowances scale
by this SAME lift cap divided by their saved positive reference cap;
the raw mixed allowance already includes $\kappa$. One new masked
physical quadratic is evaluated in the original weighted kernel.
Its broad Gram-error cap and its full directional-jet cap are both
paid; take their minimum. The latter retains the omitted signed
antidiagonal moments, anchor bound, moment and prefactor rounding,
and actual-symbol forward allowance. The full high-support moment
Gram does not depend on whether low physical support ends at1280or2048.
No extra $\kappa$ or weight is inserted in this physical norm.

The existing finite functional, cached analytic tail and saved
physical left-kernel action then evaluate this aggregate once.
Original source, approximate-symbol, forward, smooth, raw-mixed and
new Abel allowances all remain. Common source permits this direct
linear functional; it does not authorize guessing correlations from
the previously saved marginal coordinate boxes or discarding any
error payment. Accepted original-coordinate suppliers and their
fixtures are not rerun.

Retain $\max\{r_{\rm old},r_c\}$, check it does not exceed the
saved $U_R$, and add it only to each saved SAME-$F$ lower before taking
the maximum with the previous paid certificate. The two lower bounds
for the SAME residual are never added. A positive output, if obtained,
would concern only the fixed-source paid comparisons under their
inherited premises. It would not settle actual-center/full-border,
cofinal, Robin or RH positivity.


The variational identity is literature-attested: Kurz, Pauly,
Praetorius, Repin and Sebastian, *Functional a posteriori error estimates
for boundary element methods*, Theorem4 proof, lower-bound paragraph,
[DOI10.1007/s00211-021-01188-6](https://doi.org/10.1007/s00211-021-01188-6).
Only its stated Hilbert-space identity is used; no PDE-specific
regularity, approximation or divergence-free conclusion is imported.
The block elimination, Riesz projection and Cauchy steps are standard.
The result here is their source-specific application with the original
physical-error contracts, without a new generic theorem, originality
or Lean-proof claim.


The single fixed1024-working/640-export application supplies the
following outward enclosures. Saved exact fractions and grid endpoints
are authoritative.

| Quantity | Directed range or lower certificate |
|---|---|
| Projected dual norm $D_c$ | $[0.000473029422163194849593401045,\ 0.000473029422163194849593401047]$ |
| New actual aggregate $fc$ | $[-0.062357225190587662283111460115,\ -0.062321776681492458365870736146]$ |
| Projected cross $L_c$ | $[0.000393412340550746747861519848,\ 0.000552651839094430769431308305]$ |
| New retained residual lower $r_c$ | exact lower in $[0.000327195862341560763228991826,\ 0.000327195862341560763228991827]$ |
| Previous retained residual lower | exact lower in $[0.000119339938334558967200315853,\ 0.000119339938334558967200315854]$ |
| Fixed retained paid lower | exact lower in $[-0.472162579190451809501787039320,\ -0.472162579190451809501787039319]$ |
| Energy-endpoint retained paid lower | exact lower in $[-0.674358045207312392445622899610,\ -0.674358045207312392445622899609]$ |

The residual lower increases by more than
$0.000207855924007001796028675973$; both retained paid lower
certificates improve by the same amount. They remain below0, so
neither recipe is certified positive. This does not establish a
negative actual paid energy.

The aggregate physical-norm-squared upper is at most
$0.003645779633808749843771299565$, using the fully paid directional
jet bound instead of the broad Gram cap, which exceeds
$0.089001135794317123782524109570$. These are physical norm bounds,
not $D_c$ or bounds on the source residual $R$.
The new functional's complete explicit allowance is at most
$0.000017724254513063006656728984$; its new Abel part alone is at most
$0.000016648856539851024265837724$.
The projected cross additionally retains the saved plane-response
uncertainties. The successful aggregation therefore resolves part of
the rectangular transport loss while retaining finite, nonzero
analytic payments.

The new source and packet have SHA256
`2379245eacc259969067e7940fa8c1a9b9f7050b0ca901f204fad3d3af1b8cef`
and
`c0aa04f3fbf6d523d0846003a8d2b8385a3d6d3fc891a882d14953a9e88f27c7`.
The packet is48397bytes and assembly takes<0.921542seconds, excluding
serialization. It makes one exact reference action, one core-variation
profile, one aggregated feature column, one masked physical quadratic,
one directional-norm application, one finite functional, one cached
tail and one mixed dot. Original-coordinate queries, new inverse or
solve, old scientific producers and fixture replays are all0.
There is no alternative direction, source, precision, parameter,
cutoff scan or retry.

The saved-scalar envelope source and packet separately retain SHA256
`c9430f825ffa6cb5a745d22e971e2c16c5a53894ee5a4f894a177c7e31180ece`
and
`7ca0ccd8a23dee5a0a60b793d21c07d287652d017afa387e28eb3a6243122d94`.
That packet is13420bytes and assembly takes<0.251660seconds,
excluding serialization. It supplies one upper and two certificate
ceilings without any physical response or old scientific replay.

These are conditional, fixed-source applications of existing methods.
All inherited source, physical-error, reference-form and paid-comparison
premises remain. Actual paid/center/full-border/good-block and cofinal
positivity remain unresolved.

The [two application sources, directed packets and README](https://github.com/the-omega-institute/trureturing-experiments/tree/1c806b85586413d33d44e75865907ff683478220/docs/reports/weil-c27) retain the scalar envelope and the single common-source trial with their original bindings.

#### The saved common covector cannot pay either fixed comparison

The common-trial packet also permits a stopping test without another
source query. Keep its exact covector $c$, actual form, plane and both
saved SAME-$F$ lower certificates fixed. Write

$$
I_c=[\ell_-,\ell_+],\qquad
D_c\in[d_-,d_+],\qquad d_->0,
\qquad
C_c=\frac{\max\{|\ell_-|,|\ell_+|\}^2}{d_-}.
$$

For any nonempty closed refinement $J\subseteq I_c$ and any valid
upper $U$ from a refined dual-norm interval contained in
$[d_-,d_+]$, one has $U\ge d_-$ and hence

$$
\frac{\operatorname{dist}(0,J)^2}{U}\le C_c.
$$

This includes singleton refinements, so eliminating the interval width
in this same observation cannot exceed $C_c$. Equivalently, the
existing convex-endpoint helper is applied to $z^2/d_-$ on $I_c$;
no original response, trial construction, physical error, inverse,
reference action or old experiment is recomputed.

For each unchanged SAME-$F$ lower $L_F$ and previous retained paid
lower $L_{\rm old}$, the most optimistic retained lower from this
one-direction recipe is bounded by

$$
\max\{L_{\rm old},L_F+C_c\}.
$$

The one exact-rational saved-data application gives outward ranges:

| Quantity | Range containing the exact certificate ceiling |
|---|---|
| One-direction residual-certificate capacity $C_c$ | $[0.000645676655497943832123311,\ 0.000645676655497943832123312]$ |
| Fixed retained-certificate ceiling | $[-0.471844098397295426432892720,\ -0.471844098397295426432892719]$ |
| Energy-endpoint retained-certificate ceiling | $[-0.674039564414156009376728580,\ -0.674039564414156009376728579]$ |

The capacity is less than0.14%of the required $-L_F$ in either
unchanged recipe. The source has SHA256
`8bcf41f185202bac5eb189720e62e19b437a1c978cd5605e2443e273c2d31d59`;
the7656-byte packet has SHA256
`914ec78b2be3b1ba1ebed01fb0a205802f9258786fbf02318c0fe7ba3cb971f0`.
Assembly takes<0.009150seconds, excluding serialization.


Both ceilings are negative. This rules out positive certification by
refining this same covector's saved intervals while holding the
SAME-$F$ certificates fixed. The positive lower for $D_c$ is needed
for this stopping test; it was not needed for the original residual
lower. The calculation reuses the accepted exact convex-endpoint
helper, without replaying its fixtures or any scientific producer.

The geometric missing part can be stated independently. In the
positive residual space, let $u_c$ be the projected actual-$Q$ Riesz
representer and $f_\perp$ the residual of $f$ after the original
indefinite plane. Since $D_c>0$, orthogonal decomposition gives

$$
R=\frac{L_c^2}{D_c}+R_{\perp c},\qquad
R_{\perp c}=\left\|f_\perp-\frac{L_c}{D_c}u_c\right\|_Q^2\ge0.
$$

The observed one-dimensional contribution is at most $C_c$; the
unobserved orthogonal contribution has no new upper or positive
lower here. Any extension which keeps $L_F$ and certifies positivity
by adding separate lower bounds for these two orthogonal terms must
supply an independent remainder lower strictly exceeding
$-L_F-C_c$. Merely renaming the previous total-residual lower as a
remainder would not justify adding it to the common-trial lower.
A joint bound which also improves $F$ is outside this fixed-recipe
test and requires its own common-source estimate.

Thus the stopping result limits a particular lower-certificate
algorithm and its observed component. It is not an upper for total
$R$, actual paid energy, the actual finite border or the full Weil
form. The two actual comparison signs, actual-center/full-border,
good-block/cofinal positivity remain unresolved.
This is a source-specific application of the existing projection and
convexity results, without a generic novelty or Lean-proof claim.

The [fixed-trial source, exact packet and reproduction entry](https://github.com/the-omega-institute/trureturing-experiments/tree/fbfefa527018d4388fd9c2cb4dd5c0d2130f7043/docs/reports/weil-c27) preserve this conditional stopping result; the common-trial supplier is reused without replay.


### The complete unweighted row and the finite joint good-block metric

The archived $1263$-by-$18$ action $P^{-1}C$ serves the old lift,
not arbitrary new rows. A different query supplies the missing
unweighted row and two inverse actions on the SAME positive principal
block of the rho32-v2 lower target. The accepted original target,
residual generators, source, lift and positive-pivot evidence are
reused; no old target supplier or old lift solve is replayed.

The original exact384-bit row0 source $w$ has support
$2049\le m\le32768$. Put its coefficients, without $W$, $Mw$ or
rescaling, into the accepted residual-generator Cauchy product. This
gives every retained coefficient of

$$
r_n=\sum_{m=2049}^{32768}w_mR_{mn},\qquad0\le n\le1280.
$$

The scalar $\kappa$ enters only through the reused product.
Because $w$ itself is finitely supported, this $r=w^*R$ is complete
for the original source; it requires no omitted $w$-source tail.
The source and exact-lift formulas identify $rV$ with the archived
unweighted projection. The overlap check tests the new implementation
and does not establish source equality from overlap.

Use the saved full finite row $b_J$ and restrict both rows to the
accepted1263 positive coordinates. With

$$
B_J=\begin{pmatrix}r_g\\b_{J,g}\end{pmatrix},\qquad
PX_J=B_J^*,\qquad G_{JJ}=B_JX_J,
$$

one new validated two-right-side solve encloses $X_J$ and $G_{JJ}$.
The two off-diagonal evaluations enclose the same real cross entry;
their average remains enclosing. For every real $e\in\mathbb R^2$,

$$
e^*G_{JJ}e=(e^*B_J)P^{-1}(B_J^*e)\ge0.
$$

This retains the common-realization cross energy, rather than
combining separately optimized marginal bounds. $P$ is the certified
principal block of the saved lower target, not a new certification of
the whole actual center.

| Metric entry | Outward enclosure |
|---|---|
| $r_gP^{-1}r_g^*$ | $[4787.103066499741053563,\ 4787.103066499741053564]$ |
| $r_gP^{-1}b_{J,g}^*$ | $[663.225066385094668430,\ 663.225066385094668431]$ |
| $b_{J,g}P^{-1}b_{J,g}^*$ | $[92.167958630498818052,\ 92.167958630498818053]$ |

The row packet is144087bytes, SHA256
`566cb68530f31dd6e26af076055bb368e2b2e82fdcc0857abb7b2b475a036f48`;
its assembly takes<8.573037seconds. The joint metric packet is303335bytes,
SHA256
`9ba53b70a0f1cad25b9e92894eff93f1340dc31d1a9bf945c560b6dc6940d072`.
It includes all1263-by2 inverse-action intervals. Its preparation and
target reconstruction take<14.334747seconds, the one two-right-side
solve takes<118.573775seconds, and total assembly takes<133.114112seconds,
excluding serialization.

The working precision is fixed1024bits and export precision640bits;
the Cauchy product uses the fixed accepted order512. There is one
new unweighted product and one new solve with two new right sides.
The target reconstruction supplies that new solve's input; it is not
an old scientific-producer replay. No general inverse, source,
direction, parameter, precision or cutoff scan is performed.

The complete row remains $b=b_J+b_{\rm far}$. Writing
$f_g=b_{{\rm far},g}$, the complete metric from the earlier joint
border is

$$
G_2=G_{JJ}+
\begin{pmatrix}
0&r_gP^{-1}f_g^*\\
f_gP^{-1}r_g^*&
b_{J,g}P^{-1}f_g^*+f_gP^{-1}b_{J,g}^*+f_gP^{-1}f_g^*
\end{pmatrix}.
$$

Thus $G_{JJ,11}$ already concerns the complete original $r$, whereas
the other entries do not yet supply the complete $b$ metric.
The exported1263-by2 inverse actions can be reused for the two mixed
far terms; the remaining far energy and the reduced-core far row
still require a sound common-source estimate. No arbitrary finite
$b_J$ energy can replace the complete $b$ energy, and the correction
matrix is not asserted to have either Loewner sign.

All inherited actual form, residual-map/domain, source/lift and
comparison premises remain. These are conditional numerical
applications of the existing Cauchy-product, interval-solve and
Schur mechanisms, without a generic-method novelty or Lean-proof
claim. The actual-center/full-border/cofinal positivity remains open.

The [two new consumers, complete retained row, finite joint metric and inverse actions](https://github.com/the-omega-institute/trureturing-experiments/tree/f9610d3a5a732abaf68e733e50a7e34e66148ced/docs/reports/weil-c27) preserve the source and target bindings and reproduction entry.


### Two new far pairings on the saved good-block inverse actions

The complete18-coordinate far row on the old lift is already saved
above. It is reused, rather than queried again. The new finite joint
metric also saves two different directions,
$Y_1=P^{-1}r_g^*$ and $Y_2=P^{-1}b_{J,g}^*$, on the SAME1263-positive
principal block. The missing observations are now the two actual
same-source contractions

$$
u=f_gY_1,\qquad v=f_gY_2,\qquad
f=\kappa u_F^*W_FR_F,\quad\kappa=33/32.
$$

These profiles are not columns of the old18-dimensional lift, and
their inverse actions are already supplied. No new solve, general
inverse or target reconstruction is needed.

Let $H$ be the existing1281-by112 far feature map and let
$\iota_g$ embed the positive coordinates with zeros on the remaining
18 coordinates. Aggregate

$$
h_i=H^*\iota_gY_i,\qquad L_i\ge\|\iota_gY_i\|_2
$$

before source functionals or error estimates. The norm caps are
computed directly on the full embedded retained vectors. The signed
masked kernel $K$ is not assumed PSD. The full paid Gram comparison
and the accepted directional jet estimate give two independently
valid bounds on the same physical profile:

$$
\|R_F\iota_gY_i\|_{W_F}^2
\le \min\left\{\operatorname{up}(h_i^*Kh_i)+\varepsilon L_i^2,\
N_{i,\mathrm{jet}}^2\right\}.
$$

Here $\varepsilon$ is the already transported COMPLETE far allowance,
at least the original512-grid allowance. Matrix arrays use640bits.
The directional bound retains its omitted moments, masking,
rounding and actual-symbol forward payment. The original physical
weight is already present; this norm bound adds no $\kappa$ factor.

The existing cached finite and analytic-tail maps are applied once
to each new aggregated profile. The raw mixed part uses the saved
left-kernel row on the same two-column feature matrix. All source,
symbol, smooth, actual-symbol forward, raw mixed and Abel allowances
are retained. Uniform forward and raw mixed errors scale by $L_i$
through the existing homogeneous contract. Approximate cached symbols
are not identified with the actual symbol.

| New observation | Outward enclosure |
|---|---|
| $u=f_gP^{-1}r_g^*$ | $[20.231424206590496643,\ 20.240043090713776357]$ |
| $v=f_gP^{-1}b_{J,g}^*$ | $[2.786887993197035236,\ 2.788073520641284838]$ |
| Complete $G_{2,12}=c+u$ | $[683.456490591670613158,\ 683.465109475822996702]$ |
| $G_{2,22}-z=d+2v$ | $[97.741734616883793577,\ 97.744105671790482675]$ |

The single1024-working/640-export application takes<4.991544seconds,
excluding serialization. Its30181-byte packet has SHA256
`39ddee410fa83bf4d35cb97f33bc9e63568dff8d9404dee331b0b3925336a858`;
the source has SHA256
`62c0da60931ae22580a8e1f16b79180ef9f26c40bae4aaf08b047e2006b09d2b`.
It makes two new feature, norm, finite-functional and cached-tail
applications, with one two-column raw mixed product. Old source
recovery, old lift queries, target reconstruction, inverse/solve,
scientific producer and fixture replays are all0. No scan or retry
follows.

For these two profiles the directional jet caps are selected; their
improvement over the full paid Gram caps is below the displayed precision.
The physical norm-squared uppers are at most241.529430992648325580 and
4.573192066649095956. The total explicit functional allowances are
at most0.004309442047589309 and0.000592763720310256, including
the respective Abel allowances0.004032646541103321 and
0.000554676109821741. The positive signs do not result from dropping
these nonzero analytic payments.

Write the previously saved finite metric as
$G_{JJ}=\left(\begin{smallmatrix}a&c\\c&d\end{smallmatrix}\right)$.
The actual complete joint metric is enclosed through

$$
G_2=
\begin{pmatrix}a&c+u\\c+u&d+2v\end{pmatrix}
+\begin{pmatrix}0&0\\0&z\end{pmatrix},
\qquad z=f_gP^{-1}f_g^*\ge0.
$$

The unknown $z$ still has no new upper bound. The matrix before the
$z$ term need not be PSD and is not substituted for $G_2$.
The two response intervals contain functionals of ONE actual source;
their endpoints are not asserted independently attainable.
The saved old18-coordinate far row also retains its earlier broad
error-transport limitation. These observations alone do not certify
the complete joint border or remove the cofinal obligation.

All inherited common-form/domain, residual-map, source, normalization
and comparison premises remain. This is a new source-specific
application of accepted functional and error-estimation methods,
without a generic-method novelty or Lean-proof claim. Actual-center,
full-border/cofinal positivity remain open.

The [new two-profile source, directed cross terms, partial complete metric and reproduction entry](https://github.com/the-omega-institute/trureturing-experiments/tree/d90d6869c73e1fbcdb4321e0879b55902b4abd81/docs/reports/weil-c27) preserve this same-source application and all explicit payments.


### Price the remaining far inverse energy from the saved correlations

Reuse the two paid far pairings and the finite joint metric on the SAME
positive block. Write
$G_{JJ}=\left(\begin{smallmatrix}a&c\\c&d\end{smallmatrix}\right)$,
$m=(u,v)$ and $s=d-c^2/a>0$. The classical projection inequality gives

$$
z=f_gP^{-1}f_g^*\ge Q_J,
\qquad
Q_J=\frac{u^2}{a}+\frac{(v-cu/a)^2}{s}.
$$

This is a lower bound, not the missing upper. One saved-data application
returns

$$
\boxed{Q_J\in[0.086276954471713906,\ 0.086630925124381975].}
$$

It reuses every old source query and inverse action. No new source or far
functional, target reconstruction, inverse, solve or parameter scan runs.
The interval is for functionals of one source; its endpoints are not
asserted jointly attainable.

For the earlier joint border use the SAME complete reduced row
$\beta=\beta_J+fV$, with the already saved18-coordinate far row. Choose
only the fixed optimistic comparison
$t_+=\mathrm{cap}/h_{\mathrm{lo}}$ and the saved refined common charge
$D=\overline D$. Eligibility of $t_+$ is not asserted. Let $p=(\Sigma_0)_{00}<0$;
the18-by17 core elimination map $T_\Sigma$ has first row
$-(\Sigma_0)_{0,1:}/p$ and remaining block $I_{17}$. The reference
inverse $R$ of the17-dimensional positive core and its accepted Neumann
constant $\eta<1$ are reused. A single new reference action on
$\beta T_\Sigma$ supplies its energy and its cross with $\rho T_\Sigma$;
the archived $\rho T_\Sigma R T_\Sigma^*\rho^*$ is consumed directly. The relative inverse error
is bounded by $\eta/(1-\eta)$ in the reference metric, with its bilinear
Cauchy allowances retained.

Put

$$
\begin{aligned}
\mathfrak a&=t_+^{-1}+a+\rho\Sigma_0^{-1}\rho^*,\\
\mathfrak c&=c+u+\rho\Sigma_0^{-1}\beta^*,\\
\mathfrak d&=\overline D+d+2v+\beta\Sigma_0^{-1}\beta^*.
\end{aligned}
$$

Then the existing border identity becomes

$$
\det N_2=\mathfrak a z+\mathfrak a\mathfrak d-\mathfrak c^2.
$$

The first entry is enclosed by

$$
\mathfrak a\in[39434.061125466995953787,\
39434.061125466995953788]>0.
$$

Thus this comparison requires

$$
z<z_{\mathrm{crit}}
=\mathfrak c^2/\mathfrak a-\mathfrak d,
\qquad
z-Q_J<\Delta=z_{\mathrm{crit}}-Q_J.
$$

The calculation is inconclusive about that budget. The saved canonical
18-coordinate far-row box, transported through the weak core directions,
produces enclosures for both $z_{\mathrm{crit}}$ and $\Delta$ contained
in $[-7\cdot10^{192},7\cdot10^{192}]$ that cross zero. These are wide
containing intervals, not a claim that either exact quantity varies over
them or that the actual source has intrinsic uncertainty of that size.
The undivided determinant coefficients remain saved. The new projection
floor does not turn an inconclusive budget into a target sign.

Consequently the positive floor does not settle the required joint
inequality $z<z_{\mathrm{crit}}$. The current canonical row box also fails
to provide a useful threshold for that comparison. A useful next input must retain shared
source constraints in the core transport or supply a sufficient joint
comparison directly. Increasing the arithmetic precision of this same
box does not add those constraints. No source or precision retry follows.
Any future exclusion with $t_+$ would apply only to $0<t\le t_+$ and
$D\ge\overline D$ on this SAME lower target, not to every admissible
charge or the actual full center.

The sole1024-working/640-export application takes<0.121972seconds,
excluding serialization. Its11131-byte packet has SHA256
`11ccabd6110436b2b29f1a910c6c36a5fd8479af19d183cf614826ed9ad746c6`;
the source has SHA256
`a478b8d52e52384be98b6f385e65df9a4364d6b882a5fd82a119c9752ca3fd9f`.
It makes one new17-reference action, two new reference bilinears and one
explicit two-dimensional projection calculation. No old scientific
producer or fixture is replayed. All inherited common-form/domain,
residual, source/lift, complete-far, normalization and comparison premises
remain. These are conditional numerical applications of existing
projection, Schur and Neumann methods, without generic-method novelty
or a Lean-proof claim. The actual-center, full-border and cofinal positivity
estimates remain open.

The [saved-data consumer, directed energy budget and reproduction entry](https://github.com/the-omega-institute/trureturing-experiments/tree/3115ead2bc655c55bf3b25435f9d20a979cd3872/docs/reports/weil-c27) preserve the accepted source and its single application.


### Condition the lifted far row on the paid good-block observations

Keep the SAME source, positive block and exact enclosed lift. Let
$Y=P^{-1}[r_g^*,b_{J,g}^*]$ be the two saved actions, put
$A=[\iota_gY,V]$, and write the physical upper Gram as

$$
F=A^*(HKH^*+\varepsilon I)A
=\begin{pmatrix}F_{mm}&F_{my}\\F_{ym}&F_{yy}\end{pmatrix}.
$$

The signed112-dimensional kernel $K$ is not assumed positive.
The inherited physical majorant
$R_F^*W_FR_F\preceq HKH^*+\varepsilon I$ implies positivity of the
exact $F$. No claim is made that every matrix in its entrywise interval
box is positive. The complete original512-metadata allowance is retained.
Reuse the saved $H^*\iota_gY$, $H^*V$, $V^*V$ and $F_{yy}$;
the new contractions supply $Y^*Y$, $-Y^*(P^{-1}C)$, $F_{mm}$ and
$F_{my}$. No old physical block, source functional or inverse action
is recalculated.

For the actual row $y=fV$ and the already paid pair $m=(u,v)$, the
column $\xi=(m,y)^T$ satisfies

$$
\xi\xi^*\preceq\Gamma F,
\qquad \Gamma=\kappa^2E,
\qquad \kappa=33/32,
$$

where $E$ is the accepted upper for the SAME physical source norm
squared. The original weight is already present in $F$ and $E$.
This physical Gram is distinct from the earlier inverse metric $G_{JJ}$.
Its observed energy is not the unknown $z=f_gP^{-1}f_g^*$.

Standard Schur conditioning gives, for this one common realization,

$$
B=F_{mm}^{-1}F_{my},\qquad S_F=F_{yy}-F_{ym}B,
$$

$$
(y-mB)^*(y-mB)
\preceq
\left(\Gamma-mF_{mm}^{-1}m^*\right)S_F.
$$

Only positivity of the observed two-by-two block is required for this
formula; the remaining exact Schur form may be semidefinite. The single
saved-data application verifies its pivots within

$$
(F_{mm})_{00}\in[241.5294309926483,\ 241.5294309926484],
\qquad
s_m\in[2.76928258548446,\ 2.76928258548447]\cdot10^{-6}.
$$

It encloses the observed fraction

$$
\frac{mF_{mm}^{-1}m^*}{\Gamma}
\in[0.19224358456570,\ 0.82455202205468].
$$

This is a containing interval, not an asserted attainable range.
A lower enclosure of the spent energy supplies the remaining-energy
upper used in the coordinate supports. Across all18 original lift
coordinates, the individual physical variance ratios obey

$$
\boxed{
\frac{(S_F)_{jj}}{(F_{yy})_{jj}}
\in[1.8707,\ 1.9304]\cdot10^{-10},\qquad 0\le j<18.
}
$$

These compare conditional and unconditional variances in the SAME
physical Gram. They are not a reduction factor for the old source-query
errors, the core inverse energy, or the Robin deficit. Intersecting the
conditional supports with the original saved640-grid far row leaves
all18 original intervals exactly unchanged. Width accounting uses those
original grid bounds; no round-trip enlargement is credited as progress.
The full joint Gram and conditional Schur form are retained for a
correlated core estimate. Unchanged coordinate intervals alone do not
exclude an improvement of that estimate.

For a subsequent quadratic comparison, existing trust-region results
must keep their hypotheses. [Jeyakumar--Li, Lemma6.3 and
Corollary4.3](https://arxiv.org/abs/1309.3000) distinguish the single
Slater quadratic constraint from extended trust regions with linear
constraints; the latter equivalence requires strict feasibility and
their dimension condition(2.2).
[Wang--Xia, Theorem6](https://arxiv.org/html/1407.0465v2) concerns one
scalar quadratic interval constraint, not this two-observation rectangle.
No exactness of a future multiple-constraint relaxation or successful
quadratic comparison is asserted here.

The sole1024-working/640-export application takes<0.358260seconds,
excluding serialization. Its126523-byte packet has SHA256
`2e1c11ef3807445ce6b157d47232bc6086ac96f8a07786e4b03b7355e61c00ae`.
the source has SHA256
`d081a2d80786ea53deb91896548271e5b63f3adf966922362c0f9d5a6da7e7ab`.
There is no new source/far query, target reconstruction, inverse/solve,
old producer/fixture replay or parameter/precision scan. This is a
conditional numerical application of existing Schur and ellipsoid
methods, without generic-method novelty or a Lean-proof claim.
The indefinite core and joint determinant remain uncertified; no upper
for the unseen far inverse energy is supplied. A sufficient direct joint
comparison remains an alternative. Actual-center/full-border/cofinal
positivity remains open.

The [twenty-profile consumer, directed conditional Gram and reproduction entry](https://github.com/the-omega-institute/trureturing-experiments/tree/f3e667c05bc6bbdce7ef7832f7e368567a7f3969/docs/reports/weil-c27) retain the shared-source application and its original-grid comparison.


### Contract the complete joint budget before taking its upper bound

Keep the SAME finite comparison, source, lift and measured pair. Write
$G=\Sigma_0^{-1}$ as a mathematical symbol, without computing a new
inverse. Let $p=(\Sigma_0)_{00}<0$, $T=[-(\Sigma_0)_{0,1:}/p;I]$, and
reuse the accepted positive reference inverse $R$ with its original
$0\le\eta<1$. Put

$$
\mathcal W=TRT^T,\qquad
\widehat G=p^{-1}e_0e_0^T+\mathcal W,\qquad
\ell=\frac{\eta}{1-\eta}.
$$

For the actual inverse, the inherited relative reference guarantee gives

$$
|v^T(G-\widehat G)w|
\le\ell\sqrt{v^T\mathcal Wv}\sqrt{w^T\mathcal Ww}.
$$

This is the original Neumann payment, not an identification of the
reference and actual inverses. All vectors below use column notation;
the saved regression $B$ still has two rows and eighteen columns.
Let $S=S_F$, $m=(u,v)^T$, $\mu=B^Tm$, and $r=y-\mu$. The retained
conditional geometry gives

$$
rr^T\preceq\overline\Delta S,
$$

where $\overline\Delta$ is the already saved remaining-energy upper.
The exact $S$ is positive semidefinite under the physical-majorant
premise. Its whole entrywise interval box is not asserted positive.
The signed far kernel and original full $\varepsilon/512$-metadata
allowance remain unchanged.

The actual comparison is

$$
z_{\rm crit}-Q_J
=\frac{(c+u+\rho^TGx)^2}{A}
-\overline D-d-2v-x^TGx-Q_J(m),\qquad x=\beta_J+y,
$$

with the SAME positive $A$, finite inverse metric entries $c,d$, fixed
optimistic $t_+$ and charge $\overline D$ from the previous budget.
Choose a positive rational $a_0$ at the midpoint of the saved $A$
enclosure. Define

$$
\begin{aligned}
\widehat h(m)&=c+u+\rho^T\widehat G(\beta_J+B^Tm),\\
\widehat q_c(m)&=\widehat h(m)^2/a_0-\overline D-d-2v
-(\beta_J+B^Tm)^T\widehat G(\beta_J+B^Tm)-Q_J(m),\\
\widehat g(m)&=\widehat G\rho\,\widehat h(m)/a_0
-\widehat G(\beta_J+B^Tm),\\
\widehat H&=\widehat G\rho\rho^T\widehat G/a_0-\widehat G.
\end{aligned}
$$

The complete nominal budget is exactly

$$
\widehat q_c(m)+2\widehat g(m)^Tr+r^T\widehat Hr.
$$

The source assembles $\widehat q_c=\theta^TC_q\theta$ and
$\widehat g=Z\theta$, $\theta=(1,u,v)^T$, BEFORE taking interval
bounds. Thus the square and indefinite core contribution retain their
signed cancellation. New contractions supply

$$
t_1=\operatorname{tr}(S\widehat H),\qquad
t_2=\operatorname{tr}(S\widehat HS\widehat H),\qquad
C_g=Z^TSZ.
$$

[Wolkowicz--Styan, Theorem2.1, Eq(2.3)](https://www.math.uwaterloo.ca/~hwolkowi/henry/reports/bndseigs80.pdf)
gives the real-eigenvalue trace bound. Apply it to the mathematical
symmetric matrix $S^{1/2}\widehat HS^{1/2}$ in dimension18; no numerical
square root, inverse or eigensolver is needed. With directed trace
intervals $[a_1,b_1]$, $[a_2,b_2]$, and
$d_1=\operatorname{dist}(0,[a_1,b_1])$, use

$$
\overline\lambda=
\max\left(0,\frac{b_1}{18}
+\sqrt{17\left(\frac{b_2}{18}-\frac{d_1^2}{18^2}\right)}\right).
$$

A negative upper enclosure for the discriminant contradicts the
inherited domain and stops. The primary paper requires real eigenvalues;
it does not require this nominal curvature to be positive.

The linear term keeps BOTH the conditional Gram and the original raw
640-grid row box. Write the latter as $y\in[\bar y-b,\bar y+b]$.
Two uniform support uppers are obtained from

$$
\sqrt{\overline\Delta\,\theta^TC_g\theta},\qquad
\widehat g(m)^T(\bar y-B^Tm)+\sum_i b_i|\widehat g_i(m)|.
$$

Let $L_+$ be the smaller of their directed uniform uppers, and set

$$
U_{\rm nom}=\operatorname{ub}(\widehat q_c)+2L_+
+\overline\Delta\,\overline\lambda.
$$

All these are upper bounds for one common realization. Endpoints and
component extrema are not asserted jointly attainable. No coordinate
interval has to shrink, and no exact optimization or multi-constraint
S-lemma equivalence is invoked.

The reference error is paid on the ENTIRE budget. A new conditional
reference-energy bound $E_x\ge x^T\mathcal Wx$ follows by PSD trace
monotonicity and Minkowski, using the mean Gram of
$[\beta_J,B^T]$ and $\operatorname{tr}(R T^TST)$. Its finite diagonal
is reused from the paid identity
$gRg-2\alpha\,rRb-\alpha^2rRr$; only the two new regression rows
receive reference vector actions. This $E_x$ is a reference-core norm,
not the unseen far inverse energy $z$.

Reuse $R_\rho\ge\rho^T\mathcal W\rho$, and put

$$
\begin{aligned}
\delta_O&=\ell\sqrt{R_\rho E_x},\\
\overline O&=\operatorname{ub}|\widehat h|
+\sqrt{\overline\Delta\operatorname{ub}(\rho^T\widehat GS\widehat G\rho)},\\
J_A&=\operatorname{ub}|A^{-1}-a_0^{-1}|,\\
\epsilon_R&=\frac{2\overline O\delta_O+\delta_O^2}{A_{\rm lo}}
+\overline O^2J_A+\ell E_x.
\end{aligned}
$$

Expanding the actual offdiagonal as its nominal value plus
$\rho^T(G-\widehat G)x$, and applying the same reference inequality to
$x^T(G-\widehat G)x$, gives the sufficient bound

$$
\boxed{z_{\rm crit}-Q_J\le U_*:=U_{\rm nom}+\epsilon_R.}
$$

The denominator enclosure and all original reference/source payments
are retained. This avoids substituting an unpriced nominal inverse or
independent interval entries for the actual inverse.

The single saved-data application is inconclusive about the complete
comparison. The directed bounds include

| Contribution | Saved enclosure |
|---|---|
| Nominal center $\widehat q_c(m)$ | $[-157.40499,-147.08236]$ |
| Selected linear support upper $L_+$ | $[2.0669461,2.0669462]\cdot10^{68}$ |
| Curvature upper $\overline\lambda$ | $[2.8567554,2.8567555]\cdot10^{28}$ |
| Complete reference/denominator payment $\epsilon_R$ | $[6.5348005,6.5348006]\cdot10^{-15}$ |
| Complete budget upper $U_*$ | $[4.1338923,4.1338924]\cdot10^{68}$ |

The last four rows enclose computed upper-bound values, not attainable
ranges of the target. In particular, the positive $U_*$ supplies no sign
for $z_{\rm crit}-Q_J$. The selected linear support is the dominant
contribution to this sufficient upper. Its gradient-energy enclosure is
contained in $[-5.4265663,5.4265663]\cdot10^{135}$, although the exact
energy is nonnegative under the inherited physical-majorant premise.
This is an unresolved enclosure, not an assertion that the actual source
has that intrinsic uncertainty. This application does not distinguish
inherited entry widths, evaluation dependency and arithmetic loss as
causes of its size. A next comparison needs a better joint-gradient
bound or another correlation-preserving contraction; the small paid
reference perturbation alone does not fix the current upper.

The auxiliary reference-energy calculation does give a strictly tighter
positive-core upper. The old paid original-grid upper lies in
$[8.0136669,8.0136670]\cdot10^{97}$, whereas the new one lies in
$[451.44423,451.44424]$. Their ratio lies in
$[5.6334290,5.6334291]\cdot10^{-96}$. These are bounds on the SAME
positive-core energy, with the original source allowance and Neumann
factor. They do not measure a change in that energy or an improvement
of the Robin deficit. The new reference-energy bound is consumed in
$\epsilon_R$ for the COMPLETE budget; it is not a substitute terminal
claim. A useful norm bound has therefore not yet delivered the required
joint sign.

The sole1024-working/640-export application takes<0.247876seconds,
excluding serialization. Its138122-byte packet has SHA256
`6656a9e9ab05dd090168c93a359eeb8930998b89e855755b062f2493634dd0dd`;
the source has SHA256
`f72c0235bf32f8ded6fefc615f7a7414e7b66d2cd57626002e18b6f1eb437063`.
Only the new regression actions and common-source trace/gradient
contractions are evaluated. No source/far query, target reconstruction,
inverse/solve, accepted producer/fixture replay or source/precision scan
runs. The original raw coordinate intervals and source allowance are
retained.

If a certified $U_*<0$ were obtained, the EXISTING LOWER bound $z\ge Q_J$
would give

$$
\det N_2=A(z-z_{\rm crit})\ge A_{\rm lo}(-U_*)>0.
$$

This would exclude only the fixed optimistic comparison. It would not
pay parameter eligibility or a transfer to the actual full target.
An inconclusive upper is neither a target counterexample nor an
impossibility result for stronger correlated certificates. No independent
$z$ upper, negative determinant, actual-center/full-border/cofinal
positivity, Robin or RH proof is supplied. This is a source-specific
application of existing trace, norm and reference-error methods, without
a generic-method novelty or Lean-proof claim.


The [joint-budget consumer, directed result and reproduction entry](https://github.com/the-omega-institute/trureturing-experiments/tree/58635d877caf1fe56e3708faa14394e19d2f9154/docs/reports/weil-c27) retain the single application and its common-source bindings.


### Consume the reference energies as a complete scalar norm bound

Keep the SAME source, lift, conditional mean $\bar x=\beta_J+B^Tm$,
remaining-energy upper $\overline\Delta$, nominal denominator $a_0$,
nominal center $\widehat q_c$ and complete actual-minus-nominal payment
$\epsilon_R$. These quantities are consumed from the preceding packets;
the matrix contractions that produced them are not repeated.

Write $d_p=-1/p>0$, so that
$\widehat G=\mathcal W-d_p e_0e_0^T$. For the exact positive semidefinite
forms $\mathcal W,S$, ordinary PSD trace monotonicity gives

$$
\mathcal W S\mathcal W\preceq
\operatorname{tr}(S\mathcal W)\mathcal W.
$$

It follows by the triangle inequality that

$$
\|S^{1/2}\widehat Gv\|
\le\sqrt{\operatorname{tr}(S\mathcal W)\,v^T\mathcal Wv}
+d_p|v_0|\sqrt{S_{00}}.
$$

Both forms may be singular. These are applications of existing PSD
trace, Cauchy--Schwarz and norm inequalities, without a new generic
theorem or positivity claim for the full interval-entry box.

Reuse uniform saved upper bounds $\tau,R_\mu,R_\rho$ for
$\operatorname{tr}(S\mathcal W)$,
$\bar x^T\mathcal W\bar x$ and $\rho^T\mathcal W\rho$.
With directed scalar enclosures define

$$
\begin{aligned}
K_\mu&=\sqrt{\tau R_\mu}+d_p|\bar x_0|\sqrt{S_{00}},\\
K_\rho&=\sqrt{\tau R_\rho}+d_p|\rho_0|\sqrt{S_{00}},\\
H_+&=|c+u|+d_p|\rho_0|\,|\bar x_0|+\sqrt{R_\rho R_\mu}.
\end{aligned}
$$

Each right side denotes its directed uniform upper. In particular,
$|\widehat h|\le H_+$ and
$\|S^{1/2}\widehat g\|\le H_+K_\rho/a_0+K_\mu$.
The first coordinate $\bar x_0$ is a new scalar combination of the
already saved finite row, observations and regression. No new vector or
matrix action is needed.

For the SAME conditional residual $rr^T\preceq\overline\Delta S$, put

$$
L_N=\sqrt{\overline\Delta}
\left(H_+K_\rho/a_0+K_\mu\right),\qquad
\Lambda_N=K_\rho^2/a_0+d_p S_{00}.
$$

Then $\widehat g^Tr\le L_N$. Moreover,

$$
r^T\widehat Hr
=\frac{(\rho^T\widehat Gr)^2}{a_0}
-r^T\mathcal Wr+d_p r_0^2
\le\overline\Delta\Lambda_N.
$$

The negative $-r^T\mathcal Wr$ is dropped in the upper-bound direction.
This is a sufficient norm majorant, not an assertion that the current
curvature is positive or that component extrema are simultaneously
attainable. Reusing the saved COMPLETE center and inverse/denominator
payment gives another full comparison bound,

$$
\boxed{
z_{\rm crit}-Q_J
\le U_N=\operatorname{ub}(\widehat q_c)
+2L_N+\overline\Delta\Lambda_N+\operatorname{ub}(\epsilon_R).
}
$$

All original source-energy, physical-majorant, source/lift/domain,
positive-reference, normalization, full epsilon/512-metadata and
positive actual-denominator premises remain. The same nominal inverse
and $a_0$ are used, so the original complete perturbation payment applies
without being recalculated.

The single scalar application now certifies a strictly negative complete
upper. Its directed values include

| Sufficient bound | Saved enclosure |
|---|---|
| Linear support upper $L_N$ | $[57.877991,57.877992]$ |
| Curvature upper $\Lambda_N$ | $[0.10457128,0.10457129]$ |
| Complete budget upper $U_N$ | $[-30.503107,-30.503106]$ |

These intervals enclose computed bound values, not attainable target
ranges. Under the stated inherited premises, the existing lower bound
$z\ge Q_J$ and positive actual comparison denominator give

$$
\boxed{
\det N_2=A(z-z_{\rm crit})
\ge A_{\rm lo}(-U_N)
\ge1.2028613\cdot10^6>0.
}
$$

Thus the fixed optimistic comparison is excluded from the desired
negative-determinant route. This conclusion uses no unseen $z$ upper.
It does not establish the admissibility of its optimistic coefficients,
exclude other source/parameter choices, or transfer the sign to the
actual full target. The old positive sufficient upper and new negative
one refer to the SAME comparison; replacing the unresolved gradient
contraction by a scalar majorant is enough to decide this conditional
fixed-case sign. The source itself and its original allowance have not
changed.

The sole1024-working/640-export scalar application takes<0.228457seconds,
excluding serialization. Its8469-byte packet has SHA256
`5e0cbe77aac75340a29b40987bf820efa3272e6b421c40ba769cc38cdd9aef9a`;
the source has SHA256
`e61f59d027c536bdcd8e1761123c502cf865ee46a40b74cd15a5308de5c8ba37`.
There are zero new vector/matrix reference actions or contractions,
source/far queries, target reconstructions, inverse/solves, old scientific
producer/fixture replays or source/precision scans.

This consumes a different sufficient majorant of the SAME unresolved
comparison. It is not a rerun of the source, the previous scientific
producer, its fixtures or a different precision. The new application
uses only saved scalar inputs and scalar inequalities. It does not
assert an unseen far inverse-energy upper, comparison-parameter
eligibility, transfer to the actual target, or actual-center/full-border/
cofinal positivity. The signed Robin tail estimate also remains open for
this argument. No Lean proof or generic-method novelty is claimed.


The [scalar norm consumer, directed fixed-comparison certificate and reproduction entry](https://github.com/the-omega-institute/trureturing-experiments/tree/7e5a0a22485af3938723588bbc78117c81e5caef/docs/reports/weil-c27) retain the source, single application and inherited comparison bindings.

### Extend the old-base exclusion to every valid common charge

Reuse the accepted actual common-charge identity and its saved lower,

$$
\mathcal K=m_J-h+\kappa s-E_\phi\ge D_{\rm lo},\qquad s\ge0,
\qquad D_{\rm lo}>169.193163899615576.
$$

This lower is distinct from the refined common-charge UPPER
$\overline D$. The new norm upper and this floor bind to the SAME
actual finite row, original source and old core through their accepted
packet chains. No new source relation or independent endpoint
attainability is assumed.

At the SAME optimistic $t_+$, changing only the fee gives the exact
identity

$$
z_{\rm crit}(D)-Q_J
=z_{\rm crit}(\overline D)-Q_J+\overline D-D.
$$

Consequently every actual-valid $D\ge\mathcal K\ge D_{\rm lo}$ has

$$
\boxed{z_{\rm crit}(D)-Q_J\le
U_{\rm adm}:=U_N+\overline D-D_{\rm lo}<-15.895593038365393<0.}
$$

The exact-rational saved-data application uses the original endpoints.
The extra debit is below14.607513220067395, so it fits inside the
already certified negative budget. At $D=D_{\rm lo}$ the existing
$z\ge Q_J$ and positive first border entry give

$$
\det N_2\ge A_{\rm lo}(-U_{\rm adm})>626827.787500448>0.
$$

Thus this endpoint border is positive definite. The inherited inertia
identity gives a negative direction of the SAME OLD lower target at
$(t_+,D_{\rm lo})$. For every $0<t\le t_+$ and $D\ge\mathcal K$,

$$
L_*+t r^*r+b^*b/D
\preceq L_*+t_+r^*r+b^*b/D_{\rm lo}.
$$

The negative direction therefore persists throughout that family.
Neither endpoint is asserted physically eligible; this stronger
comparison suffices to exclude the actual eligible subset. In
particular the legal shifts supplied by the saved band cap are included,
since $t\le\tau_{\rm band}/h\le t_+$.

This closes the smaller-charge escape for this old-base, fixed-source,
supplied-shift family. It does not repeat the old projection-ceiling
exclusion: that covered only $\tau\le0.0215048994$, while the band
budget reaches approximately0.0272333894. The earlier norm result
covered only $D\ge\overline D$; this application also includes all
actual-valid smaller fees. Affine dependence, inertia and Loewner
monotonicity are reused, without a generic novelty or Lean-proof claim.

The single exact-rational application takes<0.003954seconds, excluding
serialization. Its3155-byte packet has SHA256
`9ed4c784f0f38cb430d48c527fac4478a41577069c7431428c08bc27a0e06435`;
the120-line source has SHA256
`3ddf2f163e70f9af2c1930f4a726ad337b174419407673cba6f4758a6e6f978a`.
There are zero new source/far queries, matrix/vector contractions,
inverses/solves, accepted producer/fixture replays or parameter scans.
The [consumer and exact packet](https://github.com/the-omega-institute/trureturing-experiments/tree/734afcfef0edc6d958a0a64da55e18b55648095a/docs/reports/weil-c27)
retain the original inputs and their common-source bindings.

All inherited common-form/domain, physical-majorant, source/lift,
positive-reference, normalization, full-far and actual-denominator
premises remain. A stronger TRUE baseline, other sources or shifts
beyond the supplied cap are outside this exclusion. The actual retained
form can dominate the rejected lower target and remain positive.
Actual retained/cofinal positivity remains unresolved.

### Test one explicit twenty-profile direction on the stronger baseline

The preceding old-target exclusion does not decide the stronger baseline.
The already saved frame $A=[\iota_gY,V]$ supplies a different finite test:

$$
A^*L_*A=\operatorname{diag}(G_{JJ},\Sigma_0),\qquad H_{20}=A^*A,
\qquad 0\preceq\overline L-L_*\preceq\delta I.
$$

All these are the SAME archived forms and profiles. For fixed exact
coefficients $w=(g,z)\in\mathbb Q^2\oplus\mathbb Q^{18}$, retain
$m=(u,v)$ in both the good coordinates and conditional mean. Then

$$
\begin{aligned}
B_w&=g^*G_{JJ}g+z^*\Sigma_0z,\\
\mu_w&=c g_1+d g_2+\beta_Jz+m(g+Bz),\\
|bAw|&\le|\mu_w|+\sqrt{\overline\Delta\,z^*Sz}.
\end{aligned}
$$

Here $G_{JJ}=\left(\begin{smallmatrix}a&c\\c&d\end{smallmatrix}\right)$,
$y=mB+q$ and $qq^*\preceq\overline\Delta S$ are the saved conditional
source relation. Ordinary Cauchy and the baseline order give the full
sufficient upper

$$
U(w)=\operatorname{ub}B_w+\delta\operatorname{ub}(w^*H_{20}w)
+t_+\operatorname{ub}|rAw|^2
+\frac{\left(\operatorname{ub}|\mu_w|
+\sqrt{\overline\Delta\operatorname{ub}(z^*Sz)}\right)^2}{D_{\rm lo}}.
$$

A negative $U(w)$ would certify a negative direction of the SAME stronger
lower construction. The existing monotonicity then covers all
$0<t\le t_+$ and $D\ge\mathcal K\ge D_{\rm lo}$. Reference or midpoint
data can choose $w$; the original enclosures must certify it.

One nominal Woodbury selection, with one new combined17-reference action
and two2x2 selection inverses, does not pass this test. Its fixed dyadic
vector gives

| Quantity | Saved enclosure |
|---|---|
| Old-base quadratic $B_w$ |$[4.2597335,4.2597336]\cdot10^{37}$|
| Euclidean norm squared $w^*H_{20}w$ |$[4.3024170,4.3024171]\cdot10^{171}$|
| Full stronger-target upper $U(w)$ |$[6.5391654,6.5391655]\cdot10^{37}$|

The first row is strictly positive. Since all added terms and the true
baseline gain are nonnegative, this particular vector cannot be a
negative witness even for the old target. A positive sufficient UPPER
alone would be inconclusive; the separate strict base LOWER rules out
this vector. Neither fact decides the stronger form's sign or excludes
another vector. The earlier negative border budget is not the quadratic
value or normalization of this selected vector.

This application does not distinguish selection mismatch, rounding
amplification and loss of common relations as causes of failure. No
source, direction, parameter or precision retry follows. A further
witness-recovery method must retain its actual elimination relations;
the saved vector and all component bounds can be consumed without
rerunning this selection.

The sole1024-working/640-export application takes<0.102317seconds,
excluding serialization. Its9259-byte packet has SHA256
`db3c21bc3ddb8af0784521f27311d6fd75312b7371a68dd3410c66fbd371c3b7`;
the232-line source has SHA256
`ebeabd3114efd0fb109082cc96f7c1ba11fc4a4a010c57202ff55c58b0bf8626`.
The [explicit vector, source and directed budget](https://github.com/the-omega-institute/trureturing-experiments/tree/48619c68429c987a929fbb1ea0af0aba5aa9f973/docs/reports/weil-c27)
retain this fixed test. Every old source, solve, physical/Euclidean Gram
and passed fixture is reused. No new large inverse/solve, source/far query
or scientific-producer replay runs.

All inherited actual common-form/domain, source/lift, normalization,
reference, conditional-ellipsoid, complete-far and true-baseline-order
premises remain. This applies existing block minimization, Rayleigh and
Cauchy methods without a generic novelty or Lean-proof claim. The
stronger-target sign and actual retained/cofinal positivity remain unresolved.

### Normalize a coherent source-dependent negative family

The accepted negative border budget supplies an exact source-dependent
family, even though the preceding fixed nominal direction failed. No
second nominal vector is selected. The new calculation bounds the norm
of the exact family before paying the stronger-base allowance.

Write the saved negative pivot as $-d<0$, put
$J=[T,e_0]$ and $\mathcal D=\operatorname{diag}(I_2,J)$. The existing
congruence gives

$$
\mathcal D^*A^*L_*A\mathcal D
=\operatorname{diag}(C_0,-d),\qquad
C_0=\operatorname{diag}(G_{JJ},P_+)\succ0.
$$

For each SAME actual source realization, write its two rows on
$A\mathcal D$ as $[F,k]$ and define

$$
\Lambda=\operatorname{diag}(t_+,D_{\rm lo}^{-1}),\qquad
C=\Lambda^{-1}+FC_0^{-1}F^*,\qquad
p=C^{-1}k,\qquad v=-C_0^{-1}F^*p.
$$

These are exact mathematical objects, not a computation using the
reference inverse. Standard block minimization gives the coefficient
vector $w=\mathcal D(v,1)$ and

$$
\begin{aligned}
(Aw)^*T_0(Aw)&=-d+k^*C^{-1}k,\\
v^*C_0v&=p^*(C-\Lambda^{-1})p\le k^*C^{-1}k,\\
\frac{\det N}{\det C}&=1-\frac{k^*C^{-1}k}{d},
\qquad N=C-kk^*/d.
\end{aligned}
$$

Here $T_0=L_*+t_+r^*r+b^*b/D_{\rm lo}$ is the SAME endpoint
comparison. This family allows its exact vector to depend on the
source; it does not assert one common fixed vector for every source.

The restricted-border identification is essential. Its two good rows
are $(a,c)$ and $(c+u,d_J+v_m)$, where
$G_{JJ}=\left(\begin{smallmatrix}a&c\\c&d_J\end{smallmatrix}\right)$
and the measured pair is $m=(u,v_m)$. Their inverse metric is exactly

$$
\begin{pmatrix}
a&c+u\\c+u&d_J+2v_m+Q_J
\end{pmatrix},\qquad Q_J=mG_{JJ}^{-1}m^*.
$$

Consequently setting the good far energy to $Q_J$ in the accepted
complete budget gives THIS restricted twenty-profile border. It does
not assert that the full good far energy attains its projection lower.
The existing bound $z_{\rm crit}-Q_J\le U_{\rm adm}<0$ therefore
supplies the inherited $\det N\ge\Delta_N>0$ for the restricted
family as well.

Use the saved complete positive-core energy upper $E_b$, reference
source energy upper $E_r$ and reference factor $\eta<1$. Two diagonal
uppers and a determinant upper are

$$
\begin{aligned}
C_{11}&\le c_1=t_+^{-1}+\operatorname{ub}a+E_r/(1-\eta),\\
C_{22}&\le c_2=D_{\rm lo}+\operatorname{ub}d_J
+2\operatorname{ub}v_m+\operatorname{ub}Q_J+E_b,\\
\det C&\le c_1c_2\le\overline\Delta_C.
\end{aligned}
$$

Here $\overline\Delta_C$ rounds the product upwards. The complete $E_b$ already includes the SAME conditional mean and
residual; no separate source extremes are asserted jointly attainable.
With downward $\vartheta=\Delta_N/\overline\Delta_C$, define

$$
\mu=d_{\rm lo}\vartheta>0,\qquad
E_+=d_{\rm up}(1-\vartheta).
$$

Then this exact family has old-target quadratic at most $-\mu$ and
positive-part energy at most $E_+$. Dividing by a determinant UPPER is
what turns the border determinant LOWER into a primal energy gap.

The new Euclidean calculation uses $H=A^*A$ and the existing actual
positive inverse enclosure $P_+^{-1}\preceq R/(1-\eta)$. If
$H_{gg}=Y^*Y$ and $H_{VV}=V^*V$, the trace bound is

$$
\operatorname{tr}(H_+C_0^{-1})\le
\tau:=\operatorname{ub}\operatorname{tr}(H_{gg}G_{JJ}^{-1})
+\frac{\operatorname{ub}\operatorname{tr}(T^*H_{VV}TR)}{1-\eta}.
$$

Here $H_+$ is the full positive-coordinate block of
$\mathcal D^*H\mathcal D$, including its mixed good/core entries.
Those entries contribute zero to its trace against block-diagonal
$C_0^{-1}$; they are not assumed zero in the Gram. The PSD trace
inequality and triangle inequality give

$$
\|Aw\|^2\le
N_{\rm fam}:=\left(\sqrt{\operatorname{ub}(H_{VV})_{00}}
+\sqrt{\tau E_+}\right)^2.
$$

Thus the complete sufficient stronger-target upper is

$$
-\mu+\delta N_{\rm fam},\qquad
\delta=2\kappa\epsilon,
$$

and a certified sufficient coefficient allowance is any
$0\le\delta'<\delta_{\rm cert}$, where
$\delta_{\rm cert}$ is a downward bound for $\mu/N_{\rm fam}$.
This allowance is not a maximal perturbation or an actual generalized
spectral gap. All exact PSD, common-source, reference, normalization,
full original allowance and domain premises remain.

The single directed application gives these outward enclosures of the
computed certificate values. They are not ranges of attainable source
values or actual eigenvalues.

| Certificate quantity | Enclosure of its computed value |
|---|---|
| Joint Euclidean energy trace upper $\tau$ | $[1.0100202,1.0100203]\cdot10^{134}$ |
| Normalized old negative margin lower $\mu$ | $[1.6070745,1.6070746]\cdot10^{-33}$ |
| Family norm squared upper $N_{\rm fam}$ | $[1.1732857,1.1732858]\cdot10^{103}$ |
| Sufficient coefficient threshold lower $\delta_{\rm cert}$ | $[1.3697212,1.3697213]\cdot10^{-136}$ |
| Complete stronger-family quadratic upper | $[4.8662150,4.8662151]\cdot10^{-32}$ |

The original allowance gives
$\delta\in[4.2844825,4.2844826]\cdot10^{-135}$.
Its norm payment upper is contained in
$[5.0269224,5.0269225]\cdot10^{-32}$, exceeding the certified
negative margin in this sufficient bound. Thus the stronger-target test
is inconclusive. Neither the positive sufficient upper nor the smaller
sufficient coefficient threshold establishes a stronger-form sign or an
upper limit on its true tolerance. For a separately justified gain bound
$0\preceq E\preceq\delta'I$ with
$0\le\delta'<1.3697212\cdot10^{-136}$, the same family certificate
would remain strictly negative; no such replacement for the actual
allowance is assumed.

The new information is the correctly normalized exact-family gap and
norm bound. The uniform trace discards directional source geometry;
a further method must preserve that geometry or supply an independently
stronger joint estimate. No direction, parameter, source, precision or
norm-refinement retry follows this inconclusive application.

The sole1024-working/640-export application takes<0.043857seconds,
excluding serialization. Its5733-byte packet has SHA256
`6d81b66716ed241500982bdc3e46cf5b096a1e4922759b1ff26b255f763b2018`;
the225-line source has SHA256
`ccd86c9281ad3ed832659dae760fec62ef97c3d62dce938033e36f945c70fe33`.
One joint Euclidean geometry trace is new. There is no fixed-vector
selection, new reference action, inverse, solve, source/far query or
accepted producer/fixture replay. The original reference, complete
source energies, determinant certificate and all original allowances
are reused.

The complete source and directed result are retained at [the immutable experimental commit](https://github.com/the-omega-institute/trureturing-experiments/tree/2d9951b20841ea1c839db256382ce33b1712e79e/docs/reports/weil-c27).
This is an application of existing block minimization, determinant,
PSD trace and energy inequalities, without generic novelty or a Lean
proof. The actual stronger-target sign and retained/cofinal positivity
remain unresolved.

### Pay the same family's norm through its source responses

Keep the preceding exact source-dependent minimizer, normalized margin
$\mu$ and energy cap $E_+$. No new nominal vector is chosen. With
$\Lambda=\operatorname{diag}(t_+,D_{\rm lo}^{-1})$ and
$p=C^{-1}k$, the accepted relations imply

$$
p^*\Lambda^{-1}p\le p^*Cp=k^*C^{-1}k\le E_+.
$$

This coefficient ellipse holds for the SAME actual source as $p$, the
measured pair $m$ and the conditional residual. It does not require a
numerical inverse of $C$.

Let $H=A^*A$ be the saved twenty-profile Euclidean Gram. The physical
columns of $A$ are ordered as two good profiles followed by the eighteen
old lifted columns. Write $e_-$ for coordinate $2$ in this order, and
$H_{VV}$ for the eighteen-column Gram. Put

$$
Q=TRT^*,\qquad \gamma_\eta=\frac{\eta}{1-\eta}.
$$

Here $R$ is only the accepted positive inverse REFERENCE. The exact
minimizer and its negative margin continue to use the actual positive
core inverse $P_+^{-1}$.

The good source row is the first row of $G_{JJ}$; the second row is
the second row of $G_{JJ}$ plus the measured $m$. Consequently its
reference responses have exact good coordinates $e_1$ and
$e_2+G_{JJ}^{-1}m^*$. Define five coefficient columns in the original
frame by

$$
\begin{aligned}
z_-&=e_-,&
z_r&=\binom{e_1}{Q\rho^*},&
z_{b0}&=\binom{e_2}{Q\beta_J^*},\\
z_{b1}&=\binom{G_{JJ}^{-1}e_1}{QB_1^*},&
z_{b2}&=\binom{G_{JJ}^{-1}e_2}{QB_2^*}.
\end{aligned}
$$

The rows $B_1,B_2$ belong to the already saved conditional regression.
The measured-source response is
$z_b(m)=z_{b0}+m_1z_{b1}+m_2z_{b2}$. The new Gram is

$$
\mathcal G_5=[z_-,z_r,z_{b0},z_{b1},z_{b2}]^*
H[z_-,z_r,z_{b0},z_{b1},z_{b2}].
$$

The negative-column norm $h_0$ is reused. The two regression reference
actions are reused; only the previously unsaved $\rho$ and $\beta_J$
response products and the new Euclidean contractions are computed.
No inverse, solve or new physical source query is needed.

Let $E(m)$ be the two-response Gram of $z_r,z_b(m)$ in $H$, and
$n(m)=(z_-^*Hz_r,z_-^*Hz_b(m))$. The reference nominal family
$x_0=z_--z_rp_1-z_b(m)p_2$ satisfies

$$
\|Ax_0\|^2\le N_0:=h_0+E_+\ell_2
+2\sqrt{E_+s_0},
$$

where $\ell_2$ bounds the largest eigenvalue of
$\Lambda^{1/2}E(m)\Lambda^{1/2}$ and
$s_0$ bounds $n(m)\Lambda n(m)^*$. This follows by applying the
coefficient ellipse to both the quadratic term and the complete
negative-column cross term. The source $m$ remains shared throughout
these contractions. Interval uppers do not assert simultaneous
attainability of their endpoints.

For the real two-by-two response matrix, diagonal uppers $a,d$ and an
absolute offdiagonal upper $c$ give the elementary Rayleigh upper; choose

$$
\ell_2=\frac{a+d+\sqrt{(a-d)^2+4c^2}}2.
$$

This is a response-space bound. It is not an eigenvalue enclosure for
the original indefinite physical operator.

The SAME conditional residual $q=y-mB$ obeys
$q^*q\preceq\overline\Delta S_F$. Its response cost is controlled by
one new nonnegative trace,

$$
\tau_Q=\operatorname{tr}(H_{VV}QS_FQ),\qquad
\|VQq^*p_2\|\le
\sqrt{E_+\overline\Delta\tau_Q/D_{\rm lo}}.
$$

The trace inequality follows directly from the outer-product order;
$S_F$ need not be invertible. The bound uses this same source's
$p_2$, with $D_{\rm lo}|p_2|^2\le E_+$. Neither an independence
assumption nor an independent selection of $p_2$ and $q$ is used.

Finally, let $f_P$ be the positive-core source column multiplied by the
SAME exact $p$. Its actual inverse energy is at most $E_+$. The accepted
two-sided inverse-reference relation gives

$$
R\preceq(1+\eta)P_+^{-1},\qquad
f_P^*Rf_P\le(1+\eta)E_+.
$$

With the already saved
$\tau_P=\operatorname{tr}(T^*H_{VV}TR)$, relative inverse perturbation
and the PSD trace bound give

$$
\|VT(P_+^{-1}-R)f_P\|
\le\gamma_\eta\sqrt{\tau_P(1+\eta)E_+}.
$$

Thus the full trace enters only the inverse-reference ERROR. The
complete norm bound is

$$
N_{\rm dir}=\left(
\sqrt{N_0}
+\sqrt{E_+\overline\Delta\tau_Q/D_{\rm lo}}
+\gamma_\eta\sqrt{\tau_P(1+\eta)E_+}
\right)^2.
$$

All cross terms between nominal, conditional and inverse-error vectors
are paid by this triangle inequality. The complete sufficient comparison
is still $-\mu+\delta N_{\rm dir}$ with the original $\delta$.
No smaller baseline allowance, replacement source or truncated parameter
range is assumed.

These are applications of existing block minimization, ellipsoid
support, Schur conditioning and relative inverse inequalities. For the
related use of positive metrics on indefinite systems,
[Vecharynski--Knyazev, Definition2.2, Theorem2.3 and Corollary2.4](https://arxiv.org/abs/1104.4530)
assume a nonsingular real symmetric matrix and an SPD preconditioner,
and compare the preconditioned spectrum with that of its absolute
value. Their result does not supply this physical Euclidean norm or
commute absolute value with a general congruence. The response Gram and
error payment above supply the required source-specific metric
comparison; no general-method novelty is claimed.


The sole directed application yields the following outward enclosures of
COMPUTED certificate values. They are not source-attainable ranges or
actual eigenvalues.

| Certificate quantity | Outward enclosure |
|---|---|
| Nominal reference family norm-squared upper $N_0$ | $[8.3700696,8.3700697]\cdot10^{101}$ |
| Conditional response norm upper | $[3.3845050,3.3845051]\cdot10^{50}$ |
| Inverse-reference error norm upper | $[1.3616977,1.3616978]\cdot10^{24}$ |
| Complete family norm-squared upper $N_{\rm dir}$ | $[1.5708394,1.5708395]\cdot10^{102}$ |
| Original gain payment upper | $[6.7302343,6.7302344]\cdot10^{-33}$ |
| Complete sufficient quadratic upper | $[5.1231598,5.1231599]\cdot10^{-33}$ |
| Sufficient coefficient threshold lower | $[1.0230672,1.0230673]\cdot10^{-135}$ |

The original $\delta$ remains in
$[4.2844825,4.2844826]\cdot10^{-135}$, and the preceding normalized
margin lower remains in $[1.6070745,1.6070746]\cdot10^{-33}$.
The new norm upper improves the earlier trace upper by a factor in
$(7.46,7.48)$, but its complete gain payment still exceeds the
certified margin. The coefficient threshold is sufficient only, not
maximal. The positive sufficient upper is inconclusive about the
actual stronger-target sign or the exact family's optimal tolerance.

Even deleting the other two terms from THIS estimator leaves its
nominal-only computed expression

$$
-\mu+\delta N_0>1.97\cdot10^{-33}.
$$

This comparison concerns only fixed computed sufficient bounds.
It is not a lower bound for the exact physical quadratic or family
norm. It shows that sharpening just the conditional or inverse-error
payment, while leaving this nominal upper unchanged, cannot make this
estimator negative. A next estimate must preserve more of the joint
$p,C,m,q$ relation or provide an independent joint comparison. No
source, direction, parameter, precision or present-formula retry
follows.

The single1024-working/640-export application takes<0.046938seconds
excluding serialization. Its263-line source has SHA256
`961c1ab5dd31d8e351cd824df8d25266c9c530060dd74bec9e6fa5901b3e8aac`;
the11399-byte packet has SHA256
`6e12d77e100465978d3a9eb777280de15c1942256cbedf62c337fbe120f1c7d3`.
One five-response Gram, one conditional Euclidean trace and two
previously unsaved reference-vector products are new. The two saved
regression reference actions, previous accepted normalized margin,
full trace and all scientific producers and fixtures are reused without
replay. No new inverse, solve, source/far query or fixed-vector
selection is made.

The [source and directed packet at the immutable experimental commit](https://github.com/the-omega-institute/trureturing-experiments/tree/f5eeb74c8594a9f168a21e6a9da1ff794fbe243d/docs/reports/weil-c27)
retain the sole application. All inherited actual/common-source,
domain, exact-frame, PSD physical and Euclidean, conditional source,
source-energy, two-sided inverse-reference, complete original
512-metadata allowance, endpoint/charge and baseline-order premises
remain. This is a source-specific application of established methods,
without a generic novelty or Lean-proof claim. The stronger-target
sign and actual retained/cofinal positivity remain unresolved.
