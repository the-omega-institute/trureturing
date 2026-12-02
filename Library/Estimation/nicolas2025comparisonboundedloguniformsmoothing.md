---
bibkey: nicolas2025comparisonboundedloguniformsmoothing
authors: trureturing research synthesis
year: 2026
title: "Project application: bounded log-uniform smoothing reaches 7.2"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#project-application-bounded-log-uniform-smoothing-reaches-72
claim: "Repository applications beginning with project application: bounded log-uniform smoothing reaches 7.2. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../ArithSums/nicolas2025comparison.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#project-application-bounded-log-uniform-smoothing-reaches-72) records these sections in their original setting.

## Project application: bounded log-uniform smoothing reaches 7.2

This project derivation combines the original complete Robin response and
its deterministic centered kernels with a finite positive law built from
the existing uniform/sinc library. It extends the same all-integer clock
interval while preserving the actual unrestricted FIB reserve and each
integer's defect. It is a conditional ordinary proof, with the primary
analytic suppliers retained below; no Lean/kernel or full RH proof is
claimed. This supplement is project work, not an additional result
attributed to Nicolas's manuscript.

In this section **NC** denotes the preceding material in this source,
**FIB** denotes `docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md`,
and **PK** denotes `Library/Analytic/polak2026finiterobinca.md`. The
original sources and cited Fourier declarations used for this derivation
were read at project revision
`7f52221f2e23da81475058d5b5b6620e68709401`; the present supplement
reuses their definitions and conventions.

### 1. Exact theorem and premises

Write `g` for Euler's constant, to distinguish it from zero ordinates. Put

\[
 A_-=\tfrac72 10^{46},\quad A_+=\tfrac{36}{5}10^{46},\quad
 H=3\cdot10^{12},\quad k=23,\quad a=\frac5{2H}=\frac1{1200000000000}.
\]

For every real \(A_-<A\le A_+\), put \(L=\log A\), \(T=\sqrt A L\).
Under the premises below the complete signed integral satisfies

\[
 -T I_\psi(A)<U<Q_R-\frac3{1000},\qquad
 Q_R=\frac{67838284064811}{83593750000000}.
\tag{GAK1}
\]

For **each** integer \(n\) whose own clock \(A=\log n\) lies in that
interval, at its own price \(\lambda=1/(AL)\),

\[
 T\left[g+\log L-\log\frac{\sigma(n)}n\right]
 >\frac3{1000}+\frac{L}{(L+2)^3}+T d_A(n)>0.
\tag{GAK2}
\]

The required primary analytic inputs remain conditional in this conditional derivation:

1. The classical zeta explicit formula, in its endpoint-inclusive
   Stieltjes/half-value convention, and the integration and limiting
   conventions used in NC (GR5)–(GR8). Its constant term is \(-\log(2\pi)\)
   and its trivial-zero term is \(-\tfrac12\log(1-x^{-2})\). The exponential
   integral has the horizontal-from-left-infinity convention described in
   NC's Akatsuka Proposition 4.4 application. No lateral \(i\pi\) is added.
2. Effective unconditional PNT/Mertens convergence supplying the exact
   tail identity and an absolute constant \(C_\psi\) with
   \(|\psi(x)-x|\le C_\psi x/\log^2(2+x)\) for all \(x>0\), as in NC (GR3).
   These are logarithmic-error inputs, not a square-root error or an
   inferred short-interval theorem.
3. The actual nontrivial zero multiset \(\rho=\beta+i\gamma\),
   \(0<\beta<1\), with multiplicities \(m_\rho\), conjugation symmetry,
   the classical convergent zero count and identity
   \(\sum_\rho m_\rho/[\rho(1-\rho)]=c_0=2+g-\log(4\pi)<1/20\).
4. Platt–Trudgian's finite verification (through height 3000175332800)
   supplying \(\beta=1/2\) only for \(|\gamma|\le H\), and the full positive-
   ordinate bound
   \(S_2(H)=\sum_{\gamma>H}m_\rho/\gamma^2<1.48\cdot10^{-12}\).
   PK (F3), (Z4) identify the Hasanalizade–Shen–Wong zero-count supplier.
   Neither computation nor the complete primary proof is rerun here.
5. Dusart arXiv:1002.0442v1, Theorem 5.2, the exact rows
   \((2,0.01,7713133853)\) and \((2,1/5,3594641)\), and Proposition 3.2
   \(0\le\psi(t)-\vartheta(t)<1.00007\sqrt t+1.78t^{1/3}\).
   The classical Chebyshev estimate \(\vartheta(y)\le2y\) is also used;
   NC supplies it from the same source's \(k=0\) row. Finite computations
   underlying these sources remain external premises.

The complete coefficient bounds and the deterministic transport below are
derived, rather than assumed as law-general versions of Gamma results.
The reserve's numerical start and infinity anchor are also traced and
derived below. The all-integer theorem needs no CA, CNS, properness,
SevenSmooth, Kalyabin, Axler finite Robin stop or Nicolas effective
envelope premise. Those are extra conditions solely for the final
same-global-maximizer corollary in section 10.

### 2. Construct the entire positive law and compute exact moments

Use the finite product probability space of \(k\) copies of the uniform
law on \([-a,a]\). Let \(U_j\) be its coordinate variables, let
\(Y=\sum_{j=1}^k U_j\), and write

\[
 S(z)=\begin{cases}\sinh z/z&z\ne0,\\1&z=0,\end{cases}\quad
 d=k\log S(a),\quad C=e^{Y-d}.
\]

The original project uniform interval density is nonnegative, integrable
and of integral one. Its transform convention is
\(\int f(x)e^{izx}\,dx\). The existing theorem
`InfiniteSincProduct.uniformIntervalFourierLaplace_eq_complexSinc`
at frequency \(-iz\) gives

\[
 \mathbb E e^{zU_j}=\operatorname{complexSinc}(-iaz)=S(az).
\]

Alternatively the integral is \((2a)^{-1}\int_{-a}^a e^{zx}dx\), with
the removable value at \(z=0\). For each complex \(z\), its absolute
value is bounded on the finite product domain. Finite-product Fubini
and independence therefore give \(\mathbb E e^{zY}=S(az)^k\).
There is no infinite-product limit in this construction.

For \(C^z=e^{z\log C}\), with the real logarithm of \(C>0\),

\[
 H_C(s):=\mathbb E C^{s-1}
 =S(a(s-1))^k e^{-(s-1)d}.
\tag{GAK3}
\]

Every complex moment exists, and this is an entire function. In particular

\[
 \mathbb EC=1,\quad \mathbb EC^{-1}=S(a)^{2k},\quad
 \operatorname{Var} C=\mathbb E(C-1)^2
 =\frac{S(2a)^k}{S(a)^{2k}}-1=(a\coth a)^k-1.
\tag{GAK4}
\]

The last equality uses \(S(2a)=S(a)\cosh a\). The mean is exactly one
on the **whole** law, before any restriction to scales.

Let \(x=a^2\in(0,1)\). Positive series give

\[
 1\le S(a)=\sum_{n\ge0}\frac{x^n}{(2n+1)!}\le\frac1{1-x}.
\]

The coefficients in

\[
 \cosh a-S(a)=\frac{a\cosh a-\sinh a}{a}
 =\sum_{n\ge1}\frac{2n}{(2n+1)!}x^n
\]

start at \(1/3\). The ratio of coefficient \(n+1\) to coefficient
\(n\) is exactly \(1/[2n(2n+3)]\le1/10\). Thus all coefficients
are at most \(1/3\), and division by \(S(a)\ge1\) gives

\[
 0\le a\coth a-1\le\frac{x}{3(1-x)}=:b.
\]

For a nonnegative number \(b\) with \(kb<1\),
\((1+b)^k=\sum_{j=0}^k\binom kj b^j\le\sum_{j\ge0}(kb)^j\),
since \(\binom kj\le k^j\). Consequently

\[
 \operatorname{Var}C\le V_*:=\frac{kx}{3-(k+3)x},\qquad
 \mathbb EC^{-1}\le (1-x)^{-2k}\le M_*:=\frac1{1-2kx}.
\tag{GAK5}
\]

The inverse bound follows from \((1-x)^{2k}\ge1-2kx>0\), so
reciprocals have the displayed direction. All denominators are positive.

Furthermore \(0\le d\le kx/(1-x)\), because
\(-\log(1-x)=\log(1+x/(1-x))\le x/(1-x)\). Every point in the
support obeys

\[
 |\log C|\le\epsilon:=ka+\frac{kx}{1-x}<\frac1{1000}.
\]

The elementary inequalities \(e^{-\epsilon}\ge1-\epsilon\) and
\(e^\epsilon\le(1-\epsilon)^{-1}\), the latter by positive series,
give the stronger exact rational comparisons

\[
 \frac{99}{100}<1-\epsilon\le C\le\frac1{1-\epsilon}<\frac{101}{100}.
\tag{GAK6}
\]

These are support bounds, not high-probability bounds. No outside-law
event exists; in particular \(CA>1\) on the entire interval.

### 3. All-frequency sine bound and actual complex normalization

For all real \(v\) with \(|v|\ge5/2\),

\[
 \frac{|\sin v|}{|v|}\le\frac14.
\tag{GAK7}
\]

To prove it on \([5/2,\pi]\), \(\sin v/v\) is decreasing on
\((0,\pi)\): the numerator \(v\cos v-\sin v\) of its derivative
vanishes at zero and has derivative \(-v\sin v<0\). At \(5/2\),
the sine Taylor prefix through degree nine is
\(P_9=\sum_{j=0}^4(-1)^j(5/2)^{2j+1}/(2j+1)!<5/8\).
The omitted alternating tail starts negative and its terms decrease:
already the ratio from degree nine to degree eleven is
\((5/2)^2/(10\cdot11)<1\), and later ratios are smaller. This
justifies the upper bound even though the very first Taylor terms need
not decrease. On \([\pi,4]\),
\(|\sin v|\le v-\pi<v-3\le v/4\), by the derivative bound
\(|\cos v|\le1\), \(\pi>3\), and \(v\le4\). For \(v\ge4\)
use \(|\sin v|\le1\). Reflection proves the negative axis. The
classical \(3<\pi<4\) fixes these adjoining bands.

Now take the **actual** \(u=\beta-1\in(-1,0)\) and \(|\gamma|\ge H\).
The identity

\[
 |\sinh(a(u+i\gamma))|^2=\sinh^2(au)+\sin^2(a\gamma)
\]

and \(|a(u+i\gamma)|\ge|a\gamma|\ge5/2\) imply

\[
 |S(a(u+i\gamma))|
 \le\frac14+\frac25\sinh a
 \le\frac14+\frac25\frac{a}{1-x}.
\]

Here \(\sqrt{b^2+c^2}\le|b|+|c|\), \(|u|<1\), and the positive
hyperbolic series were used. The normalization is retained:
\(e^{-ud/k}=S(a)^{-u}\le S(a)\le(1-x)^{-1}\). Therefore (GAK3) gives

\[
 |H_C(\beta+i\gamma)|\le q_*^k<q^k,\quad
 q_*:=\frac{1/4+(2/5)a/(1-x)}{1-x}<q:=\frac{2501}{10000}.
\tag{GAK8}
\]

This is uniform for **all** \(0<\beta<1\) and every ordinate in the
tail, both signs. It does not substitute \(u=-1/2\).
For every zero, including the head, let \(\theta=1-\beta\in(0,1)\).
Positivity and concavity of \(t^\theta\) give

\[
 |H_C(\rho)|\le\mathbb EC^{-\theta}
 \le(\mathbb EC^{-1})^\theta\le M_*.
\tag{GAK9}
\]

This bound needs no head criticality. Criticality will be used separately
only to bound the head coefficient.

### 4. Consume the original complete coefficient and deterministic dilations

Retain

\[
 D(t)=\psi(t)-t,\quad k_0(t)=\frac{1+\log t}{t^2\log^2t},\quad
 w(t)=\frac{1+\log t}{\log^2t},\quad
 F_A(s)=\frac1s\int_A^\infty t^{s-2}w(t)dt.
\tag{GAK10}
\]

Thus \(F_A=A^{s-1}/(sL)-\operatorname{Ei}((s-1)L)\) in the source
convention. No replacement by just its leading term is made. For
\(h(t)=tw'(t)=-(\log t+2)/\log^3t\), two integrations by parts give
NC (H1), independently:

\[
 F_A(s)=\frac{w(A)A^{s-1}}{s(1-s)}
 +\frac{h(A)A^{s-1}+\int_A^\infty t^{s-1}h'(t)dt}{s(1-s)^2}.
\tag{GAK11}
\]

All boundary terms at infinity vanish for \(0<\Re s<1\),
\(h'(t)=2(\log t+3)/(t\log^4t)>0\), and
\(\int_A^\infty h'(t)dt=-h(A)\). The numerator of the second term
is consequently at most \(2|h(A)|A^{\beta-1}\) in modulus. This yields
the complete NC (GJ1) estimate

\[
 T|F_A(\beta+i\gamma)|
 \le(1+1/L)\frac{A^{\beta-1/2}}{|\rho||1-\rho|}
 \left(1+\frac{2(L+2)}{L(L+1)|1-\rho|}\right).
\tag{GAK12}
\]

NC (H5) is a compatible derived \(\gamma^{-2}\) leading-plus-error
envelope; it need not be assumed instead of (GAK11). For finite endpoints
\(R\ge A\), integration by parts using \(w'\le0\) gives

\[
 |F_{A,R}(s)|\le\frac{2w(A)A^{\beta-1}}{|s||1-s|}.
\tag{GAK13}
\]

This is NC (U2), uniform in \(R\), with the complete finite coefficient.
For \(|\gamma|\ge4\), it is at most \(2w(A)/\gamma^2\).

For a deterministic \(c>0\), define exactly the NC (GR5)–(GR7) objects

\[
 J_c(A)=-\frac1c\int_A^\infty D(cu)k_0(u)du,\quad
 Z_c(A)=\sum_\rho m_\rho c^{\rho-1}F_A(\rho),\quad r_c=J_c-Z_c.
\tag{GAK14}
\]

On our whole support, \(c\ge.99\) and \(cA>1\). The PNT premise
gives a constant independent of \(c\) with
\(|D(cu)|/c\le K u/\log^2u\) for \(u\ge A\). This follows directly
from \(\log(2+cu)\ge\log u+\log(.99)\ge\tfrac12\log u\).
After multiplication by \(k_0(u)\), the majorant is a constant times
\(1/[u\log^3u]\), which is integrable. Hence absolute Fubini proves
\(J_\mu:=\mathbb EJ_C\) exists and may be averaged inside its integral.

The entire **integrated coefficient** series can also be averaged
absolutely. Indeed (GAK13) bounds its high part uniformly by
\(2w(A)\gamma^{-2}\), since
\(c^{\beta-1}A^{\beta-1}=(cA)^{\beta-1}\le1\). The finitely many
lower zeros are uniformly bounded on the compact scale support. The
zero count supplies summability. Thus

\[
 Z_\mu:=\mathbb EZ_C
 =\sum_\rho m_\rho H_C(\rho)F_A(\rho),\quad
 J_\mu=Z_\mu+r_\mu,\quad r_\mu=\mathbb Er_C.
\tag{GAK15}
\]

This absolute exchange is for the integrated \(F_A\) series. It is
**not** an absolute interchange of the unsmoothed \(x^\rho/\rho\)
explicit-formula series with an infinite integral. For (GAK14)'s explicit
formula, take the source's finite-endpoint/truncated formula first,
then its integrated convergence and (GAK13); the uniform summable bound
pays the scale-endpoint limit, exactly as in GR7. The half-value change
at prime powers affects no Lebesgue integral. This analytic limiting
input remains one of the named premises in section 1.

Substitution \(x=cu\) in the full explicit formula gives the exact
elementary response for \(cA\ge1\):

\[
 r_c(A)=\frac{\log(2\pi)}{cAL}
 +\frac12\int_{cA}^\infty\log(1-x^{-2})
       \frac{1+\log(x/c)}{x^2\log^2(x/c)}dx.
\tag{GAK16}
\]

The second term is nonpositive and integrable. In fact our support has
\(cA\gg1\), so there is no logarithmic endpoint singularity; the
source also treats the integrable endpoint \(cA=1\). Since
\(\log(2\pi)<2\), this gives

\[
 T r_\mu\le\frac{2\mathbb EC^{-1}}{\sqrt A}
 \le\frac{5M_*}{\sqrt A}.
\tag{GAK17}
\]

The last relaxed allowance agrees with the candidate. It is directed,
not an absolute bound. The full pole/constant and trivial-zero terms
have been retained in (GAK16). NC (GE2) proves the bound for all \(c>0\),
including its separate \(cA<1\) branch using \(D(x)=-x\), GR6 and U2;
our law assigns that branch zero probability by (GAK6). GR8's unquantified
absolute constant is not used for the numerical budget.

Conjugation of actual zeros and (GAK3), (GAK10) shows \(Z_\mu\) is real.
The signed equality at \(c=1\) is \(J_1=-I_\psi(A)\), including its
original full elementary correction. The transport next compares this
entire \(J_1\) with \(J_\mu\); one must not drop or separately
double-count \(r_1\).

### 5. Derive law-centered transport, preserving all atoms

Set

\[
 h_A(t)=\frac1{\max(A,t)\log\max(A,t)},\quad
 w_c(t)=c^{-1}h_A(t/c),\quad
 a_A(t)=\begin{cases}-1/(AL)&0<t\le A,\\1/(t\log^2t)&t>A.\end{cases}
\]

NC (GP4)'s deterministic estimates give
\(\int|w_c-h_A|(d\psi+dt)\le K(c+c^{-1})/L\). For completeness,
below \(A\max(1,c)\) bound the two weights by their constants and
use \(\psi(t)\ll t\); above that point their absolute difference is

\[
 \frac{|\log c|}{t\log t\log(t/c)}
 \le\frac{|\log c|(1+|\log c|/L)}{t\log^2t}.
\]

Partial summation with \(\psi(t)\ll t\) makes the latter summable.
The constants are uniform on \([.99,1.01]\). Also
\(\int a_A dt=0\), and \(\int|a_A|(d\psi+dt)<\infty\).
Changing variables in finite integrals shows
\(\int(w_c-h_A)dt=0\); its upper endpoint difference is
\(\log\log(R/c)-\log\log R\to0\).

Integration by parts, with the PNT boundary at infinity and \(D(t)=-t\)
below 1, gives the deterministic GP5 identity

\[
 J_1-J_c=\int(w_c-h_A)d\psi=\int(w_c-h_A)dD.
\]

Only absolutely convergent differences are used. Define
\(B_c=w_c-h_A-(c-1)a_A\). Absolute Fubini and the exact **whole-law**
mean \(\mathbb E(C-1)=0\) give

\[
 J_1-J_\mu=\mathbb E\int B_C(t)dD(t).
\tag{GAK18}
\]

This is the law-general version of NC (GS6), derived before splitting.
It requires no Gamma identity.

For \(.99\le c\le1.01\), let \(e=c-1\), and split \(B_c=b_c+v_c\):

\[
 b_c(t)=\begin{cases}
 e^2/(cAL),&0<t\le A,\\
 [t(\log t-\log c)]^{-1}-(t\log t)^{-1}-e/(t\log^2t),&t>A.
 \end{cases}
\tag{GAK19}
\]

For \(t>A\), let \(v=\log t\), \(r=v-\log c\). The second
dilation derivative of \(1/[t(v-\log c)]\) and its \(t\)-derivative are

\[
 \frac{2-r}{tc^2r^3},\qquad \frac{r^2-6}{t^2c^2r^4}.
\]

Throughout the segment from 1 to \(c\), \(c\ge.99\),
\(r\ge v-.01\ge.999v\), and \(r>2\), \(r^2>6\), since
\(L>107>78\). Their moduli are at most
\(1.024/(t v^2)\) and \(1.024/(t^2v^2)\), respectively.
Taylor's integral remainder, whose weight integrates to \(e^2/2\),
therefore proves the deterministic GK2 bounds

\[
 |b_c(t)|\le\frac{.512e^2}{t\log^2t},\qquad
 |b'_c(t)|\le\frac{.512e^2}{t^2\log^2t}.
\]

Use the actual right-continuous \(D(A)\), including its atom. Partial
summation with the change of formula at \(A\) gives

\[
 \int b_c dD=
 [e^2/(cAL)-b_c(A+)]D(A)-\int_A^\infty D(t)b'_c(t)dt.
\]

The upper boundary vanishes. With
\(\eta_0(A)=\sup_{t\ge A}|D(t)|/t\), the three contributions give

\[
 \left|\int b_c dD\right|
 \le\frac{\eta_0(A)e^2}{L}
 [100/99+.512+.512/L]\le\frac{2\eta_0(A)e^2}{L}.
\tag{GAK20}
\]

Only values \(t\ge A\) of the global error were used. The contribution
below \(A\) is the constant part integrated exactly to \(D(A)\).

The residual \(v_c\) vanishes off the cutoff interval. Its exact values
are those of \(B_c-b_c\), not an arbitrary almost-everywhere version:

* For \(c>1\), on \(A<t<cA\) it equals
  \(1/(cAL)-1/[t\log(t/c)]\), and \(v_c(A)=v_c(cA)=0\).
* For \(c<1\), on \(cA<t\le A\) it equals
  \(1/[t\log(t/c)]-1/(cAL)\), and \(v_c(cA)=0\).
* For \(c=1\), it is zero everywhere.

The function \(1/[t\log(t/c)]\) decreases throughout these intervals,
so \(v_c\le0\), including its actual endpoint values. Thus the
nonnegative atomic measure \(d\psi\) gives

\[
 \int v_c dD=\int v_c d\psi-\int v_cdt\le-\int v_cdt.
\]

This retains an atom at \(A\) for \(c<1\) with its nonpositive sign;
an atom at \(cA\) has zero coefficient. For \(c>1\), the possibly
discontinuous right limit at \(A\) does not change the actual atom
value zero. There is no replacement of \(d\psi\) by a density.

On the whole cutoff interval \(t\ge.99A\),
\(\log(t/c)\ge L-.01\). Hence

\[
 \left|\frac{d}{dt}\frac1{t\log(t/c)}\right|
 \le\frac{1.034}{A^2L}.
\]

The worst ratio is bounded at \(L=78\) by
\(.99^{-2}[78/(78-.01)][1+1/(78-.01)]<1.034\); both logarithmic
factors decrease with \(L\). Since \(v_c(cA)=0\), a triangular
Lebesgue-area bound proves the deterministic GK4 inequality

\[
 \int v_c dD\le\frac{1.034(A|e|)^2}{2A^2L}<\frac{.52 e^2}{L}
\tag{GAK21}
\]

when \(e\ne0\); the non-strict form holds also at zero.
NC (GS9)'s bounded variation ensures the local integrals exist, but
its short-interval error bound is not used. In particular no error
estimate below \(A\) is needed to pay the \(c<1\) residual.

Averaging (GAK20)–(GAK21) in (GAK18), using the entire support and (GAK4), yields

\[
 T(J_1-J_\mu)\le(.52+2\eta_0(A))\sqrt A\operatorname{Var}C.
\tag{GAK22}
\]

There is no outside-scale cost and no conditional mean. We have thus
rederived the necessary GK3/GK4 averaging; NC's Gamma-specific GK1 or
GK6 is not an assumption. Combining (GAK15), (GAK17), (GAK22), and \(J_1=-I_\psi\),

\[
 -T I_\psi(A)\le T|Z_\mu(A)|
 +(.52+2\eta_0(A))\sqrt A V_*+\frac{5M_*}{\sqrt A}.
\tag{GAK23}
\]

### 6. Pay the entire actual zero spectrum and full remainder

For every zero,

\[
 \Re\frac1{\rho(1-\rho)}
 =\frac{\gamma^2+\beta(1-\beta)}{|\rho(1-\rho)|^2}>0.
\]

On the verified head it is the positive real weight
\(1/(\gamma^2+1/4)\). The classical identity for \(c_0\) therefore
bounds the head sum of absolute weights by \(c_0\); its tail cannot
cancel a positive head contribution. On the unverified tail,
\(|\rho||1-\rho|\ge\gamma^2\), so the complete tail weight is at
most \(2S_2(H)\). The factor two counts the negative ordinates by
conjugation with the same multiplicities, rather than creating another
zero population.

For \(L>78\), (GAK12)'s full remainder factor on the head is below 1.054,
since \(|1-\rho|\ge1/2\) and
\(4(L+2)/(L(L+1))\le4\cdot80/(78\cdot79)<.054\).
On the tail \(|1-\rho|\ge|\gamma|>H\), so the factor is below 1.0001.
The rational function \((L+2)/(L(L+1))\) decreases for positive \(L\).
Equations (GAK8), (GAK9), (GAK12) thus give, for the **complete** series,

\[
 T|Z_\mu(A)|<(1+1/L)
 [1.054 M_*c_0+2(1.0001)\sqrt A S_2(H)q^{23}].
\tag{GAK24}
\]

The head uses \(A^{\beta-1/2}=1\). Only there is criticality assumed.
The tail retains its actual \(\beta\), before the valid upper bound
\(A^{\beta-1/2}\le\sqrt A\). Its \(q^{23}\) already includes the
actual-real-part normalization, so no additional \(M_*\) factor is
required in that tail term. All heights through infinity are included.
This derives the replacement for the Gamma damping in GJ2; neither
GJ2 nor a Gamma moment law is invoked.

### 7. Uniform rational budget for every real clock

Use exact integer fractions throughout. For
transcendental enclosures use, for \(1\le y\le2\) and
\(z=(y-1)/(y+1)\),

\[
 q_m(y)=2\sum_{j=0}^{m-1}\frac{z^{2j+1}}{2j+1},\quad
 0\le\log y-q_m(y)
 \le\frac{2z^{2m+1}}{(2m+1)(1-z^2)}.
\tag{GAK25}
\]

This follows by integrating the geometric series for \((1-z^2)^{-1}\)
and bounding every omitted denominator by \(2m+1\). Divide a rational
\(y\ge1\) by powers of two to reach \([1,2)\), and add its multiple
of the enclosure for \(\log2\). At \(m=64\), the exact fractions give
\(\log10>2.3\) and \(\log(7/2)>1.25\). Thus on the **whole** interval,

\[
 L>46(2.3)+1.25=107.05>107,\quad \sqrt A>10^{23},\quad
 A^{2/3}>10^{30}.
\]

The stronger Dusart row applies to **every** \(t\ge A\), because even
the lower endpoint exceeds 7713133853. Proposition 3.2 and the decreasing
error functions give, independently of the upper endpoint,

\[
 \eta_0(A)\le\frac{.01}{L^2}+1.00007A^{-1/2}+1.78A^{-2/3}
 <\frac{.01}{107^2}+\frac{1.00007}{10^{23}}+
   \frac{1.78}{10^{30}}<10^{-6}.
\tag{GAK26}
\]

This is NC (GM3)'s lower-clock argument, not a restriction to its old
Gamma upper endpoint. Set \(r=(671/250)10^{23}=2.684\cdot10^{23}\).
Its square is \(7.203856\cdot10^{46}>A_+\). Hence
\(\sqrt A<r\) even at the included upper endpoint.

Define the following exact positive rational numbers:

\[
\begin{split}
 U_h&=\frac{108}{107}\frac{527}{500}\frac1{20}M_*,\\
 U_t&=2\frac{108}{107}\frac{10001}{10000}r
                \frac{37}{25\cdot10^{12}}\left(\frac{2501}{10000}\right)^{23},\\
 U_v&=\frac{260001}{500000}rV_*,\qquad
 U_e=\frac{5M_*}{10^{23}},\qquad U=U_h+U_t+U_v+U_e.
\end{split}
\tag{GAK27}
\]

Each replacement in (GAK23)–(GAK24) increases a positive allowance. All bounds
are uniform for real \(A\), not values sampled at endpoints. Exact rational substitution proves

\[
 U_h<.053193,\quad U_t<.011502,\quad U_v<.743074,\quad U_e<6\cdot10^{-23},
\]

and, using the full fractions rather than these rounded displays,

\[
 .003755<Q_R-U<.003756,
 \qquad Q_R-U>\frac3{1000}.
\tag{GAK28}
\]

The displayed allowances are exact rational definitions, so the final
comparison is an integer cross-multiplication. Positive-series enclosures
justify the logarithmic constants before this subtraction; they do not
certify the primary analytic suppliers.

### 8. Reuse the same effective unrestricted reserve

Use exactly the unrestricted pressure, including the integer one,
\[
 M(\lambda)=\max_{m\ge1}[\log(\sigma(m)/m)-\lambda\log m],
 \qquad R(x)=P_{\rm pp}(x)-\frac{\psi(x)}{x\log x}
              -M(1/(x\log x)).
\tag{GAK29}
\]
FIB §§87/98/111 provide the finite prime-prefix maximization, all ties,
and the nonnegative reserve. Its finite §93.2 bound and (250.3) give
\[
 0\le R(x)\le5x^{-2/3}+2/x+1/[2(\sqrt x-1)]\longrightarrow0.
\]
The event-safe argument in FIB §§249–250, already consumed in NC
(GAI3)–(GAI4), uses the exact Dusart reserve row
$(2,1/5,3594641)$, higher reference layers, paired left/right states,
and this zero-at-infinity anchor. Its explicit start is $x\ge e^{100}$;
it does not differentiate a reserve asymptotic or transfer the finite
Robin value at 5040. Reuse its complete conclusion (250.6):
\[
 R(x)>\frac{c_R+c_2/\log x}{\sqrt x\log x}
             +\frac1{\sqrt x(\log x+2)^3},
 \quad c_R=2(\sqrt2-1),\quad
 c_2=-2(\sqrt2-1)-\sqrt2\log2.
\tag{GAK36}
\]
At the present $x=A$, $L>107$ pays that start. Exact squaring and
(GAK25)'s positive log series certify
\[
 \rho_-=2828427/2000000<\sqrt2<\rho_+=1767767/1250000,
 \qquad \log2<\ell_+=2166085/3125000.
\]
Use the lower root in the positive term and upper root/logarithm in
the subtracted term, and then $L>107$. Thus the same actual reserve gives
\[
 TR(A)>Q_R+\frac{L}{(L+2)^3},\qquad
 Q_R=2(\rho_--1)-\frac{2(\rho_+-1)+\rho_+\ell_+}{107}
 =\frac{67838284064811}{83593750000000}.
\tag{GAK37}
\]
This is reuse of the paid lower-clock reserve, with its original full
assumptions and event conventions, rather than a new reserve theorem.

### 9. Keep each integer's actual defect

The PNT/Mertens tail identity, FIB 87.3 and NC's full-response formula,
is

\[
 I_\psi(A)=g+\log L-\frac1L-P_{\rm pp}(A)+\lambda\psi(A).
\tag{GAK38}
\]

It also follows by differentiating this continuous finite expression:
its derivative is \(-D(A)k_0(A)\), its prime-power jumps cancel,
and its limit is zero by the named PNT/Mertens input.
Define the actual nonnegative price defect

\[
 d_A(n)=M(\lambda)-W(n)+\lambda\log n\ge0.
\]

For \(A=\log n\), adding (GAK29), (GAK38) and this defect, with
\(\lambda A=1/L\), proves exactly

\[
 \Delta(n):=g+\log L-W(n)=I_\psi(A)+R(A)+d_A(n).
\tag{GAK39}
\]

The pressure and \(R(A)\) have not been replaced by a different
optimizer or a restricted maximum. Equations (GAK23)–(GAK28), (GAK37), (GAK39)
prove (GAK2), for every integer in the stated interval, including its
upper endpoint. Since \(T>0\), \(\Delta(n)>0\) is precisely
\(\sigma(n)<e^g n\log\log n\). No defect was set to zero, including
for a non-CA integer. There is no inference for every smaller integer
or for an unbounded clock interval.

### 10. Same least global maximizer corollary and remaining boundaries

For this separate corollary retain **all** original selection and
lower-clock suppliers, as spelled out in NC's section beginning at
line 6743 and its earlier G1–G9, GH/GL finite ladder:

* Under a Robin violation, CNS Theorems 4(ii), 5(iii) select the same
  least integer \(N>5040\) attaining the **global maximum** of
  \(G(n)=\sigma(n)/(n\log\log n)\), at level at least \(e^g\).
* CNS Fact 1 and GA2 give properness and \(N/p\ge4>e\) for deletion.
  Mantovanelli's archived direct tangent bridge supplies regular CA
  optimality at the exact price \(1/(A\log A)\). A support-based
  CA-family price is not substituted.
* The unrestricted-exponent SevenSmooth exclusion removes support
  index at most four. Kalyabin's stated endpoint hypotheses then give
  \(P=P^+(N)<A=\log N<P^+\), with exponent one at \(P\).
  This fixes the actual full-support minimization, \(d_A(N)=0\), and
  its core identity. None of these zero-defect statements are moved to
  arbitrary integers.
* Axler's cited finite stop through the \(K\)th primorial,
  \(K=999999476056\), supplies the initial clock. The exact Nicolas
  \(N^{(0)}\) threshold is paid by
  \(\log N^{(0)}<66(1000000007)<K/2<A\), so the effective
  6.78 branch is retained. GA2 pays the absent-prime suffix while
  keeping the primorial cutoff, support endpoint and clock distinct.
* The original Nicolas/Dusart core and finite signed-response ladder,
  including the original finite-height, density and zero-free suppliers
  where used, puts this **same** selected \(A\) above
  \((7/2)10^{46}\). Their source proofs, finite computations and
  preprint/archive statuses are unchanged conditional suppliers.

If that same \(N\) also had \(A\le7.2\cdot10^{46}\), (GAK2) would give
\(\Delta(N)>0\), contradicting its global counterexample level.
Therefore, with this complete unchanged extra chain,
\(\log N>7.2\cdot10^{46}\). This is **not** a least-counterexample
bound. The new all-integer interval argument itself does not require
this extra chain, and does not independently audit all its primary proofs.

For fixed \(a,k\), \(V_*>0\) and \(q^k>0\). Both the transport
and unverified-tail allowances grow with \(\sqrt A\). Thus the
fixed-law construction gives no unbounded signed Robin estimate,
full RH proof or official acceptance.

### 11. Library reuse and actual missing formal content

The immutable project toolchain is 4.33.0; its manifest pins Mathlib to
`db584cd6d46c92f209a44c0f1c829460d327499d`. Source inspection was of
the original three entire Lean modules, the related DyadicComplexDecay
module, and their complete Blueprints,
not their runtime evidence. The Blueprints' existing machine-check
claims are source descriptions, not new certifications by this derivation.

The reusable project declarations are:

* `InfiniteSincProduct.uniformIntervalDensity`, its nonnegativity,
  integrability and integral-one facts, and
  `uniformIntervalFourierLaplace_eq_complexSinc`, for the one-factor
  complex identity at frequency \(-iz\).
* `DyadicConvolutionDensity.dyadic_partial_convolution_fourierLaplace`
  and its tilt/convolution proof pattern, with actual nonnegativity,
  mass-one and compact-support results. The public finite theorem
  specifically uses dyadic widths and \(n+1\) factors; it is not already
  the 23 equal-width law. Its finite induction/Fubini machinery can be
  reused or factored through a general finite-width bridge. One must
  not silently instantiate equal widths in a dyadic-only signature.
* `DyadicTransformDecay.sinc_product_decay_bound` and
  `dyadic_density_transform_decay` concern the infinite dyadic density
  on **real frequencies**. They provide the existing finite-prefix
  norm argument and real sinc bounds, but do not directly prove the
  normalized finite-law bound for all actual \(\beta-1+i\gamma\).
* The related `DyadicComplexDecay.dyadic_transform_explicit_strip_decay`
  already proves explicit inverse-power decay for the infinite dyadic
  density at all complex frequencies. Its proof supplies the existing
  uniform-factor exponential/inverse bounds and the normalized-prefix
  argument. That general dyadic strip theorem should also be reused;
  its signature and constants do not themselves give the equal-width,
  mean-one law's sharper normalized factor \(.2501\) above \(H\).

Neither infinite dyadic nonvanishing nor all-order real decay is needed
as a premise of the present finite law. Do not duplicate these existing
uniform/sinc facts, or introduce an independent complex-sinc definition.

The genuinely missing consumed formal bridge comprises the finite
equal-width law and its pushforward by \(e^{Y}/S(a)^{23}\), its exact
whole-law centering and moments, the normalized complex-strip tail
bound, and the endpoint-inclusive deterministic centered transport
with absolute Fubini for the **full** \(F_A\) series and exact elementary
response. The unrestricted-pressure identity, event-safe reserve
start/infinity anchor, actual per-integer defect and conditional primary
supplier interfaces must accompany that bridge for the complete theorem.
A scalar wrapper of (GAK28), or an unproved law-general invocation of
Gamma GK6/GJ2, would not consume those obligations.

The OpenAI/math checkout at
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`, toolchain 4.34.1, is not a
premise of this derivation. Its differently pinned closure is not claimed
to have compiled against this project toolchain.

The reasoning discipline was to check the positive law, complete
deterministic response and same actual reserve before combining their
scalar budgets; to retain signed identities until a directed bound
permits absolute values; and to distinguish an ordinary conditional
deduction from independent certification of primary analytics.

## Project application: complete event cells sample the own-size clock

Keep (ASC1)–(ASC7), the actual first-prime sample $\mathcal P_X$,
its inclusive largest optimizers $N_p=C_{b_p}$ and their own clocks
$A_p=\log N_p$. The full event construction in the
[Mantovanelli interface](../Analytic/mantovanelli2026primeworkload.md#actual-sample-and-finite-support)
supplies the underlying states. The application below uses ordinary
bounded-variation endpoint quadrature; it is not a new quadrature,
zero-density or prime-distribution theorem. It is a conditional
project deduction, without Lean certification or a historical
originality claim.

Put $L=\log X$, $H=X^{3/10}$ and $J_X=[X/2,4X]$. For each fixed
$X$, keep $H$ fixed while varying $A\in J_X$, and define

$$
V_X(A)=\sqrt A\log A\sum_{|\operatorname{Im}\rho|\le H}
 m_\rho F_A(\rho)+r_A,
\qquad f_X(A)=(V_X(A)-1/2)_+^2.
\tag{OCQ1}
$$

Here $F_A$ is the complete coefficient (M1), and $r_A$ is the complete
elementary correction after (G9). All distinct actual zeros retain
their multiplicities and real parts; both ordinate signs and every
zero exactly at $H$ remain in the head. Conjugate pairing makes $V_X$
real. At each actual sample, $V_X(A_p)=V_p(H)$ from (ASC3).

### Use every activation layer in the size partition

If there are no layer events in $[X,3X)$, the selected sample sum
is zero and the inequality is immediate. Otherwise enumerate all
distinct event prices $e_1<\cdots<e_k$ in this band. Let $B_i=\log C_{e_i}$ be the post-event size after all
ties, and let $B_0$ be the size immediately before $e_1$. Local
finiteness and the complete activation rule give

$$
B_i-B_{i-1}=\sum_{\tau_{p,j}=e_i}\log p=:h_i>0.
\tag{OCQ2}
$$

Thus $B_0<\cdots<B_k$ is a partition in the actual size coordinate,
even though the prices need not be equally spaced. If $X$ itself
is an event, its whole jump belongs to the first cell. An event at
$3X$ is excluded. Higher-layer events and every tied layer stay in
this partition.

For a first-prime event at $e_i=b_p$, the existing calibration
$p<b_p<p+1$ gives $p\ge X-1\ge X/2$ eventually. Hence

$$
h_i\ge\log p\ge L-\log2.
\tag{OCQ3}
$$

First-prime event prices are strictly increasing in $p$, so at most
one selected sample uses a given cell. The $j$th layer price is also
strictly increasing in its prime, so a tied event has at most one
prime for each fixed $j$.

Reuse the activation cutoff from
[FIB Proposition 420.2](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md#420-既有大间隙链的实际素层隔离与根位置的联合缺口):
every layer at a price below $3X$ has
$p^j<Q_X=3X\log(3X)/\log2$. In particular
$j\le d_X=\lfloor\log Q_X/\log2\rfloor$. For the complete tied jump,

$$
\mu_X:=\max_i h_i
\le\log Q_X\sum_{j=1}^{d_X}\frac1j
=O(L\log L)=O(L^2).
\tag{OCQ4}
$$

The existing full-clock estimate
$\log C_b=\psi(b)+O(\sqrt b[\log(2b)]^{5/2})$ and PNT give
$\log C_b=b+o(b)$ uniformly for $b\in[X,3X]$.
Together with (OCQ4), they put $B_0$ and every $B_i$ inside $J_X$
eventually. This uses the entire optimizer clock, not just (ASC2)'s
first-prime endpoints, and makes no substitution $A_p=b_p$.

For quadrature, directly reuse S. S. Dragomir, *The Ostrowski integral
inequality for mappings of bounded variation*, *Bulletin of the
Australian Mathematical Society* **60** (1999), 495–508,
[DOI 10.1017/S0004972700036662](https://doi.org/10.1017/S0004972700036662),
Corollary 7, equations (5.16)–(5.17), printed p. 507. Its arbitrary
partition is $(B_i)_{i=0}^k$, its sample in the $i$th cell is the
right endpoint $B_i$, and its mesh is $\mu_X$. The published error
bound is mesh times total variation; for absolutely continuous $f$,
that variation is $\int|f'|$. No generic quadrature proof is repeated.

For any nonnegative absolutely continuous $f$ on $J_X$, this supplier
and (OCQ3) give

$$
\begin{aligned}
\sum_{p\in\mathcal P_X}f(A_p)
&\le\frac1{L-\log2}\sum_{i=1}^k h_i f(B_i)\\
&\le\frac1{L-\log2}\left(
 \int_{B_0}^{B_k}f(A)\,dA+
 \mu_X\int_{B_0}^{B_k}|f'(A)|\,dA\right)\\
&\le\frac1{L-\log2}\left(
 \int_{J_X}f(A)\,dA+
 \mu_X\int_{J_X}|f'(A)|\,dA\right).
\end{aligned}
\tag{OCQ5}
$$

Both enlarged integrands are nonnegative. An empty selected sample
has left side zero; if there are no events, no partition is needed.
This estimate uses no prime-gap bound, sampling independence or
separate supremum payment for higher-layer mass: those layers supply
cells in the same partition.

### The complete moving coefficient pays the mesh error

The finite head in (OCQ1) has a fixed zero set at each $X$. Differentiating
the full (M1) integral with respect to its lower endpoint gives

$$
\partial_A F_A(\rho)
=-\frac{A^{\rho-2}(1+\log A)}{\rho\log^2A}.
\tag{OCQ6}
$$

Under the named ceiling (ASC1), directly reuse the complete
coefficient bound (GH2), the finite reciprocal-square
mass $\mathcal C_\zeta$ in (GE1), and the classical zero count
$\sum_{|\gamma|\le H}m_\rho/|\rho|=O(\log^2(2H))$. They give,
uniformly on $J_X$,

$$
|V_X(A)|=O(X^{3/8}),\qquad
|V_X'(A)|=O(X^{-5/8}L^2).
\tag{OCQ7}
$$

The full elementary response remains in this differentiation.
Its exact formula after (G9) gives
$r_A=O(A^{-1/2})$ and $r_A'=O(A^{-3/2})$, including the
trivial-zero integral. These contributions fit (OCQ7).
The positive-part square is $C^1$, including at $V_X=1/2$, with
$f_X'=2(V_X-1/2)_+V_X'$. Thus

$$
\int_{J_X}|f_X'(A)|\,dA=O(X^{3/4}L^2).
\tag{OCQ8}
$$

Substituting into (OCQ5) gives the own-clock sampling interface

$$
\boxed{\sum_{p\in\mathcal P_X}(V_p(H)-1/2)_+^2
\le\frac1{L-\log2}\int_{J_X}(V_X(A)-1/2)_+^2\,dA
 +O(X^{3/4}L^3).}
\tag{OCQ9}
$$

The coarse error is sufficient: relative to (ASC6)'s unchanged
$Q(X)$, its quotient is
$O(L^5e^{-L^{1/4}/2})\to0$. No refinement of the generic quadrature
theorem or new tail calculation is needed for this rate.

### The original fixed-exponent consumer and its remaining signed input

The proposed sufficient analytic input is still

$$
\int_{J_X}(V_X(A)-1/2)_+^2\,dA=o(LQ(X)).
\tag{OCQ10}
$$

This input is required along all sufficiently large scales carrying
the original source; a bound only on an unrelated subsequence does
not supply that quantifier. It is not established by (OCQ7), the zero ceiling, finite zero
verification, PNT or quadrature. Indeed, the unsigned bound (OCQ7)
only gives $O(X^{7/4})$ for this integral, which does not pay
(OCQ10). This route still lacks a sufficient directed estimate of the same
actual zero response; no independent phase or modified arithmetic source is
introduced.

If (OCQ10) were supplied, (OCQ9) and the already paid head-tail
norm transfer (ASC7) would give

$$
\sum_{p\in\mathcal P_X}(U_p-1/2)_+^2=o(Q(X)).
\tag{OCQ11}
$$

To identify its actual-source consumer, keep the original particular
fixed $0<\eta<1/2$ and power surplus supplied by the
[Caveney persistence application](../Arith/caveney2012sacaga.md#a-wider-actual-price-interval-for-the-same-supplied-power-excess),
where that exponent is denoted $\eta'$. Reuse the actual first-prime
count (R6) in the
[Stadlmann interface](../Analytic/stadlmann2022meansquaregaps.md#the-existing-uniform-prime-count-gives-a-stronger-source-specific-count).
On every scale carrying the same selected source, there are

$$
\gg\frac{X^{1-\eta/2}e^{L^{1/4}/2}}{L}
\tag{OCQ12}
$$

samples in $\mathcal P_X$ whose same actual $N_p=C_{b_p}$ satisfies
$\log G(N_p)-\gamma>\delta X^{-\eta}$, for the fixed positive
$\delta$ in that persistence application. The original exponent is
not decreased or reselected.

The argument does not transfer the original selected integer's
event-free, own-price, zero-defect properties to these post-event
integers. Instead consume
the already preserved unrestricted integer identity

$$
\Delta(n)=I_\psi(\log n)+R(\log n)+d_n,
\qquad d_n\ge0,
\qquad \Delta(n)=\gamma-\log G(n).
\tag{OCQ13}
$$

At $n=N_p$, its own clock and the unrestricted sufficiently large
reserve $R(A_p)>0$ supplied in (GAI3)–(GAI4) give

$$
U_p=T(A_p)\bigl(\log G(N_p)-\gamma+R(A_p)+d_{N_p}\bigr)
\ge T(A_p)\bigl(\log G(N_p)-\gamma\bigr).
\tag{OCQ14}
$$

Keep $d_{N_p}$; it is not set to zero. By (ASC2), each sample in
(OCQ12) has $U_p\gg X^{1/2-\eta}L\to\infty$ and hence $U_p\ge1$
eventually. Each contributes at least $1/4$ to (OCQ11). The ratio of
the lower count (OCQ12) to $Q(X)$ is
$\gg X^{1/4-\eta/2}L\to\infty$, contradicting (OCQ11) on the
same unbounded source scales.

Thus the displayed implication retains the original fixed-exponent
source and all post-event layers. It does not obtain (OCQ10), the
original one-sided $I_\psi$ estimate or RH. Standard quadrature and
the existing persistence count supply interfaces, not the missing
continuous signed-head bound. No new generic theorem, repeated
prime-count proof, parameter optimization or numerical replay is
claimed as mathematical progress.


## Project application: actual monotone layers at a shorter successor

This is a **repo-derived ordinary derivation**, not a compiled result. Its
substantive additional estimate is the whole weighted actual second-layer
increment and its one-sided combination below (candidate M6–M7, labelled
MS6–MS7 here to distinguish the earlier Mellin formulas). The unrestricted
pressure, packet identity, first-cutoff location and second-cutoff scale are
reused. The bounded source comparison does not certify literature priority.
The prior independent ordinary audit used the same model family; it is
design evidence, not a same-round peer review, diverse-model consensus,
Pro review, official acceptance or Lean/kernel evidence.

The original project sources are pinned at
`7f52221f2e23da81475058d5b5b6620e68709401`: this note's G1–G9 and PH
pressure section; [FIB §§85, 87, 98, 111, 247.4 and 249](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md);
and [ZE/5040's unrestricted/restricted pressure Theorem 3.2, own-price
Theorem 6.1 and equation (19), and actual-cutoff Definition 7.1/Theorem 8.1](../../docs/develop/theory/ZECKENDORF_EULER_5040.md).
The [Mantovanelli workload note](../Analytic/mantovanelli2026primeworkload.md)
identifies the primary Zenodo 22014299, version 1.0.0, manuscript SHA-256
`8208445c84c6cafc971a6f2a0637b06715a783f680de80d2ed3bb4a3be503d65`:
§4 `thm:direct-bridge`, Theorem 5.2 `thm:packet-identity`, and
Proposition 7.6 `prop:moment-workload` are existing inputs. Its packet
theorem has two regular selfmatching endpoints; the arbitrary endpoint
used here requires the retained concavity correction.

### Same actual state, finite support and endpoint correction

For \(x>1\), put

\[
f(x)=\log\log x,\qquad \lambda(x)=\frac1{x\log x},\qquad
w(x)=-\lambda'(x)=\frac{\log x+1}{x^2(\log x)^2}>0.
\]

For primes \(p\) and integers \(k\ge1\), define

\[
\beta_{p,k}=\log\left(1+\frac1{p+\cdots+p^k}\right),\quad
r_{p,k}=\frac{\beta_{p,k}}{\log p},\quad
a_p(x)=\#\{k\ge1:r_{p,k}>\lambda(x)\},
\]

\[
N_x=\prod_p p^{a_p(x)},\qquad
K_k(x)=\sum_{p:r_{p,k}>\lambda(x)}\log p,\qquad
K(x)=\sum_{k\ge1}K_k(x)=\log N_x.
\]

Every equality layer is excluded. For \(1<a\le b\), the common support
including possible ties is

\[
L_b=\{(p,k):r_{p,k}\ge\lambda(b)\}.
\]

Since \(0<r_{p,k}<1/(p^k\log p)\), membership implies

\[
p^k\log p<b\log b,\qquad p<b,\qquad 2^k\log2<b\log b.
\]

Thus \(L_b\) is finite. The decreasing price makes all actual layer sets
increase: \(K_k\) and \(K\) are finite step functions on \([a,b]\), and

\[
N_a\mid N_b,\qquad
\frac{N_b}{N_a}=\prod_p p^{a_p(b)-a_p(a)}\in\mathbb N.
\]

Finite sum/integral interchange holds on the whole interval with this
common support. Simultaneous events retain each layer's full \(\log p\)
weight; activation positions are the actual ones, not reference prime
powers.

Write \(W(n)=\log(\sigma(n)/n)\), \(G(n)=(\sigma(n)/n)/(\log\log n)\),
so \(\log G(n)=W(n)-f(\log n)\) for \(n>e\). Reuse the unrestricted
finite positive-part pressure

\[
S(\lambda)=\max_{n\ge1}(W(n)-\lambda\log n),\qquad
D(x)=\gamma+f(x)-\lambda(x)x-S(\lambda(x)).
\]

On \([a,b]\), reuse the exact finite expression

\[
S(\lambda(x))=\sum_{(p,k)\in L_b}\log p\,(r_{p,k}-\lambda(x))_+.
\]

It is absolutely continuous and gives \(D'(x)=(x-K(x))w(x)\) off the
finitely many events.
At the strict optimizer, with \(Y=K(x)>1\),

\[
\log G(N_x)=\gamma-D(x)+C_x(Y),\qquad
C_x(Y)=f(x)+\lambda(x)(Y-x)-f(Y)\ge0.
\]

Fix an actual **strict stable selfmatch** \(A>2\), meaning that \(A\) is
event-free and \(K(A)=A\), and set

\[
B=A+H,\qquad H>0,\qquad X=K(B)\ge A.
\]

Concavity gives \(C_B(X)\ge0\), with equality exactly when \(X=B\).
Integrating the existing pressure derivative yields

\[
\log\frac{G(N_B)}{G(N_A)}
=\int_A^B[K(t)-t]w(t)\,dt+C_B(X). \tag{MS0}
\]

This holds even if \(B\) is an event. If all ties at \(B\) were included,
write \(J_B=\sum_{r_{p,k}=\lambda(B)}\log p\) and \(X^+=X+J_B\).
Their reward is exactly \(\lambda(B)J_B\), giving the same integral with

\[
\log G(N_B^+)-\log G(N_B)=C_B(X^+)-C_B(X).
\]

Below the endpoint is consistently the strict \(N_B\). Neither \(X=B\)
nor zero own-price defect at the different clock \(X\) is assumed.

For any real \(A>2,H>0\), put \(\rho_A(u)=w(A+u)/w(A)\), and define

\[
\begin{aligned}
T_\theta(A,H)&=\int_0^H[\theta(A+u)-\theta(A)-u]\rho_A(u)\,du,\\
U_2(A,H)&=\int_0^H[K_2(A+u)-K_2(A)]\rho_A(u)\,du,\\
U_{\ge3}(A,H)&=\int_0^H\sum_{k\ge3}[K_k(A+u)-K_k(A)]\rho_A(u)\,du,\\
E_1(A,H)&=\int_0^H[K_1(A+u)-K_1(A)-\theta(A+u)+\theta(A)]\rho_A(u)\,du.
\end{aligned}
\]

Here \(\theta(t)=\sum_{p\le t}\log p\) uses the weak prime endpoint.
Subtracting the complete initial state \(K(A)=A\) gives the exact identity

\[
\log\frac{G(N_B)}{G(N_A)}
=w(A)[T_\theta+U_2+U_{\ge3}+E_1]+C_B(X). \tag{MS1}
\]

The literal finite \(U_{\ge3}\ge0\) follows pointwise from actual layer
monotonicity. It remains in every comparison.

The existing first cutoff solves

\[
\frac{\log(1+1/q_1(x))}{\log q_1(x)}=\lambda(x),\qquad x-1<q_1(x)<x
\quad(x>2).
\]

The inequalities follow from \(\log(1+t)<t\) and

\[
\log(1+1/(x-1))>1/x,\qquad \log(x-1)<\log x.
\]

Consequently the exact first-layer endpoint correction is

\[
\delta_1(x)=\theta(x)-K_1(x)
=\sum_{q_1(x)\le p\le x}\log p,\qquad 0\le\delta_1(x)\le\log x.
\]

The closed interval has length less than one and contains at most one
integer. A prime at either \(q_1(x)\) or \(x\) is included in this
correction. Direct differentiation gives

\[
\frac{w'(x)}{w(x)}=\frac1x\left[-2-\frac2{\log x}+\frac1{\log x+1}\right]<0,
\qquad 0<\rho_A(u)\le1.
\]

The \(E_1\) integrand is \(\delta_1(A)-\delta_1(A+u)\); hence

\[
-H\log B\le E_1(A,H)\le H\log A. \tag{MS2}
\]

Its lower loss is paid; its sign is not assumed favorable.

### Actual second cutoff and the uniform prime input

Let \(q=q_2(x)>1\) be the unique solution

\[
r_2(q)=\frac{\ell(q)}{\log q}=\lambda(x),\qquad
\ell(q)=\log\left(1+\frac1{q^2+q}\right).
\]

The smooth \(r_2\) decreases strictly from infinity to zero. Exact
differentiation and ordinary expansions give

\[
\ell'(q)=-\frac{2q+1}{(q^2+q)(q^2+q+1)},\quad
\ell(q)=q^{-2}-q^{-3}+O(q^{-4}),\quad
\ell'(q)=-2q^{-3}+3q^{-4}+O(q^{-5}).
\]

Set \(a(q)=q^2\ell(q)-1=-q^{-1}+O(q^{-2})\) and

\[
b(q)=-q^3\ell'(q)-2=-3q^{-1}+O(q^{-2}),\qquad
L=\log x,\quad l=\log q.
\]

The exact implicit equation and derivative are

\[
q^2l=(1+a(q))xL,\qquad
r_2'(q)=-\frac{q^{-3}}l\left[2+b(q)+\frac{1+a(q)}l\right],
\]

\[
q_2'(x)=\frac qx\,
\frac{(1+a(q))(1+1/L)}{2+b(q)+(1+a(q))/l}.
\]

For sufficiently large \(x\), comparison at \(\sqrt x\) and \(2\sqrt x\)
first bounds \(q\) between them. Thus \(l=L/2+O(1)\), and substitution
into these exact formulas proves

\[
q_2(x)=\sqrt{2x}[1+O(1/\log x)],\qquad
q_2'(x)=\frac1{\sqrt{2x}}[1+O(1/\log x+1/q_2(x))]. \tag{MS3}
\]

The \(1/q_2(x)\) term is smaller than \(1/\log x\). This derivative
comes from the smooth actual equation, not differentiation of a
pointwise prime-count asymptotic or an \(O(1)\) cutoff error. With common
constants for large \(A\), \(0<H\le A/2\), \(0\le u\le H\), integration
of the derivative gives

\[
v(u):=q_2(A+u)-q_2(A)
=\frac u{\sqrt{2A}}
+O\left(\frac u{\sqrt A\log A}+\frac{uH}{A^{3/2}}\right). \tag{MS4}
\]

Use **Corollary 1.3**, not the almost-all Corollary 1.4, of
[Guth–Maynard, arXiv:2405.20552v2](https://arxiv.org/html/2405.20552v2)
and its §13.2 proof; the [existing GM note](../Analytic/guthmaynard2024largevalues.md)
records this primary input. For each fixed \(\epsilon>0\) with a
nonempty range there exist constants \(C_\epsilon,Y_\epsilon>0\) such
that for **every real** \(y\ge Y_\epsilon\) and every real length

\[
y^{17/30+\epsilon}\le v\le y^{99/100},\qquad
\left|\pi(y+v)-\pi(y)-\frac v{\log y}\right|
\le C_\epsilon v e^{-(\log y)^{1/4}}.
\]

No numerical \(Y_\epsilon\) is supplied. Fix

\[
\epsilon=1/60,\quad H=A^{4/5},\quad y=q_2(A),\quad
V=v(H),\quad h_0=(2\sqrt A)^{7/12}=2^{7/12}A^{7/24}.
\]

Eventually \(y\sim\sqrt{2A}\le2\sqrt A\),

\[
y^{7/12}\le h_0\le V\sim A^{3/10}/\sqrt2,
\qquad h_0,V\le y^{99/100},\qquad y\ge Y_{1/60}.
\]

Indeed \(3/10-7/24=1/120>0\) and \(3/10<99/200\). All these
requirements are paid by one common eventual, unquantified threshold.
For \(h_0\le v\le V\), write \(n(v)=\pi(y+v)-\pi(y)\). Then

\[
0\le\theta(y+v)-\theta(y)-(\log y)n(v)
\le\log(1+v/y)n(v),\qquad n(v)\le2v/\log y
\]

eventually, uniformly. Thus multiplication of the **absolute \(\pi\)
error by \(\log y\)** gives

\[
\theta(y+v)-\theta(y)
=v+O\left(v\log y\,e^{-(\log y)^{1/4}}+\frac{v^2}{y\log y}\right).
\]

For fixed constants \(C,c>0\), use

\[
\eta_A=C\left(\log A\,e^{-(c\log A)^{1/4}}+H/A\right)\longrightarrow0,
\]

since \(V/y=O(H/A)\) and \(\log y\asymp\log A\). For \(0\le v<h_0\),
apply GM only at the enclosing length \(h_0\), then monotonicity:

\[
0\le\theta(y+v)-\theta(y)\le\theta(y+h_0)-\theta(y)\le2h_0.
\]

It follows, uniformly over **the whole** \(0\le v\le V\), that

\[
\theta(y+v)-\theta(y)=v+O(\eta_Av+h_0). \tag{MS5}
\]

GM has not been extended below its lower length. To retain both strict
second-cutoff atoms, let \(e(z)=\log z\) when \(z\) is an integer prime,
and \(e(z)=0\) otherwise. The exact formula is

\[
K_2(A+u)-K_2(A)=\theta(y+v(u))-\theta(y)+e(y)-e(y+v(u)).
\]

The initial atom has a plus sign and the final atom a minus sign. Their
difference is \(O(\log A)\) uniformly, including events at \(u=0,H\).
At a stable initial source \(e(y)=0\); the supplier does not need this.

### Whole weighted increment and retained higher layers

The exact logarithmic derivative of \(w\) gives

\[
\rho_A(u)=1+O(H/A)\quad(0\le u\le H\le A/2).
\]

Combining MS4–MS5 and the two atoms, with \(v(u)\le C u/\sqrt A\),
gives throughout \([0,H]\)

\[
K_2(A+u)-K_2(A)=\frac u{\sqrt{2A}}
+O\left(\frac u{\sqrt A\log A}+\frac{uH}{A^{3/2}}
+\eta_A\frac u{\sqrt A}+h_0+\log A\right).
\]

Integrating the entire interval, including the initial short lengths,
and paying the weight variation yields

\[
U_2(A,H)=\frac{\sqrt2}{4}\frac{H^2}{\sqrt A}
+O\left(\frac{H^2}{\sqrt A\log A}+\frac{H^3}{A^{3/2}}
+\eta_A\frac{H^2}{\sqrt A}+Hh_0+H\log A\right). \tag{MS6}
\]

In particular, put \(S_A=H^2/\sqrt A=A^{11/10}\). There exist constants
\(A_0,C,c>0\) such that for **every real \(A\ge A_0\)**, with \(H=A^{4/5}\),

\[
\left|\frac{U_2(A,H)}{S_A}-\frac{\sqrt2}{4}\right|
\le C\left(\frac1{\log A}+A^{-1/5}
+\log A\,e^{-(c\log A)^{1/4}}
+A^{-1/120}+A^{-3/10}\log A\right)=:\mathcal E(A).
\]

The constants depend on the fixed GM input and the ordinary calculus
bounds, not on \(A\) or its selfmatching status; none is given a numerical
value here. The short-range cost is exactly

\[
\frac{h_0\sqrt A}{H}=2^{7/12}A^{-1/120},\qquad
\frac{\sqrt A\log A}{H}=A^{-3/10}\log A\longrightarrow0.
\]

The first-layer loss MS2 is also paid by the latter scale. After increasing
\(C\), set \(\varepsilon_*(A)=\mathcal E(A)\ge0\), tending to zero.
The same bound gives, for every such real \(A\),

\[
U_2+E_1\ge(\sqrt2/4-\varepsilon_*(A))S_A,
\]

\[
U_2+U_{\ge3}+E_1
\ge(\sqrt2/4-\varepsilon_*(A))S_A+U_{\ge3}. \tag{MS7}
\]

Equivalently, for every \(\delta>0\) there exists \(A_\delta\) such that

\[
U_2(A,A^{4/5})+E_1(A,A^{4/5})\ge(\sqrt2/4-\delta)A^{11/10}
\quad\text{for every real }A\ge A_\delta.
\]

No actual higher layer is deleted. In contrast, integrating the old
coarse difference \(Q=K-\psi\) error

\[
O(A^{1/3}(\log A)^{7/3})
\]

would cost \(O(H A^{1/3}(\log A)^{7/3})\), or

\[
O(A^{1/30}(\log A)^{7/3})
\]

relative to \(S_A\). This need not vanish. MS7 keeps the monotone actual
higher layers instead; it does not assert a shorter-interval asymptotic
for the old signed \(Q\) difference.

For each fixed \(47/60<\alpha<199/200\), the same proof works with

\[
H=A^\alpha,\qquad 0<\epsilon<2\alpha-47/30,\qquad
h_{0,\epsilon}=(2\sqrt A)^{17/30+\epsilon}.
\]

The short-range relative exponent is \(47/60+\epsilon/2-\alpha<0\),
and the upper-range ratio is \(V/y^{99/100}=O(A^{\alpha-199/200})\to0\).
This choice also ensures \(17/30+\epsilon<99/100\). All other costs
vanish; constants and thresholds depend on the fixed \(\alpha,\epsilon\).
These are sufficient exponents, with no optimality or uniform endpoint
claim. The displayed \(4/5,1/60\) choice lies strictly inside this range.

### Actual integer consumer and the unpaid prime sign

Return to \(H=A^{4/5}\), \(B=A+H\), \(X=K(B)\). At a strict stable
selfmatch \(A\ge A_0\), suppose the same \(N_A\)
satisfies GA2 against all its multiples; in particular this holds if
\(N_A>5040\) is a global maximizer of \(G\) over integers greater than \(5040\).
Since \(N_A\mid N_B\), MS1 and MS7 imply the necessary condition

\[
T_\theta(A,H)\le-(\sqrt2/4-\varepsilon_*(A))S_A
-U_{\ge3}(A,H)-\frac{C_B(X)}{w(A)}. \tag{MS8}
\]

The exact endpoint-preserving finite prime sum is

\[
w(A)T_\theta(A,H)
=\sum_{A<p\le B}\log p\,[\lambda(p)-\lambda(B)]
-[f(B)-f(A)-H\lambda(B)]. \tag{MS9}
\]

Indeed integrate the finite indicators \(\mathbf1_{p\le t}\) against

\[
w(t),\qquad \int_p^B w=\lambda(p)-\lambda(B),\qquad
\int_A^B(t-A)w(t)\,dt=f(B)-f(A)-H\lambda(B).
\]

A prime at \(A\) is excluded; one at \(B\) has zero weight. This is the
original same-state identity, not a new standalone prime theorem.

For every fixed real \(\kappa<\sqrt2/4\), there exists a common
\(A_\kappa\ge A_0\) such that \(\varepsilon_*(A)<(\sqrt2/4-\kappa)/2\) for all
\(A\ge A_\kappa\).

At any actual strict stable selfmatch above that start, the **unproved**
condition

\[
T_\theta(A,A^{4/5})\ge-\kappa S_A \tag{MSP}
\]

would give the actual strict improvement

\[
\log\frac{G(N_B)}{G(N_A)}
\ge w(A)[(\sqrt2/4-\kappa-\varepsilon_*(A))S_A+U_{\ge3}]
+C_B(X)>0.
\]

Independently, MS6 implies \(U_2>0\) eventually, so at least one new
actual second layer is present before \(B\); thus \(N_B>N_A\). The
successor is the defined integer multiple, not an unrelated scalar witness.

MSP (candidate MP) is unpaid. GM at the \(A\)-centered first-layer scale
only permits a relative error of order \(\eta_AH^2\); the required signed
loss is of order \(H^2/\sqrt A\). The factor tending to zero in GM does
not pay the missing \(A^{-1/2}\). A general-center average or rough-shift
correlation does not establish MSP at these selected centers.

The conditional selected-source statement retains the CNS and
Mantovanelli premises in the existing notes: proper GA1/GA2 and the
direct prime-local bridge give the **same** stable selfmatching integer.
For that source one still needs MSP and \(A\ge A_\kappa\). The unbounded
stable-root chain of FIB §111 is not an unbounded family of global Robin
maxima; the separate unbounded GA2 family has no automatic stable-selfmatch
premise. No unbounded covered source family is supplied here. The
historical \(7.2\cdot10^{46}\) conclusion above remains only its existing,
separately sourced conditional context; it pays neither \(Y_{1/60}\)
nor \(A_0,A_\delta,A_\kappa\). No new finite interval, least-counterexample
bound, RH proof or new unconditional formal supplier follows.

### Reuse and formalization boundary

At the original project pin, reuse
`GoldenResourceOptimalLayerCount.positive_part_sum_finite_support`,
`positive_layers_eq_count_interval`, `optimal_layer_count_spec`,
`GoldenResourceSupremum.golden_resource_supremum_eq_positive_part_sum`,
the actual sigma objective factorization and equality-layer neutrality.
The searched D5/S3/Arith/Robin public and private declarations supply
prefix, curvature and moment facts, but not the weighted short actual
second-layer estimate MS6–MS7. This is a bounded search conclusion.

Mathlib is pinned at `db584cd6d46c92f209a44c0f1c829460d327499d`:
`Chebyshev.theta`, `theta_mono`, `theta_eq_sum_primesLE`, finite sums,
sigma prime-power/multiplicativity, interval FTC, asymptotics and implicit
function APIs are reusable. The bounded pinned NumberTheory search did not find a formal GM supplier.
OpenAI/math at `adc7f1241b42e322a6451854ab7e4b4c146bf78a`,
`preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/qualitative/analytic-transfer.tex`,
has rough-multiplier supremum/fourth-moment and averaged correlation
statements with different variables and quantifiers. They are not
premises of this derivation and do not prove MSP.

MS6–MS7 remain ordinary, uncompiled estimates using the cited GM
analytic input. Substantive formal adoption must connect the actual
finite layer state, implicit cutoff derivative, endpoint atoms and whole
weighted integration to MS1 and MS9, and discharge GM or explicitly
retain its short-interval hypothesis. A scalar wrapper assuming the
finished supplier would not implement the missing mathematics. No axiom,
wrapper Lean declaration, current required check or kernel acceptance is
produced here. MSP, the common start/source coverage, the analytic formal
input and the substantive formal implementation remain open.

## Project application: full signed shorter Q drift and preloaded GA2 successors

This is a complete **ordinary mathematical derivation relative to the
published Guth–Maynard short-interval input**. Its additional analytic
content is the integrated full signed difference of actual and reference
layers at the fixed length \(H=A^{4/5}\), including a bound uniform in
the growing layer index. It then applies the already audited finite lcm
accounting to the same actual GA2 integer. No selfmatching hypothesis is
needed for that application.

The preceding MS0–MS9/MSP section is reused at the immutable project
commit `963847e45dc06ddb633295b84b2bd36d4c231eae`, NC file blob
`14f2f364318cf8f02e8b58d50ab9f61802f4764e`. In particular, MS3–MS6
supply the smooth actual second-cutoff calculation and its whole weighted
increment; MS0–MS2 and MS9 retain the actual integer, endpoint convention
and signed first-layer accounting. The original
[FIB §§85, 87, 98 and 111](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md),
[ZE/5040 actual layers and own-price defect](../../docs/develop/theory/ZECKENDORF_EULER_5040.md),
and [Mantovanelli workload and proper prime-local bridge](../Analytic/mantovanelli2026primeworkload.md)
remain the underlying project interfaces.

The declared completed design inputs are
`actual-higher-layer-gm-shorter-Q-candidate.md`, SHA-256
`5a967ecdb296bf5c7c64413cf9c00ddc0f7ed3868c69a7ef8375386eef39ac6f`,
and its complete ordinary proof `audit-proof.md`, SHA-256
`9f18c0fe96eafb4fe61aa2da8b6370055912c961833fe5248ce4c191aec416a3`;
and `ga2-preloaded-layer-successor-candidate.md`, SHA-256
`f99946147a279237a5515659ce73334a3ccdadd7dab1be0297d8a2806314cdc5`,
with `ordinary-audit.md`, SHA-256
`307be4ca1430efc5843323b2189fcff07ad2f3ee669db59ed1f3faa0c81c4a41`.
Their preserved results and collection receipts report ordinary approval
within those stated scopes. Those prior audits are design evidence here,
not independent current validation of this source draft. No complete
independent audit of the primary GM theorem, new compilation, Lean/kernel
verification, official acceptance or priority claim is made.

### Actual and reference inventories on one common finite support

All logarithms are natural. For real \(x>1\), set

\[
f(x)=\log\log x,\qquad
\lambda(x)=f'(x)=\frac1{x\log x},\qquad
w(x)=-\lambda'(x)=\frac{\log x+1}{x^2(\log x)^2}>0.
\]

For \(q>1\) and an integer \(k\ge1\), put

\[
S_k(q)=\sum_{j=1}^k q^j,\qquad
\ell_k(q)=\log(1+1/S_k(q)),\qquad
r_k(q)=\frac{\ell_k(q)}{\log q}.
\]

For a prime \(p\), write \(r_{p,k}=r_k(p)\) and
\(h_p=\log p\). The existing Euler stack identity is

\[
\frac{\sum_{j=0}^k p^{-j}}{\sum_{j=0}^{k-1}p^{-j}}
=1+\frac1{p+\cdots+p^k},\qquad
W(n):=\log\frac{\sigma(n)}n
=\sum_p\sum_{k=1}^{v_p(n)}r_{p,k}h_p.
\]

Each \(r_k\) is smooth and strictly decreasing from infinity to zero:
\(\ell_k>0\) decreases strictly, \(\log q>0\) increases strictly,
and their endpoint limits give the stated range. Thus there is a unique
smooth increasing \(q_k(x)>1\) with
\(r_k(q_k(x))=\lambda(x)\). Define the **strict actual** inventory by

\[
K_k(x)=\sum_{p<q_k(x)}\log p
=\sum_{r_{p,k}>\lambda(x)}\log p,\qquad
N_x=\prod_p p^{\#\{k:r_{p,k}>\lambda(x)\}},\qquad
K(x)=\sum_{k\ge1}K_k(x)=\log N_x.
\]

The reference convention is weak:

\[
\theta(y)=\sum_{p\le y}\log p,\qquad
\psi(x)=\sum_{p^k\le x}\log p
=\sum_{k\ge1}\theta(x^{1/k}),\qquad Q(x)=K(x)-\psi(x).
\]

This \(Q\) is specifically the actual-minus-reference log inventory;
it is not any other quantity called \(Q\) earlier in this source.
All prime-power pairs are counted, with their individual \(\log p\)
weights.

The exact marginal bound

\[
0<r_{p,k}<\frac1{p^k\log p}
\]

shows that every possibly active or tied actual layer on \([A,B]\)
lies in the finite set
\(L_B=\{(p,k):r_{p,k}\ge\lambda(B)\}\), since membership implies
\(p^k\log p<B\log B\) and \(p<B\). The reference support
\(\{(p,k):p^k\le B\}\) is also finite. These two fixed sets give
common support for every \(x\in[A,B]\), so all subsequent sum/integral
interchanges are finite. Equal-price actual layers are excluded from
\(N_x\). Different primes may activate simultaneously; every layer of
such an event is retained separately in the accounting.

### Exact derivative control uniform in the growing layer index

The audited candidate's H1–H5 are written QH1–QH5 here to avoid the
earlier H1–H7 labels in this file. These inequalities hold uniformly
for **every** integer \(k\ge1\), rather than for each fixed \(k\)
with unspecified dependent constants.

Writing \(z=1/S_k(q)\), exact differentiation gives

\[
\ell_k'(q)=-\frac{S_k'(q)}{S_k(q)(S_k(q)+1)},\qquad
-\frac{q\ell_k'(q)}{\ell_k(q)}
=\frac{qS_k'(q)}{S_k(q)}
\frac{z}{(1+z)\log(1+z)}. \tag{QH1}
\]

Let \(m=(k+1)/2\). Pair the terms \(j<m\) and \(k+1-j>m\)
in \(\sum_{j=1}^k(j-m)q^j\). Each pair contributes

\[
(m-j)(q^{k+1-j}-q^j)\ge0;
\]

the middle term, when present, is zero. Thus
\(qS_k'(q)/S_k(q)\ge(k+1)/2\). Also \(S_k(q)\ge k\),
so \(z\le1/k\), and \(\log(1+z)\le z\) gives

\[
\frac{z}{(1+z)\log(1+z)}\ge\frac1{1+z}\ge\frac{k}{k+1}.
\]

Consequently

\[
-\frac{qr_k'(q)}{r_k(q)}
=-\frac{q\ell_k'(q)}{\ell_k(q)}+\frac1{\log q}
\ge\frac k2. \tag{QH2}
\]

Implicit logarithmic differentiation uses
\(-\lambda'(x)/\lambda(x)=(1+1/\log x)/x\), and proves

\[
0<\frac{q_k'(x)}{q_k(x)}
\le\frac{2(1+1/\log x)}{kx}\le\frac4{kx}
\qquad(x\ge e). \tag{QH3}
\]

For \(A\ge e\), \(0\le u\le H\), \(H/A\le1/4\), integrate:

\[
0\le\log\frac{q_k(A+u)}{q_k(A)}
\le\frac4k\log(1+u/A)\le\frac{4u}{kA}\le1.
\]

Using \(e^t-1\le2t\) on \([0,1]\) therefore gives

\[
0\le q_k(A+u)-q_k(A)\le\frac{8u\,q_k(A)}{kA}. \tag{QH4}
\]

At the cutoff, \(\log(1+1/S_k)<1/S_k\le q^{-k}\), hence
\(q_k(A)^k\log q_k(A)<A\log A\). In particular, **provided
\(q_k(A)\ge2\)**,

\[
q_k(A)<R_A^{1/k},\qquad R_A=\frac{A\log A}{\log2}. \tag{QH5}
\]

No large-\(q\) expansion uniform in growing \(k\) has been assumed.
A nonempty actual layer at \(B\), or even a tie at \(B\), requires
\(2^k<R_B\); a nonempty reference layer requires \(2^k\le B\).
For sufficiently large \(A\) and \(B\le2A\), both families lie in

\[
1\le k\le D_A:=\left\lceil\frac{\log R_B}{\log2}\right\rceil
\le7\log A.
\]

This is one common \(O(\log A)\) index support, including layers
empty at \(A\) but active before \(B\). The actual layer with
\(q_k(B)=2\) is empty under the strict convention and causes no
omission. The same bounds cover all equality events in \(L_B\).

### One GM threshold, length enclosure and the logarithmic weight

Use the primary **uniform Corollary 1.3** of
[Guth–Maynard, arXiv:2405.20552v2](https://arxiv.org/html/2405.20552v2),
as recorded in the [project GM source](../Analytic/guthmaynard2024largevalues.md).
Its entire primary theorem proof is not independently audited here.
Fix, once and for all,

\[
\epsilon_{\rm GM}=1/60,\qquad
\beta=17/30+\epsilon_{\rm GM}=7/12.
\]

The published input gives constants \(C_{\rm GM},Y_0>0\) such that
for **every real** \(y\ge Y_0\) and every real length
\(y^\beta\le v\le y^{99/100}\),

\[
\left|\pi(y+v)-\pi(y)-\frac v{\log y}\right|
\le C_{\rm GM}v e^{-(\log y)^{1/4}}. \tag{QGM}
\]

Increase this single unknown start to \(Y\ge e\), so that
\(C_{\rm GM}\log y\,e^{-(\log y)^{1/4}}\le1\) for every
\(y\ge Y\). Neither \(Y_0\) nor \(Y\) is assigned a numerical
value. For a permitted length, let \(P=\pi(y+v)-\pi(y)\). Then
\(P\le2v/\log y\), and

\[
0\le\theta(y+v)-\theta(y)-(\log y)P
\le\log(1+v/y)P\le\frac{2v^2}{y\log y}.
\]

Thus the required two-sided conversion is

\[
\theta(y+v)-\theta(y)
=v+O\left(v\log y\,e^{-(\log y)^{1/4}}
+\frac{v^2}{y\log y}\right). \tag{QTC}
\]

The factor \(\log y\) multiplying the absolute \(\pi\) error
is retained. Since \(v\le y^{99/100}\le y\), the same argument
also gives \(\theta(y+v)-\theta(y)\le4v\). If
\(0\le v<y^\beta\), use monotonicity and apply GM only to the
enclosing length \(y^\beta\), which lies inside its allowed range.
Consequently, with this same \(Y\),

\[
0\le\theta(y+v)-\theta(y)\le4(v+y^\beta)
\quad(y\ge Y,\ 0\le v\le y^{99/100}). \tag{QH6}
\]

This enclosure does not extend GM below its minimum length. Small
cutoffs \(y<Y\) will instead use the fixed finite bound
\(\theta(2Y)\); they do not acquire a layer-dependent GM start.

### All higher actual and reference increments, including endpoint atoms

From now on fix exactly

\[
H=A^{4/5},\qquad B=A+H,\qquad
\rho_A(u)=\frac{w(A+u)}{w(A)},\qquad
S_A=\frac{H^2}{\sqrt A}=A^{11/10}.
\]

For \(k\ge3\), \(y=q_k(A)\ge Y\), and
\(v=q_k(A+u)-q_k(A)\), QH4–QH5 give, uniformly in \(k,u\),

\[
v\le\frac{8Hy}{kA},\qquad
\frac v{y^{99/100}}
\le\frac83 A^{-1/5}R_A^{1/300}\longrightarrow0. \tag{QH7}
\]

The last power is \(A^{-59/300}\) times a fixed logarithmic
factor. Thus one common eventual \(A\)-threshold verifies the GM
**maximum** length for every such growing-index cutoff at once.

Let \(a(z)=\log z\) if \(z\) itself is an integer prime, and zero
otherwise. The exact strict-to-weak conversion, valid also at events, is

\[
K_k(A+u)-K_k(A)
=\theta(y+v)-\theta(y)+a(y)-a(y+v).
\]

The initial strict atom has a plus sign; the final one has a minus sign.
At \(u=0\) they cancel. Because \(\log y=O(y^\beta)\), QH6
and monotonicity of the actual cutoff give

\[
0\le K_k(A+u)-K_k(A)\le C(v+y^\beta).
\]

If \(q_k(A)<Y\), QH4 instead gives \(q_k(B)\le2Y\) once
\(A\) exceeds one common threshold. Its increment is then at most
\(\theta(2Y)\), even when \(q_k(A)<2\) and the initial layer is
empty. Simultaneous activations do not change these per-layer bounds.

For the reference cutoff \(y=A^{1/k}\), exact differentiation gives
\(y'(x)/y(x)=1/(kx)\). It satisfies QH4 with a smaller constant
and \(y\le R_A^{1/k}\). Apply exactly the same large-/small-cutoff
split, the same upper-length check and the same GM \(Y\). Its weak
increment already excludes the initial prime and includes the terminal
prime, and needs no strict-atom correction.

For a large higher cutoff, \(v\le C(H/A)R_A^{1/3}\) and
\(y^\beta\le R_A^{\beta/3}\). Sum both nonnegative inventories
over their common support \(3\le k\le D_A\), absorbing
\(\theta(2Y)\) into one constant. For every sufficiently large real
\(A\), simultaneously for every \(0\le u\le H\),

\[
\begin{aligned}
&\sum_{k\ge3}[K_k(A+u)-K_k(A)]\\
&\quad+\sum_{k\ge3}
 [\theta((A+u)^{1/k})-\theta(A^{1/k})]\\
&\le C\log A\left[\frac HA R_A^{1/3}+R_A^{\beta/3}+1\right].
\end{aligned} \tag{QH8}
\]

Both sums on the left are literally nonnegative. Their signed difference
is therefore bounded in absolute value by this same right side.

The exact derivative

\[
w'(x)=-x^{-3}\left(\frac2{\log x}
+\frac3{(\log x)^2}+\frac2{(\log x)^3}\right)<0
\]

gives \(0<\rho_A(u)\le1\). Integrating on the **entire** interval
with common finite support proves

\[
\begin{aligned}
&\left|\int_0^H\rho_A(u)\sum_{k\ge3}
 \bigl[K_k(A+u)-K_k(A)
 -\theta((A+u)^{1/k})+\theta(A^{1/k})\bigr]\,du\right|\\
&\le CH\log A
 \left[\frac HA R_A^{1/3}+R_A^{\beta/3}+1\right].
\end{aligned} \tag{QH9}
\]

After division by \(S_A\), the three errors are bounded by

\[
C\left[A^{-1/6}(\log A)^{4/3}
+A^{-19/180}(\log A)^{43/36}
+A^{-3/10}\log A\right]\longrightarrow0. \tag{QH10}
\]

For example, \(1/2-4/5+\beta/3=-19/180\) and
\(1+\beta/3=43/36\). This controls short **increments**, rather
than subtracting two old pointwise
\(O(A^{1/3}(\log A)^{7/3})\) errors. Integrating the latter would
give the nonvanishing relative allowance
\(O(A^{1/30}(\log A)^{7/3})\).

### Whole second-layer integration and the reference square subtraction

Reuse MS2's actual first-cutoff enclosure \(x-1<q_1(x)<x\).
It gives

\[
0\le d_1(x):=\theta(x)-K_1(x)\le\log x,
\]

including a prime at either endpoint of \([q_1(x),x]\). The
first-layer actual-minus-reference increment is
\(d_1(A)-d_1(A+u)\), so its absolute weighted integral is at most
\(H\log B\). Its normalized cost is
\(O(A^{-3/10}\log A)\), with no assumed favorable sign.

For the fixed actual second layer, MS3–MS4 derive from the **smooth
implicit equation**, not from differentiating an asymptotic remainder,

\[
q_2(x)=\sqrt{2x}\,[1+O(1/\log x)],\qquad
q_2'(x)=\frac1{\sqrt{2x}}[1+O(1/\log x)],
\]

\[
v_2(u):=q_2(A+u)-q_2(A)
=\frac{u}{\sqrt{2A}}
+O\left(\frac{u}{\sqrt A\log A}+\frac{uH}{A^{3/2}}\right).
\]

Here the fixed-layer calculation uses exactly
\(\ell_2'(q)=-(2q+1)/[(q^2+q)(q^2+q+1)]\) and
\(q^2\log q=x\log x[1+O(1/q)]\). Comparison at
\(\sqrt x\) and \(2\sqrt x\) first traps the cutoff, and implicit
differentiation then supplies the derivative. This fixed-layer expansion
is not substituted for QH1–QH5 at growing \(k\).

The reference square has the different exact derivative and increment

\[
(\sqrt x)'=\frac1{2\sqrt x},\qquad
v_{\rm sq}(u):=\sqrt{A+u}-\sqrt A
=\frac{u}{2\sqrt A}+O\left(\frac{uH}{A^{3/2}}\right).
\]

For both starts \(y=q_2(A)\) and \(y=\sqrt A\), use the same
\(Y\) as above and the common enclosing length

\[
h_0=(2\sqrt A)^\beta=2^{7/12}A^{7/24}.
\]

Eventually \(\sqrt A\le q_2(A)\le2\sqrt A\), both starts
exceed \(Y\), and

\[
y^\beta\le h_0\le y^{99/100},\qquad
0\le v_2(u),v_{\rm sq}(u)\le CA^{3/10}
\le y^{99/100}.
\]

Also \(h_0\le v_2(H),v_{\rm sq}(H)\) eventually, since
\(3/10-7/24=1/120>0\). The maximum-length comparison has
\(3/10<99/200\). Thus the enclosing interval itself respects both
GM length restrictions, for both actual and reference starts.

For \(v\ge h_0\), use QTC; for \(v<h_0\), use monotonicity
and GM at the permitted length \(h_0\). Uniformly across the whole
range of either increment this gives

\[
\theta(y+v)-\theta(y)=v+O(\eta_Av+h_0),\qquad
\eta_A=C\left[\log A\,e^{-(c\log A)^{1/4}}+H/A\right]\to0,
\]

where a fixed \(c=1/3\) is admissible after increasing the common
\(A\)-start. The \(\log A\) factor from QTC remains. For the
actual second layer add the exact atoms \(a(y)-a(y+v)\), with
absolute cost \(O(\log A)\). The reference square uses weak
endpoints directly. Events at \(u=0,H\), and simultaneous events
of other layers, require no exceptions.

The exact logarithmic derivative

\[
\frac{w'(x)}{w(x)}
=\frac1x\left[-2-\frac2{\log x}+\frac1{\log x+1}\right]
\]

has absolute value at most \(4/x\) for \(x\ge e\); hence
\(\rho_A(u)=1+O(H/A)\) uniformly. Integrate from \(0\) to \(H\),
paying the lower-length enclosure, atoms and weight variation:

\[
\begin{aligned}
U_2&:=\int_0^H\rho_A(u)[K_2(A+u)-K_2(A)]\,du\\
&=\frac{\sqrt2}{4}S_A
+O\left(\frac{H^2}{\sqrt A\log A}+\frac{H^3}{A^{3/2}}
+\eta_AS_A+Hh_0+H\log A\right).
\end{aligned} \tag{QH11}
\]

This is MS6, with the same fixed \(4/5,1/60\) parameters. In contrast,

\[
\begin{aligned}
U_{\rm sq}&:=\int_0^H\rho_A(u)
 [\theta(\sqrt{A+u})-\theta(\sqrt A)]\,du\\
&=\frac14S_A
+O\left(\frac{H^3}{A^{3/2}}+\eta_AS_A+Hh_0\right).
\end{aligned} \tag{QH12}
\]

The factors come from \(\int_0^Hu\,du=H^2/2\): the actual
derivative \(1/\sqrt{2A}\) yields \(\sqrt2/4\), whereas the
reference derivative \(1/(2\sqrt A)\) yields \(1/4\).
The enclosing and atom costs, paid before normalization, are

\[
\frac{Hh_0}{S_A}=2^{7/12}A^{-1/120},\qquad
\frac{H\log A}{S_A}=A^{-3/10}\log A.
\]

### Precise full signed Q statement and quantified error

Define the complete signed drift

\[
S_Q(A,H)=\int_0^H[Q(A+u)-Q(A)]\rho_A(u)\,du.
\]

Its finite exact decomposition is the first-layer correction, plus
\(U_2-U_{\rm sq}\), plus the signed higher-layer integral in QH9.
Combining the preceding estimates proves

\[
S_Q(A,A^{4/5})
=\left(\frac{\sqrt2-1}{4}+o(1)\right)A^{11/10}. \tag{QH13}
\]

More precisely, there exist constants \(C>0\) and \(A_*>2\)
such that **for every real \(A\ge A_*\)**, with exactly
\(H=A^{4/5}\),

\[
\left|\frac{S_Q(A,H)}{S_A}-c_Q\right|
\le\mathcal E_Q(A):=C\mathcal F_Q(A),\qquad
c_Q=\frac{\sqrt2-1}{4}, \tag{QQE}
\]

\[
\begin{aligned}
\mathcal F_Q(A)={}&\frac1{\log A}+A^{-1/5}
+\log A\,e^{-((\log A)/3)^{1/4}}+A^{-1/120}\\
&+A^{-3/10}\log A
+A^{-1/6}(\log A)^{4/3}
+A^{-19/180}(\log A)^{43/36}.
\end{aligned}
\]

All seven terms tend to zero. Constants may depend on the fixed primary
GM input and elementary estimates, but not on \(A,u,k\), selfmatching
or GA2 status. The single \(A_*\) pays the GM \(Y\), both square
cutoffs, all growing-index upper-length checks, the small-cutoff bound,
finite support and derivative estimates simultaneously. It is unknown
and no numerical start is supplied.

Equivalently, the precise tolerance formulation is

\[
\forall\delta>0\ \exists A_\delta\ge A_*,
\ \forall A\in\mathbb R,
\quad A\ge A_\delta\Longrightarrow
\left|S_Q(A,A^{4/5})-c_QA^{11/10}\right|
\le\delta A^{11/10}. \tag{QQD}
\]

The GM epsilon stays fixed at \(1/60\); \(\delta\) is the final
normalized-error tolerance. This is an ordinary GM-relative proof for
all sufficiently large real centers, not a selected-subsequence estimate.
This appended result makes no broader-\(\alpha\) assertion. It does
not supply a numerical start, a finite Robin interval, a formal/kernel
supplier, or an RH conclusion.

### Exact connection at an arbitrary actual GA2 integer

Let \(N>e^2\) be an integer, \(A=\log N\), \(a_p=v_p(N)\),
and assume GA2 in its literal sense:

\[
G(Nm)\le G(N)\quad(m\in\mathbb N_{>0}),\qquad
G(n)=\frac{\sigma(n)/n}{\log\log n}.
\]

No deletion comparison, global maximality or equation \(K(A)=A\)
is assumed. The audited occupancy argument uses the actual next layer:

\[
r_{p,a_p+1}\log p=W(Np)-W(N)
\le f(A+\log p)-f(A)<\lambda(A)\log p.
\]

The last inequality is strict concavity of \(f\). Stack monotonicity
therefore puts **every** layer with \(r_{p,k}\ge\lambda(A)\)
in \(N\), including equality layers. Thus \(N_A\mid N\), and
the finite occupied extra inventory is

\[
E_N=\{(p,k):1\le k\le a_p,\ r_{p,k}\le\lambda(A)\},\qquad
\delta_N=A-K(A)=\log(N/N_A)=\sum_{e\in E_N}h_e\ge0.
\]

For a layer \(e=(p,k)\), write \(r_e=r_{p,k}\) and \(h_e=h_p\).

For \(x\in[A,B]\), take the literal integer and clock

\[
M_x=\operatorname{lcm}(N,N_x),\qquad Y_N(x)=\log M_x,
\qquad P_N(x)=\sum_{e\in E_N:\ r_e>\lambda(x)}h_e.
\]

The generic maximizing-multiple construction already exists in
[`GoldenFutureExtensionMaximum.lean`](../../D5/S3/Arith/GoldenFutureExtensionMaximum.lean),
especially `golden_future_extension_maximum_attained`, with the
max(base exponent, new prefix exponent) witness. The corresponding
construction also appears in
[`GoldenColossalClosure.lean`](../../D5/S3/Arith/GoldenResource/GoldenColossalClosure.lean).
We reuse it; no new generic optimizer theorem or duplicate implementation
is claimed. The relevant exact application of the audited finite layer
inventory is

\[
Y_N(x)=A+K(x)-K(A)-P_N(x),\qquad
0\le P_N(x)\le\delta_N,
\quad M_A=N,\quad Y_N(A)=A. \tag{QG1}
\]

Indeed, an activated layer already in \(E_N\) must be subtracted
from the unrestricted increment: it is not a new reward of \(M_x/N\).

The audited finite lcm identity, valid for any \(H>0\), is

\[
\log\frac{G(M_B)}{G(N)}
=\int_A^B[Y_N(t)-t]w(t)\,dt+C_B(Y_N(B)),\qquad
C_B(y)=f(B)+\lambda(B)(y-B)-f(y)\ge0. \tag{QG2}
\]

Strict concavity gives \(C_B(y)=0\) exactly when \(y=B\).

For completeness, its finite event accounting is as follows. Every
genuinely missing layer has \(r_e<\lambda(A)\), a unique
activation \(t_e>A\) with \(\lambda(t_e)=r_e\), and is added
to \(M_B/N\) precisely when \(t_e<B\). If its total mass and
Euler reward are \(L=Y_N(B)-A\) and
\(R=W(M_B)-W(N)\), finite integration gives

\[
\int_A^B[Y_N(t)-t]w(t)\,dt
=R-\lambda(B)L-[f(B)-f(A)-H\lambda(B)].
\]

Adding \(C_B(A+L)\) gives \(R+f(A)-f(A+L)\), exactly the
left side of QG2. Strict terminal ties are excluded and contribute zero
interval pressure. If a permitted subset of terminal tied layers of mass
\(J\) is deliberately added, its reward is \(\lambda(B)J\);
the integral is unchanged and the defect becomes \(C_B(Y_N(B)+J)\).
Simultaneous events keep all their separate masses. The displayed
successor is consistently the strict \(M_B\), with its **actual**
terminal clock \(Y_N(B)\), which need not equal \(B\).

Define at this same \(A\)

\[
T_\psi(A,H)=\int_0^H
 [\psi(A+u)-\psi(A)-u]\rho_A(u)\,du,\qquad
V_N(A,H)=\int_0^HP_N(A+u)\rho_A(u)\,du\ge0.
\]

Using QG1 and the exact identity \(K=\psi+Q\), the integrand is

\[
\begin{aligned}
Y_N(A+u)-(A+u)
={}&K(A+u)-K(A)-u-P_N(A+u)\\
={}&\psi(A+u)-\psi(A)-u
+Q(A+u)-Q(A)-P_N(A+u).
\end{aligned}
\]

The **complete initial \(K(A)\) cancels**. There is no selfmatch
substitution. Thus the exact desired connection is

\[
\boxed{\displaystyle
\log\frac{G(M_B)}{G(N)}
=w(A)[T_\psi(A,H)+S_Q(A,H)-V_N(A,H)]
+C_B(Y_N(B)).} \tag{QG3}
\]

Neither the preoccupied loss nor the actual terminal concavity defect
has been discarded. The identity is finite and exact independently of
GM; only the subsequent estimate for \(S_Q\) requires \(H=A^{4/5}\)
and the common sufficiently-large-real start.

### Own-price defect and below-terminal-price extra layers

Reuse the unrestricted finite pressure

\[
\mathscr S(\lambda)=\max_{n\ge1}[W(n)-\lambda\log n]
=\sum_{p,k}(r_{p,k}-\lambda)_+h_p.
\]

Because all positive own-price layers are already in \(N\), its
**own** price defect is exactly

\[
d_A(N)=\mathscr S(\lambda(A))-[W(N)-\lambda(A)A]
=\sum_{e\in E_N}(\lambda(A)-r_e)h_e\ge0. \tag{QG4}
\]

Finite integration of the preoccupied indicators gives

\[
w(A)V_N=\sum_{e\in E_N}(r_e-\lambda(B))_+h_e,
\qquad
0\le V_N\le\delta_NJ_H,\qquad
J_H=\frac{\lambda(A)-\lambda(B)}{w(A)}=\int_0^H\rho_A(u)\,du.
\tag{QG5}
\]

Here \(0<J_H<H\), and \(J_H=H[1+O(H/A)]\) when \(H=o(A)\).
An extra layer tied at \(A\) has zero initial defect but contributes
its whole price drop to \(w(A)V_N\); a tie at \(B\) contributes
zero to this latter sum.

For \(a=\lambda(A)>b=\lambda(B)\) and \(r\le a\), the exact
identity \((a-r)+(r-b)_+=(a-b)+(b-r)_+\), including equality
cases, yields

\[
\boxed{\displaystyle
d_A(N)+w(A)V_N
=(\lambda(A)-\lambda(B))\delta_N
+\sum_{e\in E_N}(\lambda(B)-r_e)_+h_e.} \tag{QG6}
\]

The residual sum is the mass-weighted price defect of occupied extras
that remain below the terminal price. It is required. Arbitrary GA2
does not imply \(\delta_N=0\), \(V_N=0\), \(d_A(N)=0\), or
vanishing of this residual. In particular the zero defect of \(N_A\)
cannot be transported to the different actual integer \(N\).

### The additional signed condition remains unproved

The exact weak-reference Lambda form of the prime-power term is

\[
w(A)T_\psi(A,H)
=\sum_{A<n\le B}\Lambda(n)[\lambda(n)-\lambda(B)]
-[f(B)-f(A)-H\lambda(B)]. \tag{QG7}
\]

This follows by finite integration of
\(\psi(t)-\psi(A)=\sum_{A<n\le t}\Lambda(n)\).
A prime-power atom at \(A\) is excluded, one at \(B\) has zero
weight, and every prime power in between has its full \(\Lambda\)
weight. QG7 is the full signed prime-power budget, not a prime-only sum.

Fix a real \(\kappa<c_Q=(\sqrt2-1)/4\). There is an unknown
common \(A_\kappa\ge A_*\) for which
\(\mathcal E_Q(A)\le(c_Q-\kappa)/2\) for all real
\(A\ge A_\kappa\). The sufficient **additional unproved**
condition, at the **same actual sources** and their same shorter interval,
is

\[
T_\psi(A,A^{4/5})-V_N(A,A^{4/5})
\ge-\kappa\frac{H^2}{\sqrt A}. \tag{QGP}
\]

If this condition held at such a source, QG3 and QQE would give

\[
\log\frac{G(M_B)}{G(N)}
\ge\frac{c_Q-\kappa}{2}\,w(A)S_A+C_B(Y_N(B))>0,
\]

for the literal integer multiple \(M_B\) of this same \(N\).
This would contradict GA2; it also forces \(M_B>N\), rather than
merely producing a scalar witness. Equivalently GA2 and the proved
supplier give only the necessary upper bound

\[
T_\psi-V_N
\le-[c_Q-\mathcal E_Q(A)]S_A-\frac{C_B(Y_N(B))}{w(A)}
\quad(A\ge A_*). \tag{QG8}
\]

This is an ordinary conditional deduction, **not** a new formal theorem
assuming its desired conclusion. QGP is not proved here, in the prior
ordinary audits, or by the imported GM estimate. At the main \(A\)
scale, GM permits an integrated relative error allowance of order
\(\eta_AH^2\); after division by \(S_A\) this is of order
\(\eta_A\sqrt A\), which is not made small by the cited
subexponential error. This diagnoses an unpaid estimate, not a failure
of the proposed actual signed condition. Actual higher-layer positivity,
almost-all centers or averaged correlations do not establish QGP or
remove \(V_N\).

### Selected global maximum, unknown start and the 5040 boundary

There is a separate zero-extra case under the original **actual proper
deletion plus insertion bridge**. The archived Mantovanelli
`thm:direct-bridge` starts with the same integer \(N>e\) satisfying

\[
N/p>e,\quad G(N)\ge G(N/p)\ (p\mid N),\qquad
G(N)\ge G(Np)\ (p\text{ prime}).
\]

It gives the strict, event-free own-price state
\(N=N_A\), \(K(A)=A\) at \(A=\log N\). Under the full
unchanged selection and properness premises in this source, it applies
to the selected least global maximizer over \(n>5040\). Consequently,
for that same properly bridged source,

\[
E_N=\varnothing,\quad\delta_N=V_N=d_A(N)=0,\quad
M_B=N_B,\quad Y_N(B)=K(B),
\]

and QG3 reduces to

\[
\log\frac{G(N_B)}{G(N_A)}
=w(A)[T_\psi+S_Q]+C_B(K(B)). \tag{QG9}
\]

Only in this separate case does QGP reduce to
\(T_\psi\ge-\kappa S_A\). The terminal defect is still retained;
neither \(K(B)=B\) nor a zero terminal own-price defect is assumed.
GA2 alone supplies insertion comparisons and **does not** supply the
proper deletion bridge or these zero-extra conclusions.

The selected hypothetical global maximizer is a **single source**.
Its existence does not ensure \(A\ge A_*\) or \(A_\kappa\).
Unbounded stable roots are not an unbounded family of global maxima.
The separately documented unbounded GA2 family does not automatically
selfmatch, satisfy QGP, or eliminate its extra inventory. An eventual
argument on that family would require QGP to cover its same members;
no such coverage is established here.

The earlier conditional \(\log N>7.2\cdot10^{46}\) concerns the
same selected least **global maximizer**, under its full previously
declared chain of suppliers. It is **not a least-counterexample bound**
and cannot pay the unknown GM or shorter-drift starts. This appended
argument neither extends that finite interval nor furnishes a numerical
replacement for the common start.

For a useful finite boundary illustration, the declared completed
ordinary 5040 audit reproduced **26 rational/integer checks**: logarithm
enclosures, strict power comparisons and exact Euler ratios. At the own
clock \(A=\log5040\), it gives

\[
N_A=2^3 3^2 5\cdot7=2520,\qquad
E_{5040}=\{(2,4)\},\qquad\delta_{5040}=\log2.
\]

One exact enclosure uses
\(z_x=(x-1)/(x+1)\),
\(L_x=2\sum_{j=0}^{23}z_x^{2j+1}/(2j+1)\) and
\(U_x=L_x+2z_x^{49}/[49(1-z_x^2)]\), for
\(x\in\{2,3,5,7\}\). The positive logarithm series gives
\(L_x<\log x<U_x\). These rational endpoints establish
\(8<A<9\), \(\log8>2\), \(\log9<20/9\), hence
\(15<A\log A<20\) and \(1/20<\lambda(A)<1/15\).
The included terminal layers and excluded next layers are certified by
the following exact integer inequalities:

| Layer | Strict power comparison | Consequence |
|---|---|---|
| \((2,3)\) | \(15^{15}>2\,14^{15}\) | \(r_{2,3}>1/15\) |
| \((3,2)\) | \(13^{15}>3\,12^{15}\) | \(r_{3,2}>1/15\) |
| \((5,1)\) | \(6^{15}>5\,5^{15}\) | \(r_{5,1}>1/15\) |
| \((7,1)\) | \(8^{15}>7\,7^{15}\) | \(r_{7,1}>1/15\) |
| \((2,4)\) | \(31^{20}<2\,30^{20}\) | \(r_{2,4}<1/20\) |
| \((3,3)\) | \(40^{20}<3\,39^{20}\) | \(r_{3,3}<1/20\) |
| \((5,2)\) | \(31^{20}<5\,30^{20}\) | \(r_{5,2}<1/20\) |
| \((7,2)\) | \(57^{20}<7\,56^{20}\) | \(r_{7,2}<1/20\) |
| \((11,1)\) | \(12^{20}<11\,11^{20}\) | \(r_{11,1}<1/20\) |

Stack monotonicity covers preceding and later layers, and strict
antitonicity of \(r_1(q)\) covers every prime \(p\ge11\).
The exact Euler values are
\(Z(2520)=26/7\), \(Z(5040)=403/105\), with ratio \(31/30\).
Therefore, without requiring a GA2 classification of 5040,

\[
d_A(5040)=\lambda(A)\log2-\log(31/30)>0,\qquad
w(A)V_{5040}=(r_{2,4}-\lambda(B))_+\log2,
\]

\[
d_A(5040)+w(A)V_{5040}
=(\lambda(A)-\lambda(B))\log2
+(\lambda(B)-r_{2,4})_+\log2.
\]

The existing
[`GoldenResource5040PriceInterval.lean`](../../D5/S3/Arith/GoldenResource5040PriceInterval.lean)
and
[`GoldenResource5040EndpointComparison.lean`](../../D5/S3/Arith/GoldenResource/GoldenResource5040EndpointComparison.lean)
already give supporting-price and single-layer comparisons. A supporting
price for 5040 is different from its own clock price. This illustration
explains why a preoccupied \((2,4)\) layer cannot be paid again in a
successor; it is boundary bookkeeping, not a new prime-sign theorem,
GA2 classification, kernel claim or use of the asymptotic GM supplier at
5040.

### Reuse and remaining mathematical work

MS0–MS9/MSP are preserved. In particular their prime-only unpaid MSP
condition is not retrospectively declared proved; QGP is the stated
full-prime-power sufficient condition with the actual preoccupied loss.
The additional ordinary analytic estimate here is QH13/QQE/QQD, obtained
by controlling the signed higher increments and subtracting the paid
reference square term. QG1–QG6 apply the completed finite accounting;
the generic future optimizer, Euler layer factorization, pressure and
proper prime-local bridge are existing mathematics.

The prior pinned-library source observations identify reusable finite
support, factorization, lcm, logarithm and integration interfaces. They
do not certify a new build or a formal GM theorem. This source flight
introduces no Lean wrapper, axiom, compilation, required-check result,
formal or official acceptance. A substantive future formal implementation
must consume the uniform actual cutoff derivative, common support,
GM input or an explicitly retained analytic premise, all endpoint atoms,
whole weighted errors and the same-source finite lcm identity.

QGP, coverage of the unknown common start at the required actual sources,
and the formal analytic implementation remain open. There is no numerical
start, broader exponent claim, new finite interval, priority assertion or
RH completion.

## Project application: a tighter sinc allowance reaches 8

This `repo-derived` application retains the complete signed response,
positive law, deterministic transport and unrestricted reserve of the
GAK application above. Its additional estimate is a tighter sine cutoff,
consumed with different law parameters. Under the same primary analytic
premises stated in GAK section 1, it gives a strict Robin margin for
**every** integer in the larger clock interval
\[
 \frac72 10^{46}<A=\log n\le8\cdot10^{46}.
\tag{GAK40}
\]
The original margin \(3/1000\) on the original interval through
\(7.2\cdot10^{46}\) remains valid; the margin for (GAK40) is
\(2/1000\). No primary analytic proof audit, Lean/kernel certification,
least-counterexample bound or unbounded RH estimate is asserted.

### Tighter cutoff using the existing sine tools

For all real \(v\) with \(|v|\ge51/20\),
\[
 \frac{|\sin v|}{|v|}\le\frac7{32}.
\tag{GAK41}
\]
The monotonicity of sinc on \((0,\pi)\), the alternating sine remainder,
the concavity tangent bound and \(|\sin v|\le1\) are standard tools.
Here is their parameter-specific application, without a new general
sinc theorem.

Put \(b=51/20\), \(q_0=7/32\), and
\[
 P_{13}(b)=\sum_{j=0}^{6}\frac{(-1)^jb^{2j+1}}{(2j+1)!}.
\]
The omitted sine tail starts with the negative degree-fifteen term;
successive omitted absolute terms decrease, since already
\(b^2/(16\cdot17)<1\). Thus \(\sin b\le P_{13}(b)\).
Exact rational comparison gives
\[
 q_0b-P_{13}(b)>\frac1{10000}.
\tag{GAK42}
\]
Since sinc decreases on \([b,\pi]\), this pays the first band.

On \([\pi,32/7]\), use the classical bound \(\pi>157/50\) and put
\(t=v-\pi\). Then \(0\le t<501/350\) and \(v<2\pi\), so
\(|\sin v|=\sin t\). The degree-five upper prefix
\[
 P_5(t)=t-t^3/6+t^5/120
\]
has a negative first omitted term and decreasing omitted terms on this
band, and hence \(\sin t\le P_5(t)\). It is concave on
\([0,501/350]\), because \(P_5''(t)=-t+t^3/6\le0\).
With \(t_0=34/25\), exact comparisons give
\[
 \begin{split}
 q_0-P_5'(t_0)&>\frac1{1000},\\
 q_0\frac{157}{50}
   -\bigl(P_5(t_0)-t_0P_5'(t_0)\bigr)&>\frac3{1000}.
 \end{split}
\tag{GAK43}
\]
The tangent upper bound therefore satisfies
\[
 \sin t\le P_5(t)
 \le P_5(t_0)+(t-t_0)P_5'(t_0)
 <q_0(t+157/50)<q_0v.
\]
For \(v\ge32/7\), use \(|\sin v|/v\le1/v\le7/32\).
Reflection supplies the negative axis and proves (GAK41).

### Change the law parameters and retain actual zero real parts

Use the **same whole-law construction** (GAK3)–(GAK6), now with
\[
 H=3\cdot10^{12},\qquad k=21,\qquad
 a=\frac{51}{20H},\qquad x=a^2,\qquad q=\frac{219}{1000}.
\tag{GAK44}
\]
Its mean is exactly one. The parameter-dependent bounds are
\[
 M_*=\frac1{1-2kx},\qquad
 V_*=\frac{kx}{3-(k+3)x},\qquad
 \epsilon=ka+\frac{kx}{1-x}.
\tag{GAK45}
\]
Both denominators are positive, and exact substitution gives
\[
 \epsilon<1/1000,\qquad
 \frac{99}{100}<1-\epsilon\le C
 \le(1-\epsilon)^{-1}<\frac{101}{100}.
\tag{GAK46}
\]
These are full-support bounds, with no discarded scales or conditional
mean. All moment and centered transport hypotheses in GAK therefore
remain available.

For an actual tail zero \(\rho=\beta+i\gamma\), put
\(u=\beta-1\in(-1,0)\), retaining \(|\gamma|\ge H\).
The complex normalization argument of (GAK8), using (GAK41), gives
\[
 |S(a(u+i\gamma))|
 \le\frac7{32}+\frac{20}{51}\frac{a}{1-x},
\]
and consequently
\[
 |H_C(\rho)|\le q_*^{21}<q^{21},\qquad
 q_*:=\frac{7/32+(20/51)a/(1-x)}{1-x}
       <\frac{219}{1000}.
\tag{GAK47}
\]
In particular the normalization \((1-x)^{-1}\) is not omitted.
This bounds **all actual** \(0<\beta<1\), both ordinate signs, and
all tail heights. Critical-line verification is used only on the
original finite head. The head estimate (GAK9) still uses \(M_*\).

### Pay the complete response on the enlarged interval

Retain \(L=\log A\), \(T=\sqrt A L\), the full coefficient
\(F_A\) in (GAK10), all actual multiplicities and endpoint conventions.
The parameter-dependent derivations (GAK18)–(GAK24) apply to the law
(GAK44): replace their original tail damping by \(q^{21}\), and use
the new \(M_*,V_*\). No leading-term replacement or new zero
population is introduced. The signed elementary correction remains in
the complete deterministic response and its allowance.

The lower-clock bounds \(L>107\), \(\sqrt A>10^{23}\) and
\(\eta_0(A)<10^{-6}\) in (GAK25)–(GAK26) are independent of the
upper endpoint. Put
\[
 r=\frac{2829}{1000}10^{23},\qquad
 r^2=8.003241\cdot10^{46}>8\cdot10^{46}.
\tag{GAK48}
\]
Thus \(\sqrt A<r\) throughout (GAK40), including its upper endpoint.
Define exact positive rational allowances
\[
 \begin{split}
 U_h&=\frac{108}{107}\frac{527}{500}\frac1{20}M_*,\\
 U_t&=2\frac{108}{107}\frac{10001}{10000}r
        \frac{37}{25\cdot10^{12}}\left(\frac{219}{1000}\right)^{21},\\
 U_v&=\frac{260001}{500000}rV_*,\qquad
 U_e=\frac{5M_*}{10^{23}},\qquad U=U_h+U_t+U_v+U_e.
 \end{split}
\tag{GAK49}
\]
These increase each positive cost in (GAK23)–(GAK24). They pay the
entire head, infinite tail, centered transport and elementary correction,
respectively. In particular \(A^{\beta-1/2}\le\sqrt A\) is applied
only after retaining the actual tail \(\beta\) in (GAK47).
The reused estimates therefore give \(-T I_\psi(A)<U\).

For the original reserve constant
\[
 Q_R=\frac{67838284064811}{83593750000000},
\]
exact rational substitution in (GAK49) yields
\[
 0.002407<Q_R-U<0.002408,\qquad Q_R-U>\frac2{1000}.
\tag{GAK50}
\]
For orientation only, the rounded contributions are
\(U_h\approx0.0531925234\), \(U_t\approx0.0119215981\),
\(U_v\approx0.7440015715\); the comparison (GAK50) uses the exact
fractions, including \(U_e\).

Reuse (GAK37) and **each integer's actual defect** in (GAK39), at
\(A=\log n\) and \(\lambda=1/(AL)\). It follows that
\[
 \sqrt A\log A\,\Delta(n)
 >\frac2{1000}+\frac{\log A}{(\log A+2)^3}
   +\sqrt A\log A\,d_A(n)>0.
\tag{GAK51}
\]
This proves the stated conditional Robin conclusion on (GAK40), with
no CA hypothesis and without setting \(d_A(n)=0\).

For the separate **same least global maximizer** corollary, retain every
selection, own-price CA, properness, SevenSmooth, Kalyabin,
Axler/Nicolas lower-clock and finite signed-response supplier listed in
GAK section 10. That complete extra chain places the same selected
\(A\) above \((7/2)10^{46}\); (GAK51) then excludes
\(A\le8\cdot10^{46}\). Only under that unchanged extra chain does
the same selected least global maximizer satisfy
\(\log N>8\cdot10^{46}\). This is not a bound for the least Robin
counterexample, or a transfer to an unbounded selected family.

### Reuse, certificates and the remaining unbounded gap

The positive law, full-response exchange, deterministic transport,
reserve and integer-defect identity are reused from GAK. Standard sine
tools supply the cutoff calculation; no new general theorem or global
originality claim is made. The actual gain over the original GAK
parameters is quantitative: at (GAK48), their same rational allowance
exceeds \(Q_R\), while (GAK49) pays it with margin (GAK50).

The parameter-specific
[exact rational program and results](https://github.com/the-omega-institute/trureturing-experiments/tree/0f4e4f1e8c1f1923dfbccc1903257d698d6db49f/experiments/robin-sinc-clock-8e46)
check the sine-prefix and tangent comparisons, denominator positivity,
whole support, actual-real-part normalization, square-root endpoint and
complete allowance. Their 20 comparisons use rational arithmetic;
decimal displays are not evidence. They do not certify the named
external analytic inputs or the full analytic inference in Lean.

For this fixed law \(V_*>0\) and \(q^{21}>0\). Its positive
transport and unverified-tail allowances still grow with \(\sqrt A\).
Thus (GAK51) supplies a finite interval improvement only. The original
unbounded same-source signed-tail estimate remains open.
