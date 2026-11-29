---
bibkey: nicolas2025comparisonjointshortintervalcancellation
authors: trureturing research synthesis
year: 2026
title: "Joint short-interval cancellation in the Gamma comparison"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#joint-short-interval-cancellation-in-the-gamma-comparison
claim: "Repository applications beginning with joint short-interval cancellation in the Gamma comparison. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../ArithSums/nicolas2025comparison.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#joint-short-interval-cancellation-in-the-gamma-comparison) records these sections in their original setting.

## Joint short-interval cancellation in the Gamma comparison

The allowance in (GP6) discards the cancellation between the two sides
of the original cutoff. The uniform short-interval input already
recorded in the [Guth–Maynard note](../Analytic/guthmaynard2024largevalues.md),
Corollary 1.3 of [arXiv:2405.20552v2](https://arxiv.org/abs/2405.20552v2),
supplies a two-sided comparison with a smaller admissible Gamma shape.
The global PNT input is the Fiori–Jaskari theorem quoted above. These
source theorems, the absolute centering in (GP4)–(GP5), and the full
combined remainder (GR1) are reused. The following is a paper-level
application, without mathematical-priority or Lean-verification claims.

Retain $A\to\infty$, $L=\log A$, $D(t)=\psi(t)-t$, $h_A,w_c,J_\alpha$
and the Gamma law from (GP1)–(GP5). Define

$$
\begin{aligned}
\eta_0(A)&=\sup_{t\ge A}\frac{|D(t)|}{t},\\
\eta_{\rm si}(A)&=
\sup_{\substack{A/2\le u<v\le3A/2\\v-u\ge A^{2/3}}}
\frac{|D(v)-D(u)|}{v-u}.
\end{aligned}
\tag{GS1}
$$

There are absolute constants $K,c>0$ such that, for all sufficiently
large $A$ and every noninteger $\alpha\ge4$,

$$
\boxed{\begin{aligned}
\sqrt A L|J_1(A)-J_\alpha(A)|\le K\bigg\{&
\frac{\sqrt A}{\alpha}
 [\eta_0(A)+\eta_{\rm si}(A)+A^{-1/30}]\\
&+\sqrt{A\alpha}\,A^{-9/10}
 +\sqrt A e^{-c\alpha}\bigg\}.
\end{aligned}}
\tag{GS2}
$$

The starting value and constants are not numerically certified. This
is an asymptotic comparison, not an additional finite Robin clock.

### The local prime input and its uniform range

The retained global PNT theorem gives, for some fixed $c_0>0$,

$$
\eta_0(A)\ll
\exp\left[-c_0\frac{L^{3/5}}{(\log L)^{1/5}}\right].
\tag{GS3}
$$

Use Guth–Maynard Corollary 1.3 with the fixed parameter $\epsilon=1/20$.
For $u\in[A/2,3A/2]$ and $A^{2/3}\le h\le A^{9/10}$, its required
range $u^{37/60}\le h\le u^{0.99}$ holds uniformly for sufficiently
large $A$. Multiplying the prime count by $\log u$ introduces an error
$O(h^2/(A L))$ from the variation of $\log p$. Thus

$$
\vartheta(u+h)-\vartheta(u)
=h+O\bigl(h[L e^{-L^{1/4}}+A^{-1/10}]\bigr).
$$

Here $(\log u)^{1/4}=L^{1/4}+O(L^{-3/4})$ uniformly. If
$A^{9/10}<h\le A$, with $u+h\le3A/2$, partition into equal pieces of lengths between
$A^{9/10}/2$ and $A^{9/10}$ and add the same estimates. The classical
Chebyshev bound and prime-power identity give
$\psi(t)-\vartheta(t)=O(\sqrt t)$; paying this at the two endpoints,
with $h\ge A^{2/3}$, proves

$$
\boxed{\eta_{\rm si}(A)\ll
 L e^{-L^{1/4}}+A^{-1/10}+A^{-1/6}.}
\tag{GS4}
$$

This uses the uniform corollary, not the separate almost-all theorem.
It neither assumes a short-interval relative error from global PNT
nor substitutes $\pi$ or $\vartheta$ for $\psi$ without paying prime
powers.

### Remove only the exactly centered linear dilation

Choose the following endpoint convention and retain it in the prime
sum:

$$
a_A(t)=
\begin{cases}
-1/(AL),&0<t\le A,\\
1/(t\log^2t),&t>A.
\end{cases}
\qquad
B_c(t)=w_c(t)-h_A(t)-(c-1)a_A(t).
\tag{GS5}
$$

Both $a_A$ and $w_c-h_A$ are absolutely integrable against $dt$ and
$d\psi(t)$; for the latter use (GP4). Moreover
$\int_0^\infty a_A(t)\,dt=-1/L+1/L=0$ and
$\int_0^\infty(w_c-h_A)\,dt=0$. The absolute $d\psi+dt$ norm of
$a_A$ is $O(1/L)$ by Chebyshev and partial summation. Consequently
(GP5), Fubini, and $\mathbb E(C-1)=0$ give the unchanged arithmetic
difference

$$
\boxed{J_1-J_\alpha
 =\mathbb E\int_0^\infty B_C(t)\,dD(t).}
\tag{GS6}
$$

No divergent pole and prime quantities are separated in this identity.

For $1/2\le c\le3/2$, put $e=c-1$ and split $B_c=b_c+v_c$, where

$$
b_c(t)=
\begin{cases}
e^2/(cAL),&0<t\le A,\\[2pt]
\displaystyle\frac1{t(\log t-\log c)}-
 \frac1{t\log t}-\frac e{t\log^2t},&t>A.
\end{cases}
\tag{GS7}
$$

This regular part agrees with $B_c$ outside the interval between $A$
and $cA$. Taylor's theorem in $c$, uniformly on $[1/2,3/2]$, gives

$$
|b_c(t)|\ll\frac{e^2}{t\log^2t},\qquad
|b_c'(t)|\ll\frac{e^2}{t^2\log^2t}\qquad(t>A).
$$

Partial summation on $(A,\infty)$, together with the constant part on
$(0,A]$, therefore yields

$$
\left|\int_0^\infty b_c(t)\,dD(t)\right|
\ll\eta_0(A)e^2/L.
\tag{GS8}
$$

In particular, the boundary contribution is paid using $D(A)$; the
change of formula at $A$ has not been ignored.

The local residual $v_c$ is zero outside the closed interval with
endpoints $A,cA$. Inside that interval its nonzero formula is

$$
\begin{cases}
\displaystyle\frac1{cAL}-\frac1{t\log(t/c)},&c>1,\ A<t<cA,\\[4pt]
\displaystyle\frac1{t\log(t/c)}-\frac1{cAL},&c<1,\ cA<t<A.
\end{cases}
$$

The actual endpoint values are those of $B_c-b_c$ in (GS5)–(GS7).
The first derivative of $1/[t\log(t/c)]$ is $O(1/(A^2L))$ in this
interval. Including the possible jump at $A$ gives

$$
\|v_c\|_\infty+\operatorname{Var}(v_c)
\ll |e|/(AL).
\tag{GS9}
$$

### Pay the shrinking cutoff interval, including its atoms

Set $H_0=A^{2/3}$, $H_1=A^{7/10}$ and $h=A|e|$. For
$h\ge H_1$, (GS1) bounds $|D(t)-D(A)|$ by
$\eta_{\rm si}(A)h$ whenever $|t-A|\ge H_0$. For smaller distances,
monotonicity of $\psi$ and (GS4) applied to
$[A-H_0,A+H_0]$ give the bound $O(H_0)$. Since
$H_0/H_1=A^{-1/30}$, it follows uniformly on the support of $v_c$ that

$$
|D(t)-D(A)|\ll
[\eta_{\rm si}(A)+A^{-1/30}]h.
$$

The same bound holds for one-sided limits after paying a possible
endpoint prime-power atom of size at most $\log(2A)=O(\log A)$,
absorbed in $H_0$. Integration of a bounded-variation function against
these increments, using (GS9), gives

$$
\left|\int v_c(t)\,dD(t)\right|
\ll [\eta_{\rm si}(A)+A^{-1/30}]e^2/L
\qquad(H_1\le h\le A/2).
\tag{GS10}
$$

For $h<H_1$, the support lies in $[A-H_1,A+H_1]$. Its total
$d\psi+dt$ mass is $O(H_1)$ by (GS4), with the endpoint atom included.
Therefore
$|\int v_c\,dD|\ll |e|H_1/(AL)$. The maximum of the Gamma density
is $O(\sqrt\alpha)$ uniformly for $\alpha\ge4$, by the standard
Stirling bound at its mode. Hence

$$
\begin{aligned}
\mathbb E[|C-1|\mathbf1_{\{|C-1|<H_1/A\}}]
 &\ll\sqrt\alpha(H_1/A)^2,\\
\sqrt A L\,
\mathbb E\left[\left|\int v_C\,dD\right|
                  \mathbf1_{\{|C-1|<H_1/A\}}\right]
 &\ll\sqrt{A\alpha}\,A^{-9/10}.
\end{aligned}
\tag{GS11}
$$

For the remaining event $C\notin[1/2,3/2]$, (GP4) and the absolute
norm of $a_A$ give
$|\int B_c\,dD|\ll(1+c+c^{-1})/L$ for every $c>0$.
The Gamma moment-generating function and Chernoff's inequality give
$\Pr(C\notin[1/2,3/2])\le2e^{-c_1\alpha}$ for an absolute
$c_1>0$. The second moment of $1+C+C^{-1}$ is bounded uniformly for
$\alpha\ge4$, using
$\mathbb EC^2=1+1/\alpha$ and
$\mathbb EC^{-2}=\alpha^2/[(\alpha-1)(\alpha-2)]$.
Cauchy–Schwarz thus pays the entire event by
$O(\sqrt A e^{-c_1\alpha/2})$ after normalization. In particular no
scales with $cA<1$ have been discarded.

Finally average (GS8) and (GS10), use
$\mathbb E(C-1)^2=1/\alpha$, and add (GS11) and this Gamma tail.
This proves (GS2) uniformly over its stated shapes.

### A smaller shape family with vanishing full comparison error

Fix $0<b_-\le b_+<\infty$, and take any noninteger shape satisfying

$$
b_-a_*(A)\le\alpha\le b_+a_*(A),
\qquad a_*(A)=\sqrt A\,e^{-L^{1/4}/2}.
\tag{GS12}
$$

For $b_-=1/2$ and $b_+=2$, for example,
$\alpha=\lfloor a_*(A)\rfloor+1/2$ is lawful eventually.
The first term of (GS2), using (GS3)–(GS4), is
$O_{b_-,b_+}(L e^{-L^{1/4}/2})$. The small-interval term is
$O_{b_-,b_+}(A^{-3/20}e^{-L^{1/4}/4})$, and the Gamma tail is smaller.
Reusing the complete elementary remainder in (GR1) gives

$$
\boxed{-\sqrt A L I_\psi(A)
 =\sqrt A L Z_\alpha(A)
  +O_{b_-,b_+}(L e^{-L^{1/4}/2}) .}
\tag{GS13}
$$

Every zero in $Z_\alpha$ still has its actual real part,
multiplicity and height, and the coefficient remains
$H_\alpha(\rho)F_A(\rho)$. No main spectral response has been bounded.
In (GS12) the old allowance $\sqrt A/\alpha$ diverges, whereas the
joint arithmetic comparison tends to zero. This is the gained
transport regime; it supplies neither a sign nor a finite numerical
threshold for the remaining main response.

At the same conditional least integer $N>5040$ attaining the global
Robin-ratio maximum, this estimate uses $A=\log N$ without changing
the selected source, the strict core, or the existing conclusion
$A>10^{45}$. The asymptotic starting point in (GS2) has not been
numerically compared with this finite exclusion. A full signed upper
bound for $Z_\alpha(A)$ with enough strict slack remains required.
Robin's criterionremain
unproved by these applications.

## Reusing the coefficient remainder on a larger finite clock

Keep the same conditional least integer $N>5040$ attaining the global
Robin-ratio maximum under the Robin-violation hypothesis. The preceding
finite-clock application already gives $A=\log N>10^{45}$; put
$L=\log A$. The following application uses the existing coefficient
remainder (H1), directed comparison (GE5), Gamma damping (GH1), verified
height and complete zero-count bound. It does not construct a new
smoothing transform or repeat their proofs.

### Use the full coefficient remainder separately on the two height ranges

The existing (H1) and its numerator estimate give, throughout the actual
critical strip $0<\beta<1$,

$$
\sqrt A L|F_A(\beta+it)|
\le(1+1/L)\frac{A^{\beta-1/2}}{|\beta+it||1-\beta-it|}
\left(1+\frac{2(L+2)}{L(L+1)|1-\beta-it|}\right).
\tag{GJ1}
$$

This retains the complete original coefficient, including its remainder;
it sharpens the coarser factor two in (GH2) by direct use of the already
available estimate. No zero coefficient is replaced by only its leading
term. For $L>78$, the verified critical head has
$|1-\rho|\ge1/2$, so its parenthesized factor is less than $1.054$:

$$
\frac{4(L+2)}{L(L+1)}
<\frac{4\cdot80}{78\cdot79}<0.054.
$$

For the actual unverified tail $|t|>H=3\cdot10^{12}$,
$|1-\rho|\ge|t|>H$ instead bounds that factor by $1.0001$.
Criticality is used only on the verified head. The original real parts
and the complete infinite multiset of tail zeros are retained.

Using the same positive $c_0$ identity, both ordinate signs and (GH1),
(GJ1) gives the finite bound

$$
\sqrt A L|Z_\alpha(A)|
<M_1(\alpha)(1+1/L)
\left[1.054c_0+2(1.0001)\sqrt A S_2(H)
 \exp\left(-\frac{H^2}{2(\alpha+H)}\right)\right].
\tag{GJ2}
$$

Here $M_1(\alpha)=\alpha/(\alpha-1)$, $c_0<0.05$ and
$S_2(H)<1.48\cdot10^{-12}$ are the same previously paid quantities.
In particular, this argument does not need a new verified height or a
new zero enumeration.

### Pay the complete response on the added interval

Take the exact noninteger shape and additional interval

$$
\alpha=\frac{29}{20}10^{23}+\frac12,
\qquad 10^{45}<A\le10^{46}.
$$

Then $L>78$, $\sqrt A\le10^{23}$,
$M_1(\alpha)<1.0001$, and

$$
\frac{H^2}{2(\alpha+H)}>31,
\qquad e^{31}>10^{13}.
$$

For the exponential inequality, $e>8/3$ and
$8^{31}>10^{13}3^{31}$ suffice. The head and complete tail in (GJ2)
therefore obey the exact rational budgets

$$
(1.0001)(1.02)(1.054)(0.05)<0.054,
$$

$$
2(1.0001)^2(1.02)(10^{23})
 (1.48\cdot10^{-12})10^{-13}<0.031.
\tag{GJ3}
$$

For the arithmetic comparison term, reuse
[Dusart's Theorem 5.2 and Proposition 3.2](../Weil/dusart2010estimates.md).
The original v1 theorem's $k=2$, $\eta_2=3.965$, $x_2=2$ row and the
complete prime-power correction give

$$
\frac{\psi(A)}A
<1+\frac{3.965}{L^2}+1.00007A^{-1/2}+1.78A^{-2/3}
<1.001.
$$

The final inequality follows from $3.965/78^2<0.0007$ and
$1.00007\cdot10^{-22}+1.78\cdot10^{-30}<0.0003$.
The source row applies throughout the added interval; no asymptotic
starting threshold is substituted for its explicit $x_2=2$.
Since $\alpha-1>1.4499\cdot10^{23}$, the two remaining terms of (GE5)
satisfy

$$
\frac{\psi(A)}{(\alpha-1)\sqrt A}
<\frac{1.001}{1.4499}<0.691,
\qquad
\frac{5M_1(\alpha)}{\sqrt A}<6\cdot10^{-22}.
\tag{GJ4}
$$

Combining (GE5) with (GJ2)–(GJ4) pays the original full signed response:

$$
\boxed{-\sqrt A L I_\psi(A)
<0.054+0.031+0.691+6\cdot10^{-22}<0.777,
\qquad 10^{45}<A\le10^{46}.}
\tag{GJ5}
$$

All elementary and trivial contributions, including Gamma scales below
the unit cutoff, are retained through the already proved (GE5).
The strict core for this same selected source still gives
$\sqrt A L D^*(A)>\mathcal E(L)>0.778$. Hence

$$
\boxed{\sqrt A L\Delta(N)>0.001,
\qquad 10^{45}<A\le10^{46}.}
\tag{GJ6}
$$

Together with the preceding $A>10^{45}$ restriction, this forces
$\log N>10^{46}$ for the same hypothetical least global maximizer.
It is a paper-level enlargement of the excluded selected-source window,
with no new classical theorem, priority claim, Lean certification or
all-integer finite Robin verification. The fixed verified height and
shape still provide no uniform main bound as $A\to\infty$; the complete
unbounded signed Robin target remains unproved.

## An effective directed Gamma comparison retaining the cutoff sign

Retain the original $h_A,w_c,J_1,J_\alpha,D=\psi-\mathrm{id}$ and
the endpoint convention in (GS5). Reuse the absolutely convergent
centering (GP4)–(GP5), (GS6), and the decomposition (GS7)–(GS9).
The following explicit upper comparison preserves the sign of the local
residual against the actual nonnegative prime-power measure. No new
short-interval theorem or smoothing transform is required.

For $A\ge e^{78}$, $L=\log A$, and every noninteger $\alpha\ge4$, put
$\eta_0(A)=\sup_{t\ge A}|\psi(t)-t|/t$ as in (GS1). Then

$$
\boxed{\sqrt A L[J_1(A)-J_\alpha(A)]
\le [0.52+2\eta_0(A)]\frac{\sqrt A}{\alpha}
 +400\sqrt A\,e^{-\alpha/60000}.}
\tag{GK1}
$$

This is a directed inequality. The absolute asymptotic comparison
(GS2) retains its stated scope; (GK1) supplies explicit constants without
assigning a numerical starting point to that asymptotic result.

### Pay the regular part using only the global error

Fix $99/100\le c\le101/100$ and write $e=c-1$. For $t>A$, put
$v=\log t$ and $u(c,t)=1/[t(v-\log c)]$. Its derivatives are

$$
\partial_c^2u=
\frac{2-(v-\log c)}{t c^2(v-\log c)^3},\qquad
\partial_t\partial_c^2u=
\frac{(v-\log c)^2-6}{t^2c^2(v-\log c)^4}.
$$

Throughout the segment joining $1$ to $c$, one has
$v-\log c\ge v-1/100\ge(999/1000)v$ and $c\ge99/100$.
Taylor's formula and
$[(99/100)^2(999/1000)^2]^{-1}<1.024$ therefore give

$$
|b_c(t)|\le\frac{0.512e^2}{t\log^2t},\qquad
|b_c'(t)|\le\frac{0.512e^2}{t^2\log^2t}\quad(t>A).
\tag{GK2}
$$

On $(0,A]$, the same existing regular part equals
$e^2/(cAL)$. Partial summation against $D$, including its actual value
at $A$ and the change of formula there, gives

$$
\int b_c\,dD=
\left[\frac{e^2}{cAL}-b_c(A+)\right]D(A)
 -\int_A^\infty D(t)b_c'(t)\,dt.
$$

The upper boundary vanishes by the global PNT input already used in
(GS3). Applying (GK2), $|D(t)|\le\eta_0(A)t$ for all $t\ge A$, and
$\int_A^\infty dt/(t\log^2t)=1/L$ yields

$$
\left|\int b_c\,dD\right|
\le\frac{\eta_0(A)e^2}{L}
 \left[\frac{100}{99}+0.512+\frac{0.512}{L}\right]
 \le\frac{2\eta_0(A)e^2}{L}.
\tag{GK3}
$$

This uses a bound on the regular part against the global error; no
short-interval bound has been inferred from global PNT.

### Retain the negative local residual, including the endpoint atoms

The actual local residual $v_c=B_c-b_c$ from (GS5)–(GS7) is
nonpositive. For $c>1$ its formula on $A<t<cA$ is
$1/(cAL)-1/[t\log(t/c)]$, and $v_c(A)=v_c(cA)=0$.
For $c<1$ its formula on $cA<t\le A$ is
$1/[t\log(t/c)]-1/(cAL)$, with $v_c(cA)=0$.
It is zero elsewhere. Since $1/[t\log(t/c)]$ decreases with $t$ on
these intervals, both displayed formulas are nonpositive. These values
also fix the sign at a possible prime-power atom at $A$ or $cA$.

Consequently the actual measure $d\psi\ge0$ gives

$$
\int v_c\,dD=\int v_c\,d\psi-\int v_c\,dt
\le-\int v_c\,dt.
$$

On the entire interval with endpoints $A,cA$,
$t\ge(99/100)A$ and $\log(t/c)\ge L-1/100$. Thus

$$
\left|\frac{d}{dt}\frac1{t\log(t/c)}\right|
\le\frac{1.034}{A^2L}.
$$

Indeed, the ratio to $1/(A^2L)$ is at most
$[(99/100)^2]^{-1}[L/(L-1/100)][1+1/(L-1/100)]<1.034$
for $L\ge78$. The local residual vanishes at $cA$, so integrating
the resulting triangular upper bound gives

$$
\boxed{\int v_c\,dD
\le\frac{1.034(A|e|)^2}{2A^2L}
 \le\frac{0.52e^2}{L}.}
\tag{GK4}
$$

An atom contributes to the nonpositive prime term; it is not replaced
by a Lebesgue density or discarded with an unknown sign.

### Pay all Gamma scales outside the narrow interval

An explicit global bound needed only for this tail follows directly
from the existing Dusart Theorem 5.2 $k=0$ row and Proposition 3.2:
$\psi(t)\le4t$ for $t>0$. For $t<2$, $\psi(t)=0$; for $t\ge2$ use
$\vartheta(t)<2t$ and
$1.00007t^{-1/2}+1.78t^{-2/3}<2$.
Applying the already established (GP4) estimates with this constant
gives, for every $c>0$,

$$
\int|w_c-h_A|\,d\psi\le\frac{16(c+c^{-1})}{L},\qquad
\int|w_c-h_A|\,dt\le\frac{4(c+c^{-1})}{L}.
$$

For clarity, below $A\max(1,c)$ the corresponding bound with
$\psi(t)\le Bt$ is $2B(c+c^{-1})/L$. Above that point it is also
$2B(c+c^{-1})/L$: use the logarithmic difference and
$|\log c|+\tfrac12(\log c)^2\le c+c^{-1}$, since $L\ge2$.
This is a numerical use of the existing all-scale convergence argument.
The affine derivative in (GS5) satisfies
$\int|a_A|\,(d\psi+dt)\le14/L$ by the same partial summation.
Since $|c-1|\le c+c^{-1}$, these estimates pay the complete centered
kernel, with room in the constant:

$$
\left|\int B_c\,dD\right|
\le\frac{100(c+c^{-1})}{L}\qquad(c>0).
\tag{GK5}
$$

This includes every scale with $cA<1$. Only absolutely convergent
differences are integrated, as in (GP4)–(GP5).

Let $C$ have the same mean-one Gamma law with shape and rate $\alpha$.
Use its existing moment-generating function and Chernoff bound with
$\delta=1/100$. The two exponents satisfy
$\delta-\log(1+\delta)\ge\delta^2/[2(1+\delta)]>1/30000$ and
$-\delta-\log(1-\delta)\ge\delta^2/2>1/30000$. Therefore

$$
\Pr(C\notin[99/100,101/100])\le2e^{-\alpha/30000},\qquad
\mathbb E(C+C^{-1})^2
\le\frac54+2+\frac83<6.
$$

Cauchy–Schwarz and (GK5) bound the normalized contribution from that
whole event by $400\sqrt A e^{-\alpha/60000}$. On its complement,
(GK3)–(GK4) apply. Averaging with
$\mathbb E(C-1)^2=1/\alpha$ proves (GK1) using the globally centered
identity (GS6). No conditional mean-one assertion has been used.

### Preserve the complete original zero response

Reusing $J_1=-I_\psi$, $J_\alpha=Z_\alpha+\overline R_\alpha$ and
the full elementary upper bound (GE4) gives

$$
\boxed{\begin{aligned}
-\sqrt A L I_\psi(A)\le{}&\sqrt A L Z_\alpha(A)
 +[0.52+2\eta_0(A)]\frac{\sqrt A}{\alpha}\\
&+400\sqrt A e^{-\alpha/60000}
 +\frac{5M_1(\alpha)}{\sqrt A}.
\end{aligned}}
\tag{GK6}
$$

Here $Z_\alpha$ retains the original $H_\alpha(\rho)F_A(\rho)$,
every actual real part, multiplicity and height. The improvement is an
effective directed arithmetic payment obtained from the retained local
sign, not a new bound on the main response. The unbounded signed Robin
estimate remains unproved. This is a paper-level application of
the existing prime bounds and kernel identities, without a mathematical
priority or Lean-certification claim.

## A further finite clock from the effective cutoff-sign payment

Keep the same conditional least integer $N>5040$ attaining the global
Robin-ratio maximum under the Robin-violation hypothesis. The preceding
application already excludes $A=\log N\le10^{46}$; put $L=\log A$.
Apply (GK6) on the additional interval

$$
10^{46}<A\le\frac72\,10^{46},\qquad
\alpha=\frac75\,10^{23}+\frac12.
$$

This uses the effective directed comparison, the full original
coefficient bound (GJ1), Gamma damping (GH1), and the existing complete
elementary remainder. No primes, arithmetic profiles or zero ordinates
are newly enumerated.

### Pay the actual global arithmetic error

Dusart's original Theorem 5.2 $k=2$, $\eta_2=3.965$, $x_2=2$ row and
Proposition 3.2, already used in (GJ4), give for every $t\ge A$

$$
\frac{|\psi(t)-t|}{t}
\le\frac{3.965}{\log^2t}+1.00007t^{-1/2}+1.78t^{-2/3}
<0.001.
$$

Hence $\eta_0(A)<0.001$. Moreover $L>78$,
$\sqrt A<1.871\cdot10^{23}$ and $\alpha\ge1.4\cdot10^{23}$.
The normalized central comparison term in (GK6) is therefore

$$
[0.52+2\eta_0(A)]\frac{\sqrt A}{\alpha}
<\frac{0.522(1.871)}{1.4}<0.698.
\tag{GL1}
$$

The Gamma tail is explicit: $\alpha/60000>10^{18}$ and
$e^x>x^3/6$ for $x>0$ imply $e^{\alpha/60000}>10^{53}$.
Thus $400\sqrt A e^{-\alpha/60000}<8\cdot10^{-28}$.
The entire elementary contribution is less than $6\cdot10^{-23}$ by
(GE4). This includes Gamma scales below the unit cutoff.

### Pay every original zero above the verified height

The existing (GJ2) gives, with $H=3\cdot10^{12}$,

$$
\sqrt A L|Z_\alpha(A)|
<M_1(\alpha)(1+1/L)
\left[1.054c_0+2(1.0001)\sqrt A S_2(H)
 e^{-H^2/[2(\alpha+H)]}\right].
$$

Here $c_0<0.05$, $S_2(H)<1.48\cdot10^{-12}$ and
$M_1(\alpha)<1.0001$ are unchanged. For the selected shape,
$H^2/[2(\alpha+H)]>32$ and $e^{32}>4\cdot10^{13}$;
the latter follows from $e>8/3$ and
$8^{32}>4\cdot10^{13}3^{32}$. Both ordinate signs, the actual tail
real parts and all heights to infinity remain included. The head and
tail satisfy the exact rational budgets

$$
(1.0001)(1.02)(1.054)(0.05)<0.054,
$$

$$
2(1.0001)^2(1.02)(1.871\cdot10^{23})
 (1.48\cdot10^{-12})(4\cdot10^{13})^{-1}<0.015.
\tag{GL2}
$$

Combining (GK6), (GL1) and (GL2) pays the original full signed response:

$$
\boxed{-\sqrt A L I_\psi(A)
<0.054+0.015+0.698+8\cdot10^{-28}+6\cdot10^{-23}
<0.768.}
\tag{GL3}
$$

The same selected source obeys the strict core
$\sqrt A L D^*(A)>\mathcal E(L)>0.778$ and
$\Delta(N)=I_\psi(A)+D^*(A)$. Therefore

$$
\boxed{\sqrt A L\Delta(N)>0.01,
\qquad10^{46}<A\le\frac72\,10^{46}.}
\tag{GL4}
$$

Together with the preceding exclusion, this forces
$\log N>(7/2)10^{46}$ for the same hypothetical least global maximizer.
It is a selected-source finite exclusion with a normalized margin,
not an all-integer finite Robin verification or an unbounded main
estimate. All classical prime,
zero-count and verified-height inputs are reused; this paper-level
application carries no mathematical-priority or Lean-certification claim.

## Absolute full-weight cost at a fixed negative heat time

Keep the same conditional least global Robin-ratio maximizer $N$, the
arithmetic clock $A=\log N>(7/2)10^{46}$, and $L=\log A$. The result
below also holds for every fixed $A>1$. It concerns a particular
absolute transport through negatively deformed zeros; it supplies no
upper bound for the original signed response $-\sqrt A L I_\psi(A)$.

The inputs are Alexander Dobner, *A proof of Newman's conjecture for
the extended Selberg class*, [Acta Arithmetica 201 (2021), 29–62](https://doi.org/10.4064/aa200603-23-7), inspected in
[arXiv:2005.05142v2](https://arxiv.org/html/2005.05142v2), Theorems 4–5,
Lemma 3 and §3.1, and the NIST DLMF
[principal exponential integral](https://dlmf.nist.gov/6.2#E1) and
[sector asymptotic expansion](https://dlmf.nist.gov/8.20#E2).
These published results are reused as `literature-attested` inputs.
The combined full-weight convergence restriction is a `repo-derived`
paper-level source application; no
mathematical-priority or Lean-certification claim is made.

### Continue the complete coefficient, keeping its cancellation

For $0<\Re s<1$, put $v=\log u$ in the unchanged coefficient (M1).
The DLMF principal $E_1$ definition and one integration by parts give

$$
\begin{aligned}
F_A(s)
&=\frac1s\int_L^\infty e^{(s-1)v}
                 \left(\frac1v+\frac1{v^2}\right)\,dv\\
&=\frac{A^{s-1}}{sL}+E_1((1-s)L).
\end{aligned}
\tag{NH1}
$$

Thus the right side defines the natural principal continuation
$\widehat F_A$ on $\mathbb C\setminus(\{0\}\cup[1,\infty))$.
Continuation defines these individual terms beyond the integral's
half-plane of convergence; it does not itself establish a spectral
transport identity.

Let $s=x+iy$, $y\to+\infty$, with $|x|\le B\log y$ for a fixed $B$.
Then $z=(1-s)L$ lies, eventually, in $|\arg z|\le3\pi/4$.
DLMF (8.20.2), with its parameter $p=1$, supplies uniformly there

$$
E_1(z)=e^{-z}\left(z^{-1}-z^{-2}+O(|z|^{-3})\right).
$$

Substitution into the **full** (NH1) yields

$$
\begin{aligned}
\widehat F_A(s)
&=A^{s-1}\left(
 \frac1{Ls(1-s)}-\frac1{L^2(1-s)^2}+O_{A,B}(y^{-3})\right)\\
&=\frac{1+L}{L^2}\frac{A^{s-1}}{y^2}
       \left(1+O_{A,B}\!\left(\frac{\log y}{y}\right)\right).
\end{aligned}
\tag{NH2}
$$

The terms $1/(sL)$ and $1/((1-s)L)$ cancel at order $y^{-1}$.
The $-z^{-2}$ term supplies the additional $1/L^2$ in the nonzero
leading coefficient. Neither part of the original weight has been
discarded. All asymptotics here fix $A$ before taking the height limit.

### Obtain enough distinct actual zeros from the source's shifts

Fix one $\epsilon>0$ throughout and use Dobner's heat parameter
$t=-\epsilon$. In the Riemann specialization his equations (11)–(12)
give

$$
D_\epsilon(s)=\sum_{n\ge1}
 e^{-\epsilon\log^2 n/4}n^{-s},\qquad
J_\epsilon(s)=s+\frac\epsilon4\operatorname{Log}\frac{s}{2\pi}.
\tag{NH3}
$$

The completion has the normalization
$\xi_t((1+iz)/2)=8H_t(z)$, with the same heat time $t$.
These are deformed $\xi_{-\epsilon}$ zeros, not original zeta zeros.

Dobner's Lemma 3 supplies a zero of $D_\epsilon$. His §3.1 proof,
using Theorems 4–5, supplies actual zeros of
$\xi_{-\epsilon}(J_\epsilon(s))$ in sufficiently high translates
of one fixed zero-isolating circle of radius $r$. The same shift
sequence satisfies

$$
\liminf_{m\to\infty}(\tau_{m+1}-\tau_m)>0,
\qquad \limsup_{m\to\infty}\frac{\tau_m}{m}<\infty.
$$

In particular $\tau_m\asymp_\epsilon m$. Choose $d>0$ such that
the consecutive gaps are eventually at least $d$, and retain every
$q$-th shift, where $qd>2r+\epsilon\pi/4$. On the upper half-plane,
$J_\epsilon$ adds an imaginary offset in $(0,\epsilon\pi/4)$.
Consequently the images of the retained circles have disjoint height
intervals. Choosing one actual zero in each produces **distinct**
zeros $w_m$ of the same $\xi_{-\epsilon}$ with

$$
\Im w_m\asymp_\epsilon m,\qquad
\Re w_m=\frac\epsilon4\log(\Im w_m)+O_\epsilon(1).
\tag{NH4}
$$

This uses the source's shift-density information, not merely the
existence of infinitely many zeros. The selected preimages stay in
one fixed bounded real strip, and $\Im J_\epsilon(s)=\Im s+O_\epsilon(1)$,
which proves the real-part statement in (NH4).

### A necessary absolute-budget condition, including equality

Write $\kappa=\epsilon L/4$. Equations (NH2) and (NH4) imply, for
all sufficiently large $m$,

$$
|\widehat F_A(w_m)|\asymp_{A,\epsilon}m^{\kappa-2}.
\tag{NH5}
$$

The constants are positive because $(1+L)/L^2>0$ and
$A^{\Re w_m-1}\asymp_{A,\epsilon}(\Im w_m)^\kappa$.
Hence, counting the actual deformed zeros with multiplicities,

$$
\boxed{
\epsilon\log A\ge4
\quad\Longrightarrow\quad
\sum_{\substack{\xi_{-\epsilon}(w)=0\\\Im w>0}}
 |\widehat F_A(w)|=\infty.}
\tag{NH6}
$$

At equality the selected subseries dominates the harmonic series;
for larger $\epsilon L$ it dominates a divergent power series.
Thus $\epsilon\log A<4$ is a **necessary** condition for this
principal-continued, complete-weight, absolute full-spectrum
transport. For $\epsilon\log A<4$, (NH5) makes this particular
selected subseries converge, but establishes no convergence or
uniform bound for the rest of the deformed spectrum.

The conclusion is about absolute cost at one fixed negative heat
time. It proves neither signed divergence nor a failure of Robin or
RH, and does not exclude transports that retain cancellation or use
additional comparison terms. Such a route still needs an all-height
identity and a paid signed error returning to the original zeros,
their real parts and multiplicities, the original elementary
correction and the strict core at the same $N$. No changing heat time
per zero, finite-spectrum truncation or unproved positive-time
certificate is used to discharge that obligation.

## The subcritical full-spectrum absolute boundary

The necessary condition (NH6) has a converse for every fixed $A>1$
and fixed $\epsilon>0$. The additional step is a uniform right-half-plane
comparison, not a use of Dobner's Theorem 4 outside its stated
$|\Re s|\le C(\Im s)^{1/4}$ range. Reuse his exact negative-heat
convolution (9), the Riemann completion, and the already retained
(NH1)–(NH6). The [DLMF digamma expansion (5.11.2)](https://dlmf.nist.gov/5.11#E2)
is used in its fixed sector $|\arg z|\le\pi/2$.
These are `literature-attested` inputs; the uniform comparison and
combined convergence boundary below are `repo-derived` paper-level
applications, with no mathematical-priority or Lean-certification claim.

### A uniform comparison on the entire right half-plane

Write

$$
\gamma(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2),\qquad
c=\epsilon/4,\qquad
J_\epsilon(s)=s+c\operatorname{Log}(s/(2\pi)),
$$

$$
\gamma_{-\epsilon}(s)=\gamma(s)
 \exp((s-J_\epsilon(s))^2/\epsilon).
$$

For fixed $\epsilon>0$, the comparison is

$$
\boxed{\frac{\xi_{-\epsilon}(J_\epsilon(s))}
 {\gamma_{-\epsilon}(s)}
 =D_\epsilon(s)+O_\epsilon(|s|^{-1}),
 \qquad \Re s\ge2,\quad |s|\longrightarrow\infty.}
\tag{NH7}
$$

Uniformity includes arbitrarily large $\Re s$, both ordinate signs,
and the real axis. It is not uniform in $\epsilon$ as $\epsilon\to0$.

Here is the required interface proof. The DLMF expansion gives uniformly
in this half-plane

$$
\frac{\gamma'}{\gamma}(s)
=\frac1s+\frac1{s-1}-\frac12\log\pi
 +\frac12\frac{\Gamma'}{\Gamma}(s/2)
=\frac12\operatorname{Log}(s/(2\pi))+O(|s|^{-1}).
$$

Its imaginary part is bounded on the whole half-plane: the principal
argument is bounded, and the remaining bounded part is covered by
continuity on a compact set. Consequently, for an absolute $M$ and
all real $v$,

$$
\left|\frac{\gamma(s+iv)}{\gamma(s)}\right|\le e^{M|v|}.
$$

Set

$$
R_s(v)=\frac{\gamma(s+iv)}{\gamma(s)}
 \exp\!\left(-\frac{iv}{2}\operatorname{Log}(s/(2\pi))\right),
\qquad r=|s|.
$$

Then $|R_s(v)|\le e^{(M+\pi/4)|v|}$ for all $v$. Integrating the
logarithmic derivative along the vertical segment, for
$|v|\le r^{1/4}$ and large $r$, gives

$$
|R_s(v)-1|\ll\frac{|v|+v^2}{r}.
$$

Indeed, $|s+iu|\ge r/2$ on that segment and
$|\operatorname{Log}(s+iu)-\operatorname{Log}s|\le2|u|/r$.
The integrated exponent is $O((|v|+v^2)/r)=o(1)$ uniformly on this
range. No bounded-real-part Stirling estimate is used at an unbounded
real part.

In Dobner's (9), shift the vertical contour to $\Re z=\Re s$ and
write $z=s+iv$. For each fixed $s$ this is a finite contour shift;
the Gaussian and the usual vertical decay kill the horizontal ends.
After division by $\gamma_{-\epsilon}(s)$ the exact identity is

$$
\frac{\xi_{-\epsilon}(J_\epsilon(s))}{\gamma_{-\epsilon}(s)}
=\frac1{\sqrt{\pi\epsilon}}\int_{\mathbb R}
 e^{-v^2/\epsilon}R_s(v)\zeta(s+iv)\,dv.
\tag{NH8}
$$

Replacing $R_s$ by $1$ gives exactly $D_\epsilon(s)$ by the Gaussian
Fourier integral and the absolutely convergent Dirichlet series.
On $\Re s\ge2$, $|\zeta(s+iv)|\le\zeta(2)$. The local difference
therefore has integral $O_\epsilon(r^{-1})$. On $|v|>r^{1/4}$ the
uniform exponential bound for $R_s$ gives
$O_\epsilon(\exp(-r^{1/2}/(2\epsilon)))=o_\epsilon(r^{-1})$.
This proves (NH7), without estimating every Dirichlet term separately.

### Every sufficiently high zero lies in a logarithmic region

On $\Re s\ge2$,
$|D_\epsilon(s)-1|\le\zeta(2)-1<1$.
The completion $\gamma_{-\epsilon}$ is nonzero there, so (NH7) shows
that $\xi_{-\epsilon}(J_\epsilon(s))\ne0$ for all sufficiently large
$|s|$ in this entire half-plane.

To cover the rightmost region, let $w$ have sufficiently large modulus
and satisfy
$\Re w\ge c\log(|w|/(2\pi))+3$.
Put $s_0=w-c\operatorname{Log}(w/(2\pi))$.
On $|s-s_0|=1/2$ one has $\Re s\ge5/2$ and

$$
J_\epsilon(s)-w=(s-s_0)
 +c[\operatorname{Log}(s/(2\pi))-
       \operatorname{Log}(w/(2\pi))].
$$

The second term is $O_\epsilon(\log|w|/|w|)<1/2$.
The logarithms and the intervening segments stay in the right
half-plane. Rouché's theorem gives a preimage $s$ inside the circle;
it satisfies $\Re s\ge2$ and $|s|\asymp|w|$.
Thus there is no such zero $w$. Apply the same argument to $1-w$ using
$\xi_{-\epsilon}(1-w)=\xi_{-\epsilon}(w)$.
Together these bounds imply, for every zero of sufficiently large
modulus,
$|\Re w|\le c\log|w|+O_\epsilon(1)$.
This forces $|\Im w|\to\infty$ with $|w|$ and then gives

$$
\boxed{1-c\log y-O_\epsilon(1)
 \le\Re w\le c\log y+O_\epsilon(1),
 \qquad y=\Im w\longrightarrow+\infty.}
\tag{NH9}
$$

All actual zeros are covered; this is not the lower-density subsequence
in (NH4). To replace $|w|$ by $y$, note that the bound on $|\Re w|$
precludes $|\Re w|\ge|\Im w|$ at arbitrarily large modulus, and hence
$|w|\le\sqrt2\,|\Im w|$ eventually.

### Count the whole spectrum and use the complete original coefficient

The original Fourier kernel $\Phi$ in Dobner's (2) is positive for
$u\ge0$: each summand has the positive factor
$2\pi n^2e^{4u}-3$. Evenness gives positivity on the whole real line.
For $|s-1/2|\le R$, its exact Fourier representation implies

$$
|\xi_{-\epsilon}(s)|
\le\int_{\mathbb R}\Phi(u)e^{2R|u|}\,du
\le2\xi_0(1/2+R),
\qquad \xi_{-\epsilon}(1/2)>0.
$$

Classical real Stirling growth gives a logarithm
$O(R\log(R+2))$ for the upper bound. Jensen's zero-count theorem,
applied at $1/2$ with radii $R$ and $2R$, therefore gives
$O_\epsilon(R\log(R+2))$ zeros in the disk, counted with multiplicities.
Together with (NH9), this gives the complete height count

$$
N_\epsilon(T)=\#\{w:\xi_{-\epsilon}(w)=0,\ 0<\Im w\le T\}
\ll_\epsilon T\log(T+2).
\tag{NH10}
$$

The bounded-height exceptions are finite by (NH9) and analyticity.
This step reuses the standard Jensen theorem, not an original-zeta
zero count applied to a different function.

Fix $A>1$ as well, write $L=\log A$ and $\kappa=\epsilon L/4$.
The retained complete-weight asymptotic (NH2), with (NH9), now gives
for every sufficiently high actual zero

$$
|\widehat F_A(w)|\ll_{A,\epsilon} (\Im w)^{\kappa-2}.
$$

For $\kappa<1$, the mass in a dyadic height band is at most
$O_{A,\epsilon}(j2^{j(\kappa-1)})$ by (NH10), and these bounds sum.
Thus the converse to (NH6) is

$$
\boxed{\sum_{\substack{\xi_{-\epsilon}(w)=0\\\Im w>0}}
 |\widehat F_A(w)|<\infty
 \quad\Longleftrightarrow\quad \epsilon\log A<4,
 \qquad A>1,\quad\epsilon>0.}
\tag{NH11}
$$

Every zero has its actual real part and multiplicity, and all positive
heights are retained. (NH6) supplies divergence at and above the
boundary; (NH7)–(NH10) supply full-spectrum convergence below it.
The tail below the boundary is
$O_{A,\epsilon}(T^{\kappa-1}\log(T+2))$ as $T\to\infty$,
with fixed parameters. No uniform allowance as $\epsilon\to0$ or
$\epsilon\log A\to4$ is asserted.

This determines the absolute convergence domain of the particular
continued complete-weight deformation. It provides no numerical
Robin budget, signed transport identity, or comparison error returning
to the original zero multiset. The same selected integer $N$,
$A=\log N>(7/2)10^{46}$, the original $F_A$, positive elementary
correction and strict core remain in the unproved target (G9).
In particular, absolute convergence of the deformed trace does not
prove its signed upper bound or RH.

## A joint small-negative-time comparison of the complete signed trace

The fixed-parameter convergence in (NH11) can be supplemented with a
quantitative comparison to the original trace. Reuse (NH8), its global
vertical ratio bound, the principal continuation (NH1), and the
all-spectrum count and convergence (NH9)–(NH11). The new interface is
uniform in the arithmetic clock and in small negative heat time; no
individual zero trajectories or zero-gap bounds are required.

Write $H_\epsilon=\xi_{-\epsilon}'/\xi_{-\epsilon}$, with $H_0$ for
the original completion. Define the full real trace

$$
Z_\epsilon(A)=\sum_{\xi_{-\epsilon}(w)=0}\widehat F_A(w).
$$

All zeros here are nonreal: positivity of the original Fourier kernel
makes $\xi_{-\epsilon}(x)>0$ for every real $x$. The trace includes both
ordinate signs and every multiplicity. At $\epsilon=0$ it is precisely
$Z_{\rm orig}(A)$ from (G9). The branch continuation is used for deformed
zeros with real part beyond $1$; their coefficients are not replaced
by convergent original integrals there.

There are absolute constants $\epsilon_0>0$ and $C<\infty$ such that

$$
\boxed{|Z_\epsilon(A)-Z_{\rm orig}(A)|\le C\epsilon A^2,
\quad A\ge e^2,\quad 0<\epsilon\le\epsilon_0,
\quad \epsilon\log A\le1.}
\tag{NH12}
$$

This is a `repo-derived` paper-level application of the retained
convolution and spectral interfaces, together with the standard Cauchy,
Hadamard and argument-principle theorems. It does not assert mathematical
priority, Lean certification, a numerical value of $C$ or
$\epsilon_0$, or a signed Robin upper bound.

### Center the small-time error before taking a logarithmic derivative

Keep $J_\epsilon,\gamma_{-\epsilon},R_s$ from (NH7)–(NH8), and set

$$
U_\epsilon(s)=
 \frac{\xi_{-\epsilon}(J_\epsilon(s))}{\gamma_{-\epsilon}(s)}.
$$

For $\Re s\ge2$, (NH8) gives the exact Gaussian average of
$R_s(v)\zeta(s+iv)$. The retained log-Gamma estimates imply that the
first two $v$ derivatives of this product are bounded uniformly for
$|v|\le1$ and $\Re s\ge2$. To see the needed uniformity, use

$$
\partial_v\log R_s(v)
=i\left[\frac{\gamma'}\gamma(s+iv)
 -\tfrac12\operatorname{Log}(s/(2\pi))\right].
$$

The bracket and its $v$ derivative are bounded there. The DLMF
sector estimate supplies the large-$|s|$ bound, Cauchy's derivative
estimate supplies its derivative, and the remaining compact region
has no Gamma pole or zero. The series for $\zeta,\zeta',\zeta''$ are
uniformly absolutely convergent in $\Re s\ge2$.

Taylor-expand the product at $v=0$ and subtract its linear term.
The centered Gaussian integrates that linear term to zero, while its
second moment is $\epsilon/2$. On $|v|>1$, the retained
$e^{(M+\pi/4)|v|}$ envelope pays the whole tail by $O(\epsilon)$ for
$0<\epsilon\le1/2$, including the subtracted affine term. Hence

$$
U_\epsilon(s)=\zeta(s)+O(\epsilon)
\quad(\Re s\ge2),
\tag{NH13}
$$

with an absolute constant. This improves the parameter dependence
needed here; (NH7)'s fixed-$\epsilon$ height estimate is not assigned
a uniform constant without proof.

Since $|\zeta(s)|\ge2-\zeta(2)>0$, choose an absolute
$\epsilon_0\le1/2$ small enough that $U_\epsilon$ is bounded away
from zero on the entire half-plane. On $\Re s=3$, Cauchy's estimate
on radius-$1/2$ disks also gives $U_\epsilon'-\zeta'=O(\epsilon)$.
The denominators are now paid, so
$U_\epsilon'/U_\epsilon-\zeta'/\zeta=O(\epsilon)$.

The exact normalization obeys

$$
\frac{\gamma_{-\epsilon}'}{\gamma_{-\epsilon}}(s)
=\frac{\gamma'}\gamma(s)
 +\frac\epsilon8\frac{\operatorname{Log}(s/(2\pi))}{s}.
$$

Consequently, on the whole line $\Re s=3$,

$$
K_\epsilon(s):=H_\epsilon(J_\epsilon(s))J_\epsilon'(s)
=H_0(s)+O(\epsilon),
\qquad |H_0(s)|\ll\log(|s|+2).
\tag{NH14}
$$

Both bounds have absolute constants. No function-value estimate is
substituted for a logarithmic-derivative estimate without this step.

### Transport the complete coefficient on these curves

Differentiating the exact (NH1), including its exponential-integral
part, gives

$$
\widehat F_A'(z)=A^{z-1}
 \left[\frac1{z(1-z)}-\frac1{Lz^2}\right],\qquad L=\log A.
\tag{NH15}
$$

This derivative is single-valued away from $0,1$; the original weight
itself still has its branch cut. Put $s=3+iy$, $r=|s|$,
$\kappa=\epsilon L/4\le1/4$, and

$$
Q_\epsilon(s)=\widehat F_A(J_\epsilon(s))
             +\widehat F_A(1-J_\epsilon(s)).
$$

On the segments from $s$ to $J_\epsilon(s)$ and their reflections,
$|z|,|1-z|\asymp r$. They remain respectively in the right and left
half-planes, and the first segment has the same ordinate sign at both
ends. Its real part is at most $3+(\epsilon/4)\max(\log(r/(2\pi)),0)$.
For bounded $r$, any analogous reflected increase is bounded by
$\epsilon L\le1$. Thus (NH15) gives

$$
|Q_\epsilon(s)-Q_0(s)|
 \ll\epsilon A^2\log(r+2)r^{\kappa-2}.
$$

One also has $|Q_0(s)|\ll A^2r^{-2}$ uniformly for $A\ge e^2$.
This full-coefficient bound can be obtained from (NH15) without losing
its cancellation: integrate from $3+iy$ to the corresponding imaginary
infinity, where (NH2) gives zero, and integrate $e^{iLt}$ once by
parts. The rational bracket is $O((1+t^2)^{-1})$ and its derivative
is $O((1+|t|^3)^{-1})$; $L\ge2$ pays the integration factor.
Use the same calculation on $-2-iy$, whose exponential factor is
$A^{-3}$. Each ordinate sign is treated on its own branch; at $y=0$
take the one-sided limits. It follows that

$$
\begin{aligned}
|Q_0(s)|&\ll A^2r^{-2},\\
|Q_\epsilon(s)|&\ll A^2\log(r+2)r^{\kappa-2},\\
|Q_\epsilon(s)-Q_0(s)|
 &\ll\epsilon A^2\log(r+2)r^{\kappa-2}.
\end{aligned}
\tag{NH16}
$$

No leading-term replacement of $\widehat F_A$ is used.

### The whole trace has an exact contour, cut and pole balance

Let $\Gamma_\epsilon$ be $J_\epsilon(3+i\mathbb R)$, oriented upward,
and put $b_\epsilon=J_\epsilon(3)$. The curve and its reflection enclose
all zeros. For completeness, $J_\epsilon$ is injective on $\Re s>2$:
the real part of

$$
\frac{J_\epsilon(s_1)-J_\epsilon(s_2)}{s_1-s_2}
=1+\frac\epsilon4\int_0^1
 \frac{dt}{s_2+t(s_1-s_2)}
$$

is positive. Its boundary line maps to a graph, since
$\Im J_\epsilon(b+iy)=y+(\epsilon/4)\arctan(y/b)$ is strictly
increasing and onto. Properness at infinity then identifies the
half-plane image with the region to the right of that graph.
By (NH13) there are no zeros in this image. The reflected exterior
is zero-free by the functional equation. In particular all zeros lie
between $\Gamma_\epsilon$ and $1-\Gamma_\epsilon$.

Use the argument principle in this intervening region, slit along
$[1,b_\epsilon]$ and with the pole at $0$ accounted for. The already
cited [DLMF (6.2.4)](https://dlmf.nist.gov/6.2#E4),
$E_1(z)=\operatorname{Ein}(z)-\operatorname{Log}z-\gamma$, shows

$$
\widehat F_A(x+i0)-\widehat F_A(x-i0)=2\pi i\quad(x>1),
\qquad \operatorname{Res}_{z=0}\widehat F_A(z)=\frac1{AL}.
$$

The upper side of the slit is traversed from $1$ to $b_\epsilon$;
its contribution is therefore
$\log(\xi_{-\epsilon}(b_\epsilon)/\xi_{-\epsilon}(1))$.
The logarithms here are real logarithms of positive values.
The circle at the logarithmic branch point $1$ tends to zero.
Reflection changes $H_\epsilon(1-z)$ to $-H_\epsilon(z)$,
so the two exterior curves combine into the exact balance

$$
\boxed{
Z_\epsilon(A)=\frac1{2\pi i}
 \int_{3-i\infty}^{3+i\infty}Q_\epsilon(s)K_\epsilon(s)\,ds
 +\log\frac{\xi_{-\epsilon}(b_\epsilon)}{\xi_{-\epsilon}(1)}
 -\frac{H_\epsilon(0)}{AL}.}
\tag{NH17}
$$

The two integral halves use the corresponding principal boundary
values at the real crossing; the integral is absolutely convergent
by (NH14)–(NH16). Both ordinate signs and all multiplicities remain.
At $\epsilon=0$ this is the identical contour balance for
$Z_{\rm orig}$, not a different kernel or another maximizing integer.

The infinite-contour limit also needs its horizontal ends paid.
The retained Fourier growth and a positive lower bound at $1/2$
give the (NH10) disk/height counts uniformly for
$0\le\epsilon\le\epsilon_0$; the lower bound may use
$\xi_{-\epsilon_0}(1/2)>0$. In each large dyadic interval choose
heights whose unit neighborhoods contain $O(\log T)$ zeros and whose
distance from every zero ordinate is at least $c/\log T$.
These heights exist by averaging the complete count and removing
intervals of that radius with sufficiently small $c$.

The standard genus-one Hadamard logarithmic derivative is

$$
H_\epsilon(z)=B_\epsilon+
 \sum_w\left(\frac1{z-w}+\frac1w\right).
$$

Its finite part at these heights is $O(T\log T)$: only
$O(\log T)$ zeros have ordinate distance below $1$, their reciprocals
cost $O(\log^2T)$, and the other $O(T\log T)$ terms have distance
at least $1$. The $1/w$ terms cost $O(\log^2T)$, and the
$|w|>4T$ tail costs $O(\log T)$ by the complete count.
Here $|z|\asymp T$ on the horizontal ends, and the endpoints' real
width is $O(\log T)$. The complete-coefficient estimate (NH2) therefore
pays these ends by $O_{A,\epsilon}(T^{\kappa-1}\log^2T)\to0$.
The Hadamard theorem is used for the deformed entire function itself;
no original-zeta count or simple-zero assumption is imported.
This justifies (NH17) over the full spectrum, including collisions.

### Pay the signed trace difference on the same arithmetic clock

Subtract (NH17) at zero heat time. Equations (NH14)–(NH16) give

$$
\left|\frac1{2\pi i}\int
 [Q_\epsilon K_\epsilon-Q_0H_0],ds\right|
\ll\epsilon A^2\int_{\mathbb R}
 |3+iy|^{\kappa-2}\log^2(|3+iy|+2)\,dy
\ll\epsilon A^2,
$$

uniformly for $\kappa\le1/4$. The exact slit and pole differences
are $O(\epsilon)$ as well. Indeed, $b_\epsilon-3=O(\epsilon)$,
and the Fourier representation has uniformly bounded $x$ and
$\epsilon$ derivatives on the fixed real compact set $0\le x\le3$,
$0\le\epsilon\le\epsilon_0$. Positivity bounds its denominators away
from zero there. The required moments are finite by the original
super-exponential kernel decay. Hence the real logarithm difference
and $H_\epsilon(0)-H_0(0)$ are $O(\epsilon)$; $1/(AL)\le1$.
This proves (NH12), with every contour correction retained.

For one common heat time at each $A$, choose

$$
\epsilon(A)=\min(\epsilon_0/2,A^{-3}).
$$

It satisfies all the preceding hypotheses for $A\ge e^2$. Using the
unchanged positive elementary term $r_A$ from (G9), (NH12) gives

$$
\boxed{-\sqrt A L I_\psi(A)
=\sqrt A L Z_{\epsilon(A)}(A)+r_A
 +O\!\left(LA^{-1/2}\right).}
\tag{NH18}
$$

The implicit constant is independent of $A$. The same selected
$N$ and $A=\log N>(7/2)10^{46}$ remain the source, and the original
zero real parts, multiplicities and infinite height range are paid
through the complete comparison. The time depends on the one
arithmetic clock, never on individual zeros. No uniform fixed negative
time is used as $A\to\infty$.

The comparison provides no upper bound for the signed main trace
$\sqrt A L Z_{\epsilon(A)}(A)$. In particular its absolute convergence
and its zero-free exterior do not establish the Robin budget
$\mathcal E(L)$. The constants have not been numerically certified
against the selected finite clock, so an $o(1)$ comparison alone is
not an exact finite Robin certificate. The original strict core and
positive $r_A$ still require enough signed slack.

## Project supplement: a uniform selected-source interval through 4.03e46

This is a project derivation from the named premises below, extending
(GL4) on one additional interval. The interval choice and rational
enclosures are project calculations, not results attributed to Nicolas's
manuscript or the other cited papers. This is a conditional ordinary
proof and application, without a literature-priority, Lean-certification,
or all-integer finite-verification claim.

### Keep the selected integer, exact clock and source premises

Suppose Robin's strict inequality fails at some integer above 5040.
By the [Caveney–Nicolas–Sondow reduction](../Arith/caveney2012sacaga.md#which-potentially-critical-robin-source-is-covered),
Theorems 4(ii) and 5(iii), select the **same least global maximizer**
$N>5040$ of $G(n)=\sigma(n)/(n\log\log n)$. Put

$$
A=\log N,\qquad L=\log A,\qquad T=\sqrt A L,\qquad
W(n)=\log\frac{\sigma(n)}n,\qquad \lambda=\frac1{AL}.
$$

The selected level is at least $e^\gamma$, so
$\Delta(N)=\gamma+\log L-W(N)\le0$. This $N$ is not the least
counterexample. Reuse the finite ladder ending in (GL4), with its
[Axler finite-stop premise](../notes/axler2023robin.md) and its cited
zero-free and density inputs, to obtain $A>(7/2)10^{46}$.

For comparison, at an arbitrary integer $n>5040$ use its own
$A=\log n$, $L=\log A$ and $\lambda=1/(AL)$, and define
$\Delta(n)=\gamma+\log L-W(n)$. Here primes and positive powers
are used in $P_{\rm pp}$, and the pressure maximum is over integers:

$$
\begin{aligned}
M(\lambda)&=\max_{m\in\mathbb Z_{\ge1}}\{W(m)-\lambda\log m\},&
d_n&=M(\lambda)-W(n)+\lambda A\ge0,\\
P_{\rm pp}(A)&=\sum_{p^j\le A}\frac1{jp^j},&
R(A)&=P_{\rm pp}(A)-\lambda\psi(A)-M(\lambda),\\
I_\psi(A)&=\int_A^\infty(\psi(t)-t)
                  \frac{1+\log t}{t^2\log^2t}\,dt.
\end{aligned}
$$

The existing pressure and tail identities give
$\Delta(n)=I_\psi(A)+R(A)+d_n$; $d_n$ remains in this all-integer
identity. At the selected $N$ alone, the
[same-source transport](../Analytic/polak2026finiterobinca.md#application-at-the-same-critical-source-and-clock)
gives $d_N=0$ and $R(A)=D^*(A)$, hence (G1). Its premises are explicit:
CNS Fact 1 and GA2 make $N$ proper, so $N/p\ge4>e$ for deletion;
[Mantovanelli's archived direct bridge](../Analytic/mantovanelli2026primeworkload.md#the-existing-prime-local-bridge)
at the exact price $\lambda$ gives the event-free CA optimizer;
the existing unrestricted-exponent
[SevenSmooth exclusion](../../Blueprint/D5/S3/Arith/Robin/SevenSmooth.md)
rules out support index $k\le4$; and
[Kalyabin's Theorem 2 endpoint conditions](../Analytic/kalyabin2026maximalgronwall.md)
give $P=P^+(N)<A<P^+$ and exponent one at $P$.
Thus primes $p\le A$ are exactly the actual support, every actual
exponent attains Polak's full-support minimum over $a\ge1$, and his
Proposition 6 has $z(N,A)=B_2(N,A)=0$. There is no transfer of this
zero defect to arbitrary integers.

Reuse (G6)–(G7), including Nicolas's effective Theorem 1.3 branch
$6.78$, whose exact $N^{(0)}$ threshold is paid above. The primorial
cutoff $x$, support endpoint $P$ and clock $A$ stay distinct: (G2)–(G5)
pay the absent-prime suffix by GA2 and use $\Sigma(N)=Z(N)$ from CA;
they do not assume common maximizers of $\Phi$ and $\Sigma$.

The analytic inputs are the full classical explicit formula and its
endpoint-inclusive Stieltjes identities, [Dusart v1](https://arxiv.org/pdf/1002.0442v1)
Theorem 5.2 and Proposition 3.2,
[Platt–Trudgian's verification through height $3000175332800$](https://arxiv.org/abs/2004.09765v1),
and the Hasanalizade–Shen–Wong full zero count used in
[(F3) and (Z4) of the Polak note](../Analytic/polak2026finiterobinca.md#reusing-the-complete-residual-envelope).
Keep $H=3\cdot10^{12}$, $c_0=2+\gamma-\log(4\pi)<0.05$ and
$S_2(H)=\sum_{\Im\rho>H}m_\rho/(\Im\rho)^2<1.48\cdot10^{-12}$.
The preceding project derivations (GE1)–(GE4), (GH1), (GJ1)–(GJ2)
and (GK1)–(GK6) are used with exactly these premises.
The cited finite Robin and zero-verification computations, analytic
proofs and density-table computations are not rerun here. The
Mantovanelli, Kalyabin, Polak and Nicolas inputs retain their stated
preprint/archive status; no complete independent primary-proof audit
or fresh SevenSmooth compilation is asserted. Polak's separate huge
finite sweep is not a premise of the added interval.

### Uniform arithmetic and Gamma enclosures

Assume, for contradiction, that the same selected clock satisfies

$$
\frac72\,10^{46}<A\le\frac{403}{100}\,10^{46},\qquad
\alpha=\frac{73}{50}\,10^{23}+\frac12
       =\frac{292000000000000000000001}{2}.
\tag{GM1}
$$

Use the whole law $C\sim\operatorname{Gamma}(\text{shape }\alpha,
\text{rate }\alpha)$, not scale $\alpha$. Its mean is one,
$\mathbb E(C-1)^2=1/\alpha$ and
$M_1=\mathbb EC^{-1}=\alpha/(\alpha-1)$. The shape is noninteger
and at least $4$, as required in (GK6). With the complete coefficient
$F_A(s)=s^{-1}\int_A^\infty u^{s-2}(1+\log u)/\log^2u\,du$, put

$$
H_\alpha(s)=\frac{\Gamma(\alpha+s-1)}
 {\Gamma(\alpha)\alpha^{s-1}},\qquad
Z_\alpha(A)=\sum_\rho m_\rho H_\alpha(\rho)F_A(\rho).
$$

Every actual nontrivial zero, both ordinate signs and all multiplicities
are included. The preceding absolute-convergence arguments justify this
sum; conjugate pairing makes it real. Criticality is used only for
$|\Im\rho|\le H$; the tail retains every actual $0<\Re\rho<1$.

On the **whole** interval (GM1),

$$
L>107,\qquad 10^{23}<\sqrt A<r:=\frac{251}{125}\,10^{23},\qquad
M_1<\frac{10001}{10000},\qquad
\frac{H^2}{2(\alpha+H)}>\frac{1541}{50}.
\tag{GM2}
$$

Indeed, $\log10>2.3$ and $\log(7/2)>1.25$ give $L>107$;
$r^2=4.032064\cdot10^{46}>4.03\cdot10^{46}$.
The moment and damping bounds are direct rational comparisons at
the fixed $\alpha$, with no sampling of $A$.

Dusart's stronger Theorem 5.2 row is exactly
$k=2$, $\eta_k=0.01$, $x_k=7713133853$. It applies to **every**
$t\ge A$ in (GM1). Proposition 3.2 includes all higher prime powers,
so the decreasing right side gives

$$
\begin{aligned}
\eta_0(A)&:=\sup_{t\ge A}\frac{|\psi(t)-t|}{t}\\
&\le\frac{0.01}{L^2}+1.00007A^{-1/2}+1.78A^{-2/3}\\
&<\frac{0.01}{107^2}+\frac{1.00007}{10^{23}}
                  +\frac{1.78}{10^{30}}<10^{-6}.
\end{aligned}
\tag{GM3}
$$

This stronger constant is used with its own effective threshold;
it is not assigned to the earlier $3.965$ row.

The directed (GK6) and the absolute (GJ2) now give

$$
\begin{aligned}
-T I_\psi(A)\le{}&T Z_\alpha(A)
 +(0.52+2\eta_0(A))\frac{\sqrt A}{\alpha}
 +400\sqrt A e^{-\alpha/60000}+\frac{5M_1}{\sqrt A},\\
T|Z_\alpha(A)|<{}&M_1(1+1/L)
 \left[1.054c_0+2(1.0001)\sqrt A S_2(H)
            e^{-H^2/[2(\alpha+H)]}\right].
\end{aligned}
$$

Centering in (GK6) occurs before splitting the whole Gamma law at
$[0.99,1.01]$. Its regular part uses (GM3) for all $t\ge A$;
its local residual is nonpositive against the positive prime-power
measure, including endpoint atoms. The $c<1$ local part below $A$
uses this sign, not an unprovided prime-error bound below $A$.
All outside scales are paid by (GK5). In particular, $cA<1$ and the
finite endpoint response in (GE3) are retained; (GE4) is used only
as a directed upper bound, not an absolute bound.

For $x>0$, $e^x>\sum_{j=0}^{149}x^j/j!$. Exact rational evaluation
at $x=1541/50$ gives $e^{1541/50}>(121/50)10^{13}$.
Also $\alpha/60000>10^{18}$ and $e^x>x^3/6$ give
$e^{\alpha/60000}>10^{53}$. Substituting these and (GM2)–(GM3)
gives the following complete rational allowances:

| Contribution | Rational upper allowance | Strict outward bound |
|---|---:|---:|
| Verified head with full coefficient remainder | $(10001/10000)(108/107)(1.054)(0.05)$ | $0.0532$ |
| All heights above $H$, both signs | $2(10001/10000)^2(108/107)r(1.48\cdot10^{-12})/[(121/50)10^{13}]$ | $0.0248$ |
| Centered regular and signed local payment | $(0.520002)r/\alpha$ | $0.7152$ |
| Every outside Gamma scale | $400r/10^{53}$ | $9\cdot10^{-28}$ |
| Complete elementary/trivial response, including $cA<1$ | $5(10001/10000)/10^{23}$ | $6\cdot10^{-23}$ |

For clarity, the first three rational allowances are respectively
$142304229/2675000000$,
$25079915230749/1011484375000000$, and
$208832803200000000000000/292000000000000000000001$.
Summing the rational allowances, or their strict outward bounds, yields

$$
\boxed{-T I_\psi(A)<0.79321\quad\text{throughout (GM1)}.}
\tag{GM4}
$$

The damping exponent $t^2/[2(\alpha+t)]$ increases for $t>0$;
the full $S_2(H)$ therefore pays every height above $H$ through infinity.
No tail real part is moved to $1/2$, and no sign or coefficient remainder
is omitted in passing from $T Z_\alpha$ to its absolute upper allowance.

### Transcendental enclosures and the strict core

All decimal constants here denote exact terminating rationals. The
load-bearing logarithms can be enclosed by the convergent positive
series, with $z=(y-1)/(y+1)$ and $1\le y\le2$,

$$
q_m(y)=2\sum_{j=0}^{m-1}\frac{z^{2j+1}}{2j+1},\qquad
0\le\log y-q_m(y)
\le\frac{2z^{2m+1}}{(2m+1)(1-z^2)}.
$$

This follows by integrating the geometric series for $1/(1-z^2)$;
each omitted denominator is at least $2m+1$.
Write any rational $y\ge1$ as $2^k v$, $1\le v<2$, and add
the brackets for $v$ and $k\log2$. With $m=64$ the resulting rational
comparisons give $\log2<0.6931472$, $\log10>2.3$ and
$\log(7/2)>1.25$, as used above. Squaring positive rational endpoints
gives $1.4142135<\sqrt2<1.4142136$.
Positive Taylor prefixes through degree 149 give
$e^{17}>2\cdot10^7$ and $e^{52}>10^{22}$, as well as the damping
comparison used in (GM4). These are analytic enclosures with explicit
remainders or one-sided positive prefixes, not floating-point values.

For the existing core function $\mathcal E$ in (G7), differentiation
gives

$$
\mathcal E'(L)=\frac{(2+\log2)\sqrt2}{L^2}
-\frac{13.56}{L^3}+\frac{2.67}{6}e^{-L/6}
 +\left(L-2+\frac5{2L}+\frac5{L^2}\right)e^{-L/2}>0
\qquad(L\ge26).
$$

The first two terms have sum greater than $(2L-13.56)/L^3>0$;
the other terms are positive. Thus $L>107$ gives
$\mathcal E(L)>\mathcal E(107)$ uniformly. Since $107/6>17$ and
$107/2>52$, the outward enclosures just proved yield

$$
\begin{aligned}
\mathcal E(107)>{}&2(1.4142135)
 -\frac{(2+0.6931472)(1.4142136)}{107}
 +\frac{6.78}{107^2}-2.00014\\
&-\frac{2.67}{2\cdot10^7}
 -\frac{214+5/107}{10^{22}}>0.79328.
\end{aligned}
\tag{GM5}
$$

The last comparison is exact rational arithmetic. Together with (G6),
this is a whole-interval strict lower bound for the core at the same $N$.

### Contradiction and remaining boundary

By (G1), (GM4) and (GM5),

$$
\boxed{T\Delta(N)=T I_\psi(A)+T D^*(A)
 >0.79328-0.79321=\frac7{100000}>0
 \quad\text{throughout (GM1)}.}
\tag{GM6}
$$

This contradicts the selected source's $\Delta(N)\le0$.
Together with (GL4), it proves the conditional restriction
$\log N>(403/100)10^{46}$ for the same least global maximizer.
The open lower endpoint is supplied by (GL4), and the upper endpoint
is included by the uniform enclosures; there is no uncovered clock.

This excludes a selected-source interval, not every integer below
$\exp((403/100)10^{46})$, and gives no least-counterexample bound.
For arbitrary $n$ the exact $d_n$ remains. At surviving selected clocks,
the full signed requirement (G9), with its positive elementary
correction, remains unpaid. A substantive formal frontier is the
directed centered-Gamma transport (GK6), including the endpoint atoms,
whole mean-one law and $cA<1$ branch; scalar wrappers of the rational
budget do not close it. No such formal theorem is supplied here.

## Project application: every integer on the same finite clock interval

The existing effective reserve supplies a stronger quantifier on (GM1).
This application combines (GM4) with
[FIB §§249–250, especially (250.6)](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md#250-无穷远锚定将有效导数预算变为点值间隔).
It is a conditional ordinary derivation from those project sources,
without a new numerical endpoint, literature-priority claim or Lean
certification. Keep the unrestricted pressure over **all** positive
integers, including one, and the actual $R(A)$ and $d_n$ defined above.

Let $n$ be **any integer** such that

$$
\frac72\,10^{46}<A=\log n\le\frac{403}{100}\,10^{46},\qquad
L=\log A,\qquad T=\sqrt A L.
\tag{GAI1}
$$

Retain the classical prime-power pressure and tail identities and all
the analytic suppliers used in (GE1)–(GE4), (GH1), (GJ1)–(GJ2) and
(GK1)–(GK6), with the explicit Dusart inputs, finite zero criticality
through $H=3\cdot10^{12}$, $c_0<0.05$ and the complete
$S_2(H)<1.48\cdot10^{-12}$ enclosure. These are the same full Gamma,
centering, dilation, convergence and actual-zero-multiset premises
stated above. The reserve also uses Dusart v1 Theorem 5.2's precise row
$(k,\eta_k,x_k)=(2,1/5,3594641)$ from FIB §249.
The source proofs and computations remain named external or
project-level analytic inputs; their complete primary verification is
not supplied by this application.

### The signed estimate does not require source selection

Although (GM1) was first introduced inside a selected-source
contradiction, its analytic estimate (GM4) holds for every real $A$
in that interval. Indeed, (GM2) is uniform arithmetic; the stronger
Dusart row $(2,0.01,7713133853)$ and Proposition 3.2 give (GM3)
for every $t\ge A$. The centered directed comparison (GK6), including
the endpoint atoms and all outside Gamma scales, and the complete
zero-response bound (GJ2) therefore give the displayed five allowances
for each such $A$. Their sum is strictly less than $0.79321$.
Neither comparison uses a CA optimizer, CNS selection, properness,
$d_n=0$ or (GM5). All actual zeros above $H$ retain their real parts,
both ordinate signs and multiplicities. Consequently

$$
-T I_\psi(A)<\frac{79321}{100000}
\quad\text{for every real }A\text{ in (GAI1)}.
\tag{GAI2}
$$

The open lower endpoint and included upper endpoint are exactly those
of (GM1); no extension below or above them has been made.

### The effective actual reserve pays this same clock

FIB (250.6) applies to the same unrestricted $R(x)$ for every
$x\ge e^{100}$. Its numerical start comes from the explicit Dusart
row and the event-safe derivative comparison in §249. The boundary
condition at infinity is paid by §93.2's finite reserve bound
$0\le R(x)\le5x^{-2/3}+2/x+1/[2(\sqrt x-1)]\to0$.
It does not require an unspecified start for the asymptotic reserve
expansion, or the sign of the common tail that cancels in (250.1).
At $x=A$, (GM2) gives $L>107>100$, hence

$$
T R(A)>2(\sqrt2-1)
 -\frac{2(\sqrt2-1)+\sqrt2\log2}{L}
 +\frac{L}{(L+2)^3}.
\tag{GAI3}
$$

The bracket being subtracted is positive. Thus replacing $L>107$
by $107$ gives a valid lower bound. Use the strict rational enclosures

$$
\rho_-:=\frac{2828427}{2000000}<\sqrt2
 <\rho_+:=\frac{1767767}{1250000},\qquad
\log2<\ell_+:=\frac{2166085}{3125000}.
$$

The root inequalities follow by exact squaring; the logarithm bound
follows by the positive series
$\log2=2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)$ with its explicit
geometric remainder. Taking the lower root in the positive term and
the upper root and logarithm in the subtracted bracket yields

$$
\begin{aligned}
T R(A)&>Q+\frac{L}{(L+2)^3},\\
Q&:=2(\rho_--1)
 -\frac{2(\rho_+-1)+\rho_+\ell_+}{107}
 =\frac{67838284064811}{83593750000000}
 >\frac{8115}{10000}.
\end{aligned}
\tag{GAI4}
$$

This preserves the additional positive barrier term. No equality
case at $L=107$ or asymptotic numerical start is being assumed.

### Retain the defect for every integer

Use the exact identity $\Delta(n)=I_\psi(A)+R(A)+d_n$ at this
integer's own clock. Since $T>0$ and $d_n\ge0$, (GAI2) and (GAI4) give

$$
\begin{aligned}
T\Delta(n)
&>\frac{1530885627311}{83593750000000}
  +\frac{L}{(L+2)^3}+T d_n\\
&>\frac{1829}{100000}+T d_n>0.
\end{aligned}
\tag{GAI5}
$$

Thus Robin's strict inequality holds for every integer in (GAI1),
under the stated analytic premises. The defect has not been set to
zero or transferred from a selected source. The known small-clock
case $n=5041$, where $I_\psi(\log5041)+R(\log5041)<-1/200$,
lies outside this interval and still requires its actual defect.

The CNS reduction, properness, exact-price CA bridge, SevenSmooth
exclusion, Kalyabin endpoint conditions, Nicolas's effective $6.78$
branch and absent-prime ladder are not premises of (GAI5).
They remain premises of the earlier argument selecting the least
global maximizer and placing its clock above $(7/2)10^{46}$.
That delivered conditional lower bound, ultimately
$\log N>(403/100)10^{46}$, retains its scope. This application proves
neither a least-counterexample bound nor an all-integer verification
below the interval; Polak's separate huge finite sweep is not used.
The full signed all-integer target beyond this finite interval, its
formal analytic suppliers remain unproved.

## Project application: a seven-eighths ceiling lowers the actual-sample cut

The original full coefficient (M1), estimate (H5) and
“A smaller moving cut from joint density and zero-free support” can be
consumed on the actual first-prime event samples. With the additional
seven-eighths ceiling recorded in the
[OpenAI source interface](../Analytic/openai2026quasirh.md), this gives a
smaller complete remainder at the detector's sample-moment scale. It is a
conditional ordinary application of existing sources, with no new
zero-free theorem or Lean certification.

The extra premise is precisely

$$
\beta\le\frac78\quad\text{for every actual nontrivial zeta zero}.
\tag{ASC1}
$$

Equality remains allowed. The pinned upstream declaration is
[`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean).
Its conclusion is used as an external analytic input; its complete
transitive proof closure has not been compiled or independently certified
here. Project Lean 4.33.0 and upstream Lean 4.34.1 remain distinct. The
stronger conditional completed-probe ceiling in the linked project note
is not used.

### Every event retains its own clock and complete response

Let $\mathcal P_X$ consist of the first-prime events $p$ with
$X\le b_p<3X$, using the largest inclusive optimizer $C_{b_p}$.
Put $A_p=\log C_{b_p}$, $L=\log X$ and $T(x)=\sqrt x\log x$.
The original full-layer and PNT suppliers, as used in the
[event-state construction](../Analytic/mantovanelli2026primeworkload.md),
give, for sufficiently large $X$,

$$
A_p\in[X/2,4X],\qquad m=|\mathcal P_X|\ll X/L.
\tag{ASC2}
$$

All higher and simultaneous layers remain in $C_{b_p}$; $A_p$ is not
identified with the event price $b_p$. Keep the original complete formula
$U_p=-T(A_p)I_\psi(A_p)$ and its elementary correction $r_{A_p}$.
For $H=X^{3/10}$ use the exact split

$$
U_p=V_p(H)+e_p(H),\quad
V_p(H)=T(A_p)\sum_{|\gamma|\le H}m_\rho F_{A_p}(\rho)+r_{A_p},\quad
e_p(H)=T(A_p)\sum_{|\gamma|>H}m_\rho F_{A_p}(\rho).
\tag{ASC3}
$$

These sums range over distinct actual zeros with multiplicity $m_\rho$
exactly once. Both ordinate signs and all actual real parts are retained.
Every zero exactly at $H$ stays in the head. The full pole and trivial-zero
correction stays in $r_{A_p}$.

### Consume the existing density layer at its new endpoint

For $5/8\le\sigma\le7/8$, reuse the existing
Chourasiya–Simonič density supplier with
$d(\sigma)=3(1-\sigma)/(2-\sigma)$. Its inclusive count and exclusive
suffix give

$$
\sum_{\gamma>H,\,\beta\ge\sigma}\frac{m_\rho}{\gamma^2}
\ll H^{d(\sigma)-2}(\log H)^3,
\quad H\ge3\cdot10^{12}.
$$

Under (ASC1), the original layer decomposition, including the full-count
base layer, therefore gives, uniformly for $x\in[X/2,4X]$,

$$
\sum_{|\gamma|>H}\frac{m_\rho x^{\beta-1/2}}{\gamma^2}
\ll \frac{x^{1/8}\log H}{H}
+\log x(\log H)^3\int_{5/8}^{7/8}
 x^{\sigma-1/2}H^{d(\sigma)-2}\,d\sigma.
\tag{ASC4}
$$

Set $f(\sigma)=(\sigma-1/2)\log x+(d(\sigma)-2)\log H$.
Since $d'(\sigma)=-3/(2-\sigma)^2$, $H=X^{3/10}$ gives
$f'(\sigma)\ge(13/45)L+O(1)$ throughout this interval.
For sufficiently large $X$ it is at least $(13/90)L$.
The integral in (ASC4) is thus at most
$90e^{f(7/8)}/(13L)$. Here $d(7/8)=1/3$, so
$e^{f(7/8)}\ll X^{3/8}H^{-5/3}=X^{-1/8}$.
This cancels the displayed outer logarithm. The original complete
coefficient bound (H5), with its remainder retained, yields

$$
|e_p(H)|\ll X^{-7/40}L+X^{-1/8}L^3
\quad\text{for every actual sample }p\in\mathcal P_X.
\tag{ASC5}
$$

### The full sample remainder pays the detector scale

Using (ASC2) and $(a+b)^2\le2a^2+2b^2$ gives

$$
\sum_{p\in\mathcal P_X}|e_p(H)|^2
\ll X^{13/20}L+X^{3/4}L^5
=o\!\left(Q(X)\right),\qquad
Q(X)=\frac{X^{3/4}e^{L^{1/4}/2}}{L^2}.
\tag{ASC6}
$$

Indeed, the quotient is bounded by
$O(X^{-1/10}L^3e^{-L^{1/4}/2}+L^7e^{-L^{1/4}/2})\to0$.
For this exact split, the $1$-Lipschitz map $z\mapsto(z-1/2)_+$ gives

$$
\left|\|(U_p-1/2)_+\|_2-\|(V_p(H)-1/2)_+\|_2\right|
\le\|e(H)\|_2=o(\sqrt{Q(X)}).
\tag{ASC7}
$$

Thus all head-tail cross effects are paid at the norm level, without
decorrelation. Also $\#\{p:|e_p(H)|>\eta\}=o(Q(X))$ for each fixed
$\eta>0$. The new cut is smaller than $X^{5/16}$ by the factor
$X^{-1/80}\to0$, under the additional premise (ASC1).

The complete signed head and a sufficient one-sided actual-sample
occupancy or positive-excess bound remain unpaid. The original signed
Landau suffix (J4) is retained; its stated errors alone do not furnish
this sample-square estimate at $H=X^{3/10}$.
No growing event-dependent selector is inserted into a fixed-parameter
OpenAI correlation theorem. No numerical common starting $X$, transfer
of the $4.03\cdot10^{46}$ global-maximizer bound, least-counterexample
bound, full Robin/RH proof, or official acceptance is supplied.

## Project application: the same actual reserve extends the clock to 4.23

The global complete-response estimates (GK6) and (GJ2), together with
the actual effective reserve (GAI3)–(GAI4), extend the all-integer
interval (GAI1). This is a conditional ordinary application of the same
project sources, without a new zero computation, external zero ceiling,
numerical reserve-asymptotic start or Lean certification.

Let $n$ be any integer with its own clock

$$
\frac72\,10^{46}<A=\log n\le\frac{423}{100}\,10^{46},
\qquad L=\log A,\qquad T=\sqrt A L.
\tag{GAJ1}
$$

Retain all the analytic premises of the preceding effective-reserve
application: unrestricted pressure and tail identities, the full
classical explicit formula, endpoint-inclusive Stieltjes conventions,
convergence and PNT inputs, the complete Gamma product and whole-law
moments, and all elementary responses, including scales with $cA<1$.
The exact Dusart v1 Theorem 5.2 rows remain
$(2,0.01,7713133853)$ for the global error and
$(2,1/5,3594641)$ for the reserve, with Proposition 3.2's full
higher-prime-power correction and the coarse $k=0$ bound.
Keep criticality through $H=3\cdot10^{12}$, the positive reciprocal
identity $c_0<0.05$ and the complete $S_2(H)<1.48\cdot10^{-12}$.
The actual reserve remains the unrestricted one over all positive
integers, including one, from FIB §§249–250 and its finite §93.2
anchor. These source proofs and computations remain named analytic
premises; their complete primary certification is not supplied here.

### Evaluate the global formulas at the larger endpoint

Keep the identical noninteger shape and rate

$$
\alpha=\frac{292000000000000000000001}{2},\qquad
C\sim\operatorname{Gamma}(\text{shape }\alpha,\text{rate }\alpha).
$$

Set $r=(2057/1000)10^{23}$. Exact squaring gives
$r^2=4.231249\cdot10^{46}>4.23\cdot10^{46}$, so
$\sqrt A<r$ even at the included upper endpoint of (GAJ1).
The lower endpoint still gives $L>107$ and $\sqrt A>10^{23}$.
Thus the global domain $A\ge e^{78}$, noninteger $\alpha\ge4$ of
(GK6), and $L>78$ of the full-coefficient (GJ2), both apply.
The interval subsequently used to illustrate (GJ2) does not restrict
its global proof. In particular, the old interval estimate (GM4) is
not being extrapolated.

The unchanged shape, height and lower endpoint retain

$$
M_1<\frac{10001}{10000},\qquad
\frac{H^2}{2(\alpha+H)}>\frac{1541}{50},\qquad
\eta_0(A)<10^{-6}.
$$

Here (GM3)'s proof uses the stronger Dusart row for every $t\ge A$
and only the lower clock endpoint; it therefore remains uniform on
(GAJ1). Reuse the positive exponential-series enclosures
$e^{1541/50}>(121/50)10^{13}$ and
$e^{\alpha/60000}>10^{53}$. Inserting these into the actual global
formulas gives the complete five allowances:

| Contribution | Exact rational upper allowance |
|---|---:|
| Verified head, full coefficient | $(10001/10000)(108/107)(1.054)(0.05)$ |
| All tail heights, both signs | $2(10001/10000)^2(108/107)r(1.48\cdot10^{-12})/[(121/50)10^{13}]$ |
| Centered regular and signed local payment | $(0.520002)r/\alpha$ |
| Every outside Gamma scale | $400r/10^{53}$ |
| Full elementary response, including $cA<1$ | $5(10001/10000)/10^{23}$ |

Every terminating decimal denotes an exact rational. Let $U_{423}$
be their sum. All actual tail-zero real parts, multiplicities, heights
and ordinate signs remain, as do the coefficient remainder, endpoint
atoms and centering before the whole Gamma law is split. Consequently

$$
-T I_\psi(A)<U_{423}\quad\text{throughout (GAJ1)}.
\tag{GAJ2}
$$

### Pay the same integer with its actual reserve and defect

The unchanged (GAI4), anchored by the finite reserve bound and valid
for $L>107$, gives

$$
T R(A)>Q_R+\frac{L}{(L+2)^3},\qquad
Q_R=\frac{67838284064811}{83593750000000}.
$$

Exact subtraction of the complete five-row sum yields

$$
Q_R-U_{423}
=\frac{22837901643254399996290102708491463199999986623442401}
 {78110000000000000000000267500000000000000000000000000000}
>\frac1{4000}.
\tag{GAJ3}
$$

Use the same-clock identity
$\Delta(n)=I_\psi(A)+R(A)+d_A(n)$, with its actual
$d_A(n)\ge0$. Equations (GAJ2)–(GAJ3) therefore give

$$
\boxed{T\Delta(n)>\frac1{4000}
 +\frac{L}{(L+2)^3}+T d_A(n)>0}
\quad\text{for every integer in (GAJ1)}.
\tag{GAJ4}
$$

No CA selection, zero-defect transfer or finite sweep is needed for
this interval consequence. Under the additional unchanged original
source-selection and lower-clock chain that gives
$\log N>4.03\cdot10^{46}$ for the same least global maximizer of
$G(n)=\sigma(n)/(n\log\log n)$ over $n>5040$ under Robin failure,
(GAJ4) excludes its remaining interval up to $4.23\cdot10^{46}$.
Thus that same conditional selected restriction improves to

$$
\log N>4.23\cdot10^{46}.
\tag{GAJ5}
$$

The CNS/properness, exact-price CA, SevenSmooth, Kalyabin eligible
endpoint, Axler finite-stop, Nicolas $6.78$ and original lower-clock
ladder premises retain their original role in that preceding chain.
This is not a least-counterexample bound or all-integer verification
below the interval. The unbounded signed comparison for this argument remains unproved. This application
supplies no new Lean/kernel or complete formal analytic verification.
