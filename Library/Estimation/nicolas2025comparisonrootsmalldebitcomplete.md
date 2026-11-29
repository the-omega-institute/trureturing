---
bibkey: nicolas2025comparisonrootsmalldebitcomplete
authors: trureturing research synthesis
year: 2026
title: "A root-small debit for the complete actual higher-layer defect"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#a-root-small-debit-for-the-complete-actual-higher-layer-defect
claim: "Repository applications beginning with a root-small debit for the complete actual higher-layer defect. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../ArithSums/nicolas2025comparison.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#a-root-small-debit-for-the-complete-actual-higher-layer-defect) records these sections in their original setting.

## A root-small debit for the complete actual higher-layer defect

This application bounds every actual exponent layer $j\ge2$ of the
same original integer under the unchanged KTO observer. It reuses
the actual second cutoff MS3, the ordinary integral GPP4, KTO's
quantitative root-tail transport and the standard effective
unconditional PNT. These supporting estimates are not separate new
results. The application concerns the complete higher-layer defect;
the earlier reference prime-power transport is not assumed to bound
that defect. No literature priority, numerical common threshold,
Lean certification or RH/Robin proof is claimed.

For the classical actual-cutoff and full-exponent bookkeeping, see
Akatsuka, [arXiv:2411.19259v1, §3](https://arxiv.org/html/2411.19259v1#S3),
Lemma 3.1, Proposition 3.2 and (3.6)--(3.8), (3.11).
The correspondence is $\kappa=1$, the paper's price
$\varepsilon=\lambda(x)$, first cutoff $x_1(\varepsilon)$, and
higher cutoffs $y_j(x_1(\varepsilon))$.
These are the actual ratio thresholds used here, rather than reference
prime powers. Those source statements concern CA products and their
full-layer remainders; they do not state the signed-observer defect
lower bound consumed below. No claim of priority is attached to the
intermediate higher-pressure asymptotic.

### The actual higher pressure and its finite limit

Keep KTO's $A=\log n$, $L=\log A$, $T_A=\sqrt A L$,
$k=\max\{1,\lfloor\epsilon\log L\rfloor\}$, sources
$\nu_k,\eta_A$ and observer $\omega_A$.
Its mass is exactly one and its price mean is exactly $\lambda(A)$.
Keep $\lambda(x)=1/(x\log x)$ and $K(x)=-\lambda'(x)$.
Use the same actual increments

$$
\beta_{p,j}=\log\left(1+\frac1{p+\cdots+p^j}\right),\qquad
r_{p,j}=\frac{\beta_{p,j}}{\log p}.
$$

Define the full higher pressure and its tail by

$$
\mathcal M_{\ge2}(q)=\sum_p\sum_{j\ge2}\log p\,(r_{p,j}-q)_+,
\qquad C_2=\sum_p\sum_{j\ge2}\beta_{p,j}=\log\zeta(2),
$$

$$
F_2(x)=C_2-\mathcal M_{\ge2}(\lambda(x)),\qquad
\mathcal A_{\ge2}(x)=
 \sum_{\substack{p,\ j\ge2\\r_{p,j}>\lambda(x)}}\log p.
\tag{HLD1}
$$

The constant uses the ordinary telescope
$\sum_{j\ge2}\beta_{p,j}=-\log(1-p^{-2})$ and the convergent
Euler product for $\zeta(2)$. In particular $F_2$ is nonnegative,
bounded and decreases to zero on $[e,\infty)$.
Tonelli for nonnegative scalar hinges, followed by $q=\lambda(t)$,
gives the exact account

$$
F_2(x)=\sum_p\sum_{j\ge2}
       \min\{\beta_{p,j},\lambda(x)\log p\}
     =\int_x^\infty\mathcal A_{\ge2}(t)K(t)\,dt.
\tag{HLD2}
$$

The actual active set is finite at every finite $t$. The strict
threshold convention remains unchanged; isolated equality values do
not affect this ordinary integral.

### Insert the owned actual second cutoff and retain every higher layer

MS3 gives the actual second cutoff
$q_2(t)=\sqrt{2t}(1+O(1/\log t))$.
The effective PNT, including the possible strict endpoint atom
$O(\log t)$, therefore gives

$$
\sum_{p:r_{p,2}>\lambda(t)}\log p
=\vartheta(q_2(t)-)
=\sqrt{2t}+O(\sqrt t/\log t).
$$

For all growing indices $j\ge3$, reuse the owned activation bound
$p^j\log p<t\log t$. Put $X=t\log t/\log2$.
Then $j<\log X/\log2$ and $p<X^{1/j}$.
The elementary bound $\vartheta(y)\le y\log y$ yields

$$
\sum_{j\ge3}\sum_{p:r_{p,j}>\lambda(t)}\log p
\le\sum_{3\le j\le\log X/\log2}\vartheta(X^{1/j})
=O\!\left(X^{1/3}(\log X)^2\right)
=O\!\left(t^{1/3}(\log t)^3\right).
\tag{HLD3}
$$

This is uniform over the entire growing index range. Every actual
layer and its full weight remains; reference prime-power thresholds
are not substituted. The short-interval GM estimates elsewhere in
the MS3 application are not needed here.

Insert these bounds in HLD2 and reuse GPP4's integral estimate
$\int_x^\infty\sqrt tK(t)\,dt
=2/(\sqrt x\log x)+O(1/(\sqrt x\log^2x))$.
The second-layer error integrates to
$O(1/(\sqrt x\log^2x))$.
The entire $j\ge3$ term is $O(x^{-2/3}\log^2x)$, smaller than
that error. Consequently the actual pressure tail satisfies

$$
F_2(x)=\frac{2\sqrt2}{\sqrt x\log x}
       +O\!\left(\frac1{\sqrt x\log^2x}\right).
\tag{HLD4}
$$

### Use the same quantitative root-tail transport

Apply KTO9--KTO10's root-tail argument with $F_2$ in place of $R$
and $2\sqrt2$ in place of $c_R$, keeping the same sources,
degree and observer. The required input is HLD4 with its quantitative
extra logarithm, together with boundedness on $[e,\infty)$.
The correspondence of error bounds is as follows.

Below $c=A^{-1/2}$, the clamped bounded integrand and source mass
$A^{-2}M_{-4}(k)$ cost $O(A^{-3/2}L^{5/4})$ after multiplication
by $T_A$. On $c\ge A^{-1/2}$ put $z=\log c$, so $L+z\ge L/2$.
HLD4 gives

$$
T_AF_2(Ac)=c^{-1/2}
 \left[\frac{2\sqrt2 L}{L+z}
       +O\!\left(\frac L{(L+z)^2}\right)\right].
$$

Its difference from $2\sqrt2c^{-1/2}$ is bounded by
$(C/L)c^{-1/2}(1+|\log c|)$.
KTO2 makes its full source integral $O(L^{-3/4})$.
The omitted source reference moment is at most
$A^{-7/4}M_{-4}(k)$, and the same two correction atoms are negligible.
This gives
$T_A\int F_2(Ac)\,d\eta_A(c)
=2\sqrt2H_k(1/2)+O(L^{-3/4})$.

For $c\ge A^{-1/2}$ the entire kernel support has $v\ge c$.
HLD4 bounds every later $F_2(Av)$ by
$C/(\sqrt{Ac}\log(Ac))$. KTO6 therefore gives

$$
T_A\left|\int F_2(Av)\,d\kappa_{A,c}(v)-F_2(Ac)\right|
\le\frac C L c^{-1/2}|\log c|.
$$

Its $|\eta_A|$ integral is $O(L^{-3/4})$.
On the remaining small clocks the kernel is positive of mass one;
bounded $F_2$ and the same small-clock mass pay its complete infinite
tail. Thus the reused root-tail transport yields

$$
T_A\int F_2(Av)\,d\omega_A(v)
=2\sqrt2H_k(1/2)+O(L^{-3/4}).
\tag{HLD5}
$$

All source Mellin identities remain on $\nu_k$.
No positive-power moment of $\omega_A$ is used.
Bounded $F_2$ and finite variation also give absolute integration.

Since $\omega_A$ has exact mass one, HLD4--HLD5 imply the actual
higher-pressure gap

$$
\mathcal J_2(A):=
\int\mathcal M_{\ge2}(\lambda(Av))\,d\omega_A(v)
       -\mathcal M_{\ge2}(\lambda(A)),
$$

$$
T_A\mathcal J_2(A)
=2\sqrt2[1-H_k(1/2)]+O(L^{-3/4})
=2\sqrt2Q(h(1/2))^k+O(L^{-3/4})=o(1).
\tag{HLD6}
$$

Here $|Q(h(1/2))|<1$ by XLR2/GPC8.
No Jensen sign is asserted. In particular, for a fixed sufficiently
large $C$, put
$\varepsilon_A=C(|Q(h(1/2))|^k+L^{-3/4})\to0$;
then $|\mathcal J_2(A)|\le\varepsilon_A/T_A$ eventually.

### Compare with the same integer's nonnegative own-price defect

For the original integer $n$, let $a_p=v_p(n)$ and put
$W_2(n)=\sum_p\sum_{2\le j\le a_p}\beta_{p,j}$ and
$L_2(n)=\sum_p(a_p-1)_+\log p$.
Its pointwise complete higher-layer defect is

$$
d_2(n,q)=\mathcal M_{\ge2}(q)-W_2(n)+qL_2(n)
 =\sum_p\sum_{2\le j\le a_p}\log p\,(q-r_{p,j})_+
  +\sum_p\sum_{j\ge\max\{2,a_p+1\}}
                 \log p\,(r_{p,j}-q)_+\ge0.
\tag{HLD7}
$$

Every active and occupied sum at $q>0$ is finite.
This retains all higher layers and the original integer's exact
occupation pattern. Its observer average is absolute: the higher
pressure is bounded, $W_2(n),L_2(n)$ are finite, and KTO owns the
absolute price integral.
Define $D_{2,A}(n)=\int d_2(n,\lambda(Av))\,d\omega_A(v)$.
Exact mass and exact price mean give

$$
D_{2,A}(n)=d_2(n,\lambda(A))+\mathcal J_2(A)
\ge-\frac{\varepsilon_A}{T_A},\qquad
\varepsilon_A\longrightarrow0.
\tag{HLD8}
$$

The lower bound is uniform for every original integer at its own
$A=\log n$. It compares to the nonnegative defect at the original
price; it does not carry pointwise positivity through signed averaging
or replace $n$ by an optimizer. All remaining observer error depends
on $n$ only through $A$.

### The first-layer consumer and the remaining full target

Let $N_A(n)$ average the complete actual first-layer defect for
$p\le P_A$, with GMW2's cutoff and unchanged observer.
Let $D_{\mathrm{far,new},A}(n)$ average the first-layer complement
$p>P_A$. The disjoint account is

$$
D_A(n)=N_A(n)+D_{\mathrm{far,new},A}(n)+D_{2,A}(n),
$$

$$
D_{\mathrm{far,new},A}(n)
=D_A^{\mathrm{band}}(n)+D_{\mathrm{far},A}^{(16)}(n)
\ge\widetilde H_A/2>0\quad\text{eventually}.
\tag{HLD9}
$$

No overlapping GMW sector is counted twice.
KTO12, GMW and HLD8 therefore give

$$
\begin{aligned}
T_A\Delta(n)
&\ge T_AN_A(n)+T_AD_{\mathrm{far,new},A}(n)
                       +c_R-\varepsilon_A+o(1)\\
&\ge T_AN_A(n)+T_A\widetilde H_A/2+c_R-o(1).
\end{aligned}
\tag{HLD10}
$$

Every actual higher layer has a root-small possible debit.
The remaining signed estimate concerns the same integer's first
layers $p\le P_A$ and their joint compensation with the paid far
sector. No sufficient lower bound for $N_A(n)$ is supplied.
Complete-defect positivity remains unproved.

## Root-scale localization of the remaining first-prime defect

This application controls the complete low-first-prime defect of the
same original integer under the unchanged KTO observer. It reuses
GMW1's uniform real-order source moments, the exact KTO kernel and
mass/price calibration, GMW's far-first-layer lower and HLD's complete
higher-layer lower. The new consumer leaves only a moving first-prime
window unpaid at root scale. The intermediate moment and affine
identities are supporting steps, not separate new results.
No literature priority, numerical common threshold, Lean certification
or RH/Robin proof is claimed.

### Use the same source with a larger negative moment order

Keep $A=\log n$, $L=\log A$, $T_A=\sqrt A L$,
$k=\max\{1,\lfloor\epsilon\log L\rfloor\}$ and the same
$\nu_k,\eta_A,\omega_A$ from KTO.
In particular the clamp is $\chi_A(c)=\max\{c,e/A\}$ and the
source correction atoms are $1,2$.
GMW1 has a fixed $C_m\ge1$ valid for every real moment order
$t\ge2$. For the lower prime cut use $t=L\ge4$ and put

$$
b_A=4(C_m+1)k\log(L+2),\qquad
Y_A=Ae^{-2b_A},\qquad a_A^{\mathrm{low}}=2Y_A/A=2e^{-2b_A},
$$

$$
\rho_A=4\exp\!\bigl(-(3C_m+4)kL\log(L+2)\bigr).
\tag{CPW1}
$$

Since $k=O(\log L)$, one has
$b_A=O((\log L)^2)=o(L)$.
Thus $Y_A\to\infty$, $\log Y_A/\log A\to1$,
$2Y_A<A$ and
$e/A<a_A^{\mathrm{low}}\le e^{-b_A}<1$ eventually.
Moreover

$$
\log(T_A\rho_A)=\log4+L/2+\log L
                    -(3C_m+4)kL\log(L+2)\longrightarrow-\infty,
\qquad T_A\rho_A\longrightarrow0.
\tag{CPW2}
$$

The changed moment order and buffer specify the lower prime cut;
the signed source, observer and slow degree remain unchanged.

### The actual low-prime pressure is affine above a common activation

Keep $r_p=\log(1+1/p)/\log p$ and $\beta_p=r_p\log p$.
For the finite set $p\le Y_A$, write
$\vartheta_Y=\sum_{p\le Y_A}\log p$ and
$S_Y=\sum_{p\le Y_A}\beta_p$, and define

$$
F_Y(q)=\sum_{p\le Y_A}\log p\,(r_p-q)_+,\qquad
B_Y(q)=\sum_{p\le Y_A}\log p\,(q-r_p)_+.
$$

The exact finite hinge identity gives

$$
F_Y(q)=S_Y-q\vartheta_Y+B_Y(q)\qquad(q\ge0).
\tag{CPW3}
$$

For every prime $p\le Y_A$, including $2$, the elementary actual
inequality $\log(1+1/p)>1/(p+1)$ gives

$$
r_p>\frac1{(p+1)\log p}
\ge\frac1{(Y_A+1)\log Y_A}
>\lambda(2Y_A)>\lambda(A)
\quad\text{eventually}.
\tag{CPW4}
$$

Thus $B_Y(\lambda(A))=0$, and
$B_Y(\lambda(Av))=0$ whenever $v\ge a_A^{\mathrm{low}}$.
No large-prime approximation to an activation point is applied to
small primes.

KTO5's entire kernel is supported on $v\ge c$.
For $c\ge a_A^{\mathrm{low}}$, its $B_Y$ observation is therefore
exactly zero, including arbitrarily high clocks and the signed
kernel density. For $e/A\le c<a_A^{\mathrm{low}}<1$, the kernel
is positive by KTO6. The exact KTO7 price observation yields

$$
0\le\int B_Y(\lambda(Av))\,d\kappa_{A,c}(v)
\le\vartheta_Y\int\lambda(Av)\,d\kappa_{A,c}(v)
=\frac{\vartheta_Y\lambda(A)}c.
\tag{CPW5}
$$

Positivity here concerns only these low-$c$ kernels. Neither the
source nor the final observer is assigned positivity.

### Pay the complete inverse-price-weighted low-clock tail

Put $J_{\mathrm{low}}(A)=
\int B_Y(\lambda(Av))\,d\omega_A(v)$.
The two source correction atoms lie outside
$c<a_A^{\mathrm{low}}$. Total variation decreases under pushforward,
and the clamp increases $c$, decreasing its inverse weight.
Using $a_A^{\mathrm{low}}\le e^{-b_A}$ and GMW1 at the actual
growing order $L$, one obtains

$$
\begin{aligned}
|J_{\mathrm{low}}(A)|
&\le\vartheta_Y\lambda(A)
       \int_{c<a_A^{\mathrm{low}}}c^{-1}\,d|\eta_A|(c)\\
&\le\vartheta_Y\lambda(A)
       \int_{c<a_A^{\mathrm{low}}}c^{-1}\,d|\nu_k|(c)\\
&\le e^{-2b_A}e^{-(L-1)b_A}M_{-L}(k)\\
&\le4\exp\!\bigl(-(L+1)b_A+C_mkL\log(L+2)\bigr)\\
&\le\rho_A=o(1/T_A).
\end{aligned}
\tag{CPW6}
$$

Here $\vartheta_Y\le Y_A\log Y_A$ gives
$\vartheta_Y\lambda(A)\le e^{-2b_A}$, and on $c<e^{-b_A}$,
$c^{-1}\le e^{-(L-1)b_A}c^{-L}$.
This proves absolute kernel/source Fubini as well: the integrand is
zero on the full support of every $c\ge a_A^{\mathrm{low}}$ kernel,
and the displayed positive-kernel bound controls all remaining clocks.
No inverse-price singularity, clamped source contribution or infinite
kernel tail is dropped. The uniform real-order input is GMW1;
no fixed-order implicit constant or weaker $u_0$-weighted clock
estimate is substituted at order $L$.

### Retain the same integer's actual missing low primes

For the original $n$, set
$W_{\mathrm{low}}(n)=\sum_{p\le Y_A,\ p\mid n}\beta_p$,
$L_{\mathrm{low}}(n)=\sum_{p\le Y_A,\ p\mid n}\log p$ and
$d_{\mathrm{low}}(n,q)=F_Y(q)-W_{\mathrm{low}}(n)+qL_{\mathrm{low}}(n)$.
This is exactly its complete first-layer defect on $p\le Y_A$:
occupied primes contribute $\log p(q-r_p)_+$ and absent primes
contribute $\log p(r_p-q)_+$.
By CPW4 its original-price baseline is

$$
G_{\mathrm{low},A}(n):=d_{\mathrm{low}}(n,\lambda(A))
=\sum_{\substack{p\le Y_A\\p\nmid n}}
             (\beta_p-\lambda(A)\log p)\ge0.
\tag{CPW7}
$$

Let $D_{\mathrm{low},A}(n)=
\int d_{\mathrm{low}}(n,\lambda(Av))\,d\omega_A(v)$.
Exact mass and exact price mean applied to CPW3 give

$$
D_{\mathrm{low},A}(n)
=G_{\mathrm{low},A}(n)+J_{\mathrm{low}}(A)
\ge G_{\mathrm{low},A}(n)-\rho_A\ge-\rho_A,
\qquad T_A\rho_A\longrightarrow0.
\tag{CPW8}
$$

This is uniform for every original integer at its own $A=\log n$.
The error depends on $n$ only through $A$; actual low-prime occupancy
is preserved in $G_{\mathrm{low},A}(n)$.
The finite prime set and KTO's absolute mass/price bounds give
absolute defect integration. No other integer, optimizer or
pointwise positivity transported through a signed measure is used.

### A disjoint central-window consumer

Retain GMW's upper cutoff
$P_A=Ae^{2\ell_A}$, where
$\ell_A=4(C_m+1)k\log(\log L+2)$, and its complete actual far-first
lower $D_{\mathrm{far,new},A}(n)\ge\widetilde H_A/2>0$ eventually.
Retain HLD's complete actual higher-layer lower
$D_{2,A}(n)\ge-\varepsilon_A/T_A$, with $\varepsilon_A\to0$.
All components use the same source, observer, degree and original $n$.

Let $C_A(n)$ average only the complete actual first-layer defect
on $Y_A<p\le P_A$. The exact disjoint account is

$$
D_A(n)=D_{\mathrm{low},A}(n)+C_A(n)
                  +D_{\mathrm{far,new},A}(n)+D_{2,A}(n).
\tag{CPW9}
$$

KTO12 and the three lower bounds yield

$$
\begin{aligned}
T_A\Delta(n)
&\ge T_AC_A(n)+T_AG_{\mathrm{low},A}(n)
 +T_AD_{\mathrm{far,new},A}(n)
 +c_R-\varepsilon_A-T_A\rho_A+o(1)\\
&\ge T_AC_A(n)+T_AG_{\mathrm{low},A}(n)
 +T_A\widetilde H_A/2+c_R-o(1).
\end{aligned}
\tag{CPW10}
$$

No far sector or higher layer is counted twice.
Both $\log Y_A/\log A$ and $\log P_A/\log A$ tend to one.
The logarithmic width of the unpaid prime window relative to
$\log A$ therefore tends to zero; the multiplicative window is not
claimed to shrink, and neither endpoint divided by $A$ is claimed
to tend to one.
No sufficient joint lower for
$C_A(n)+G_{\mathrm{low},A}(n)+D_{\mathrm{far,new},A}(n)$ is supplied.
Complete-defect positivity remains unproved.

## An actual integer family consumes the enlarged far-prime credit

The following application gives a cofinal family of actual integers
whose complete central first-layer debit cancels GMW's enlarged far
credit to leading order. It uses MS's strict actual products, the
owned effective PNT, HLD's full higher inventory and the unchanged
KTO/GMW/CPW observation. This is an obstruction to retaining a fixed
positive fraction of that credit through separate sector estimates.
It supplies no root-scale lower for the full defect, literature-priority
claim, Lean certification or RH/Robin proof.

### A complete pressure balance at the unchanged observation

Keep $A=\log n$, $L=\log A$, $T_A=\sqrt A L$, the same slow degree,
source and observer, and the exact cuts $Y_A,P_A$ from CPW and GMW.
Keep $\widetilde H_A=\beta_1^k(k-1)!/L^k$ and the actual far
pressure $U'_A$ from GMW4. KTO1 and KTO11 give

$$
\mathcal J(A):=V_A-M(\lambda(A))
=I_\psi(A)+o(1/T_A).
\tag{ACC1}
$$

Let
$F_{\mathrm{cen}}(q)=\sum_{Y_A<p\le P_A}\log p\,(r_p-q)_+$ and
$\mathcal J_{\mathrm{cen}}(A)
=\int F_{\mathrm{cen}}(\lambda(Av))\,d\omega_A(v)
-F_{\mathrm{cen}}(\lambda(A))$.
The original-price far pressure is zero: $p>P_A>A$ implies
$r_p<1/(p\log p)<\lambda(A)$.
CPW3 and exact mass/price identify the low pressure gap with
$J_{\mathrm{low}}(A)$; HLD6 retains the complete higher gap.
The disjoint pressure account therefore gives

$$
\mathcal J_{\mathrm{cen}}(A)
=I_\psi(A)-U'_A+o(1/T_A)
=-\widetilde H_A(1+o(1)).
\tag{ACC2}
$$

Here the effective PNT input used in ACP1 bounds
$|I_\psi(A)|\le Ce^{-a\sqrt L}=o(\widetilde H_A)$ for fixed
$C,a>0$. GMW8 and $T_A\widetilde H_A\to\infty$ pay the other
relative errors. No root-smallness of $U'_A$ is asserted.
All pressure integrals are absolute by KTO, GMW, HLD and CPW.
This balance alone concerns pressure: the complete central defect
still retains its nonnegative original-price baseline.

### Use actual strict products at their own size

Reuse MS's actual products

$$
N_x=\prod_p p^{a_p(x)},\qquad
 a_p(x)=\#\{j\ge1:r_{p,j}>\lambda(x)\},\qquad
 A_x=\log N_x.
$$

All equality layers are excluded. The owned finite-layer pressure
formula gives

$$
W(N_x)=M(\lambda(x))+\lambda(x)A_x.
\tag{ACC3}
$$

Every active first prime has $p<x$. Conversely, $p\le x-1$ gives
$r_p>1/((p+1)\log p)>\lambda(x)$. Thus the first active mass lies
between $\vartheta(x-1)$ and $\vartheta(x)$.
Use the same effective PNT, including the endpoint allowance
$O(\log x)$, and HLD3/MS3's bound $O(\sqrt x)$ for the complete
higher active mass. For some fixed $a>0$,

$$
A_x=x+O\!\left(xe^{-a\sqrt{\log x}}\right),\qquad A_x\sim x.
\tag{ACC4}
$$

This retains every growing exponent layer. In particular the actual
integers $N_x$ are unbounded. It does not assert $A_x=x$ or zero
defect at their own-size price.

For large $x$, one has $A_x\in[x/2,2x]$. On the price interval
between $\lambda(x)$ and $\lambda(A_x)$, all pressure slopes have
absolute value at most $Cx$: even the weak endpoint inventory at
$2x$ is bounded by the strict inventory at $3x$, which is $O(x)$
by ACC4. The finite piecewise-affine pressure is therefore
$Cx$-Lipschitz on that interval, including all ties.
Use ACC3 and $|\lambda'(y)|=O(1/(x^2\log x))$ for
$y\in[x/2,2x]$. The full original-price defect of this same integer
satisfies

$$
\begin{aligned}
0\le d_{A_x}(N_x)
&=M(\lambda(A_x))-M(\lambda(x))
       +(\lambda(A_x)-\lambda(x))A_x\\
&\le\frac{C|A_x-x|}{x\log x}
\le\frac{Ce^{-a\sqrt{\log x}}}{\log x}
=o(\widetilde H_{A_x}).
\end{aligned}
\tag{ACC5}
$$

The last comparison uses GMW2--GMW3's
$\log\widetilde H_A=-\epsilon(\log L)^2+
O(\log L\log\log L)$; $\sqrt L$ dominates $(\log L)^2$.
ACC5 is only relative to this larger scale. It does not give
$d_{A_x}(N_x)=o(1/T_{A_x})$.

The original-price defect is the classical CA benefit, as recorded in
[Erdős–Nicolas 1975](../ArithSums/erdosnicolas1975repartition.md). ACC5 uses the
unrestricted pressure slope; it assumes none of Proposition 5's
additional localization hypotheses.

### The complete central debit and far credit are jointly realized

Put $n=N_x$ and $A=A_x$ in all unchanged cuts and observations.
Since $A\sim x$, one has $P_A>x$ and $2Y_A<x$ eventually.
Every prime factor of $N_x$ is below $x$, so the exact far occupation
correction vanishes. CPW4 gives
$r_p>\lambda(2Y_A)>\lambda(x)$ for every $p\le Y_A$;
hence all low primes divide this same $N_x$. Consequently

$$
D_{\mathrm{far,new},A}(N_x)=U'_A
=\widetilde H_A(1+o(1)),\qquad
G_{\mathrm{low},A}(N_x)=0.
\tag{ACC6}
$$

The original-price central and higher baselines are nonnegative
parts of the full $d_A(N_x)$ and are each bounded by ACC5.
Exact mass and price mean, ACC2, HLD8 and CPW8 now give

$$
C_A(N_x)=-\widetilde H_A(1+o(1)),\qquad
D_{\mathrm{low},A}(N_x)=o(1/T_A),\qquad
D_{2,A}(N_x)=o(\widetilde H_A).
\tag{ACC7}
$$

These are the complete occupied-and-absent defect contributions,
not just their pressure terms. In particular the disjoint CPW9
account yields

$$
D_A(N_x)-D_{\mathrm{far,new},A}(N_x)
=-\widetilde H_A(1+o(1)),\qquad
D_A(N_x)=o(\widetilde H_A).
\tag{ACC8}
$$

Thus, for every fixed real $\alpha<1$, eventually along this cofinal
actual integer family, with the threshold allowed to depend on the
fixed $\alpha$,

$$
\begin{aligned}
C_A(N_x)+\alpha D_{\mathrm{far,new},A}(N_x)&<0,\\
[D_A(N_x)-D_{\mathrm{far,new},A}(N_x)]
       +\alpha D_{\mathrm{far,new},A}(N_x)&<0.
\end{aligned}
\tag{ACC9}
$$

Uniform separate-sector estimates that leave a fixed positive fraction
of the enlarged far credit cannot hold on all original integers.
The same actual integers realize both sides of the cancellation;
no separately optimized configurations are combined.
The intermediate pressure balance and near-price estimates are used
only to establish this actual-integer obstruction.

The surviving target remains the root-scale compensated account
$T_A\Delta(N_x)=T_Ad_A(N_x)+T_AI_\psi(A)+c_R+o(1)$.
Neither term on the right has been bounded here sufficiently at that
scale. No sign of $D_A(N_x)$, $\Delta(N_x)$ or a Robin violation is
inferred. A joint arithmetic estimate preserving the root reserve
can still succeed;
