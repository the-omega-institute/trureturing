---
bibkey: nicolas2025comparisonterminalvaluesallbranch
authors: trureturing research synthesis
year: 2026
title: "Project application: terminal values and all-branch actual-source error budgets"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#project-application-terminal-values-and-all-branch-actual-source-error-budgets
claim: "Repository applications beginning with project application: terminal values and all-branch actual-source error budgets. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../ArithSums/nicolas2025comparison.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/nicolas2025comparison.md#project-application-terminal-values-and-all-branch-actual-source-error-budgets) records these sections in their original setting.

## Project application: terminal values and all-branch actual-source error budgets

This section uses the actual objective and the unrestricted pressure of
[FIB §§85, 87 and 98](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md),
the finite-tail formula in [ZE, “定理 1.1：尾积分的有限算式” and
“定理 1.2：压力余量的精确二分解”](../../docs/develop/theory/ZECKENDORF_EULER_5040.md),
and the complete shorter-successor result (QH13), (QQE), (QQD) and
(QG1)–(QG8) above. In particular, the proof of the full signed shorter
$Q$ drift is reused. The additional estimate is a uniform all-branch
quadrature and literal-competitor error budget at the last prime label of
the same actual integer. Its consumers below are an exact terminal
$\Xi$ identity and a finite comparison with a legal integer competitor.

All arithmetic values $G(n)$ and $F(n)$ below have $n\ge3$; every use
of $f(x)$, $\lambda(x)$ or $w(x)$ has $x>1$. Write
\[
Z(n)=\frac{\sigma(n)}n,\qquad W(n)=\log Z(n),\qquad
G(n)=\frac{Z(n)}{\log\log n},\qquad
F(n)=\log G(n)=W(n)-f(\log n),
\]
\[
f(x)=\log\log x,\qquad \lambda(x)=\frac1{x\log x},\qquad
w(x)=-\lambda'(x)=\frac{\log x+1}{x^2(\log x)^2}.
\tag{AVB01}
\]
Thus $f(\log n)=\log\log\log n$. Direct differentiation gives
$f''=-w<0$ and
\[
w'(x)=-x^{-3}\left(\frac2{\log x}+
 \frac3{(\log x)^2}+\frac2{(\log x)^3}\right)<0.
\]
The constant $\gamma$ throughout is the original Euler constant. The strict Robin inequality, expressed using the exact signed decomposition, is
\[
\boxed{\quad
\forall n\in\mathbb N,\quad n>5040\Longrightarrow
 I_\psi(\log n)+R(\log n)+d_{\log n}(n)>0.
\quad}
\tag{AVB02}
\]
The argument below concerns an independent signed proof of this target. This section proves ordinary mathematical
estimates relative to the stated analytic source inputs.

### Actual attainment, strict inventories and the terminal value

For a prime $p$ and $k\ge1$, retain the Euler layer notation
\[
h_p=\log p,\qquad
\ell_{p,k}=\log\left(1+\frac1{p+\cdots+p^k}\right),\qquad
r_{p,k}=\frac{\ell_{p,k}}{h_p},\qquad c_p=\ell_{p,1}.
\]
Finite Euler telescoping gives $W(n)=\sum_{(p,k)\text{ occupied}}\ell_{p,k}$.
The prices decrease strictly with $k$, first prices decrease strictly
with $p$, and $0<r_{p,k}<1/(p^k\log p)$. Use the strict inventory
\[
N_x=\prod_p p^{\#\{k\ge1:r_{p,k}>\lambda(x)\}},\qquad
K(x)=\log N_x,\qquad
\psi(x)=\sum_{p^k\le x}\log p,\qquad Q(x)=K(x)-\psi(x).
\tag{AVB03}
\]
The actual inventory is strict, whereas $\psi$ is weak and
right-continuous. For each $x>1$ the inventory is finite, and $N_x$
increases by divisibility. These are the existing FIB §98.1–98.2 and
(QG1) conventions, with the actual layer cutoffs of ZE Definition 7.1,
equation (20), and the [existing actual-state definition](nicolas2025comparisonboundedloguniformsmoothing.md#same-actual-state-finite-support-and-endpoint-correction)
above.

An actual GA2 integer $q\ge3$ satisfies $G(qm)\le G(q)$ for every positive
integer $m$. Let $\mathcal D_m$ be all positive multiples of $m\ge3$.
The ordinary source input used to supply actual attainment is
\[
(U)\qquad \forall X>0\ \exists q\ge3\text{ actual GA2},\quad \log q\ge X.
\tag{AVB04}
\]
Caveney–Nicolas–Sondow, *On SA, CA, and GA numbers*,
[arXiv:1112.6010v2, Theorem 5(iii)](https://arxiv.org/abs/1112.6010v2),
supplies this input under the right-half-strip zero condition. The family used here is conditional
on that source supply.

For clarity, the reused attainment argument concerns actual $G$, rather
than the fixed-price objective. If $m\mid q$ and $q$ is actual GA2, then
for any $n\ge3$, the legal multiple $L=\operatorname{lcm}(q,n)$ satisfies
$Z(n)\le Z(L)$ and $L\le qn$. Since all log-log denominators are positive,
\[
G(n)\le G(q)\frac{\log\log(qn)}{\log\log n}
 \le G(q)\left(1+\frac{\log q}{\log n\,\log\log n}\right).
\tag{AVB05}
\]
If some member of $\mathcal D_m$ has value strictly above $G(q)$, this
vanishing tail bound puts all sufficiently late class members strictly
below that value, and a nonempty finite initial piece attains the full
class maximum. Otherwise $q$ already attains it. Input $U$ supplies a
divisible witness for each $m$: choose a price below every occupied price
of $m$ and use GA2 insertion at a sufficiently large $q$.
Indeed insertion implies
\[
r_{p,v_p(q)+1}h_p
 \le f(\log q+h_p)-f(\log q)<\lambda(\log q)h_p,
\]
so every layer with $r_{p,k}\ge\lambda(\log q)$ is occupied.

For every attaining $N\in\mathcal D_m$, including all ties, insertion
and deletion above a forced exponent give, at $A=\log N$,
\[
r_{p,v_p(N)+1}<\lambda(A),\qquad
v_p(N)>v_p(m)\Longrightarrow r_{p,v_p(N)}>\lambda(A).
\]
Deletion is legal because $m\mid N/p$ and $N/p\ge m\ge3$. Its clock
$A-h_p$ is consequently greater than $1$, and strict concavity gives the
second strict inequality. Stack monotonicity yields the characterization
\[
N=\operatorname{lcm}(m,N_A).
\tag{AVB06}
\]
Every such attaining integer is actual GA2.

For prime $p\ge29$, define $N_p$ as the least attaining natural number
on $\mathcal D_{5040p}$, and put $A_p=\log N_p$, $v(p)=F(N_p)$.
Here $N_p\ge5040p$ gives $A_p>11$. The forced 5040 core is strictly
active at every $x>11$: its terminal prices satisfy
$r_{2,4}>1/22$, $r_{3,2}>2/39$, $r_{5,1}>1/12$ and
$r_{7,1}>1/16$, while $\lambda(x)<1/22$.
These inequalities follow respectively from
$(31/30)^{22}>1+22/30+231/900+1540/27000>2$,
$\log(13/12)>1/13$, $\log3<3/2$, and
$\log5,\log7<2$. Earlier layers have larger prices. Thus (AVB06)
at $m=5040p$ becomes, for every maximizer in that class,
\[
N=\operatorname{lcm}(p,N_A),\qquad
E_N:=\{(q,k)\text{ occupied in }N:r_{q,k}\le\lambda(A)\}
 \subseteq\{(p,1)\}.
\tag{AVB07}
\]
The extra is either empty or precisely the forced first $p$-layer.
The lower bound $A_p>11$ follows, for example, from
$5040>2^{12}$, $\log2>2/3$, $p\ge29>3^3$ and $\log3>1$.

Use Gronwall in its original normalization: the limiting upper and
lower envelopes concern $G(n)/e^\gamma$. This is the
$\mathrm{robinRatio}$ normalization in
[PaddingRatio](../../D5/S3/Arith/Robin/PaddingRatio.lean);
the interfaces are
[gronwall_lower_envelope](../../D5/S3/Weil/GronwallLowerEnvelope.lean)
and [gronwall_upper_envelope](../../D5/S3/Weil/GronwallUpperEnvelope.lean).
The ordinary lower envelope at arbitrarily large $n$, combined with
(AVB05), gives $G(q)\ge e^\gamma$ for every actual GA2 $q\ge3$.
Since $N_p\ge5040p\to\infty$, the upper envelope now implies
\[
G(N_p)\longrightarrow e^\gamma,\qquad
v(p)\ge\gamma,\qquad v(p)\longrightarrow\gamma.
\tag{AVB08}
\]
The final limit uses positivity and continuity of the real logarithm.
Neither zero nor $1$ is the terminal $F$ value.

Strict excess uses the additional ordinary input
\[
(U^+)\qquad
\forall X>0\ \exists q\ge3\text{ actual GA2},\quad
 \log q\ge X,\quad G(q)>e^\gamma.
\tag{AVB09}
\]
It follows under the right-half-strip zero condition from the positive oscillation on CA integers
and tail-maximizer construction in CNS, pp.15–16: for every integer
$T\ge5041$, choose $n_0\ge T$ with $G(n_0)>e^\gamma$.
Gronwall's upper envelope makes all sufficiently late values strictly
smaller than $G(n_0)$, so the full tail $n\ge T$ attains a maximum
strictly above $e^\gamma$ in a finite initial piece. Its maximizer is
GA2 because every positive multiple stays in that tail.
Taking $T\ge e^X$ proves $U^+$.

For fixed $p\ge29$, use $U^+$ with $\log q\ge p+1$ and
\[
r_{p,1}>\frac1{(p+1)\log p}>\lambda(p+1).
\]
GA2 insertion and the active 5040 core give $5040p\mid q$.
Actual maximality in $\mathcal D_{5040p}$ then gives $v(p)>\gamma$.
This is the only use of $U^+$ here. The error budgets below need
$v(p)-\gamma\ge0$ and the terminal limit in (AVB08), and do not use
strict excess or transport a signed estimate from this witness $q$.

### Canonical order and legal brackets on every branch

The finite Euler identity for $g=\gcd(X,Y)\ge3$ and
$l=\operatorname{lcm}(X,Y)$ is $W(g)+W(l)=W(X)+W(Y)$.
With $z=\log g>1$, $u=\log(X/g)$ and $v=\log(Y/g)$,
\[
F(g)+F(l)-F(X)-F(Y)
 =\int_0^u\int_0^v w(z+s+t)\,dt\,ds\ge0.
\tag{AVB10}
\]
Equality holds exactly when $u=0$ or $v=0$, that is, when the integers
are nested by divisibility. This is finite Euler min/max modularity and
strict concavity on the displayed positive-log rectangle.

For nested imposed classes $m\mid d$, the meet of an $m$-maximizer
and a $d$-maximizer is a legal $m$-competitor, and their join a legal
$d$-competitor. Summed maximality and (AVB10) force nesting and equality
of both value comparisons. If the $m$-maximizer is least, its meet is
itself. Hence it divides every attaining $d$-maximizer. Least attainment
is essential for this canonical conclusion.

Fix primes $29\le p<r$, set $\delta=\log(r/p)>0$,
$A=A_p$ and $C=A_r$. If $p\mid N_r$, their meet is a legal
$\mathcal D_{5040p}$ competitor and their join a legal
$\mathcal D_{5040r}$ competitor. Applying the same argument gives
$N_p\mid N_r$, $A\le C$ and $v(p)\ge v(r)$.
The fact that a meet contains 5040 alone would not justify the
$p$-class comparison.

If $p\nmid N_r$, (AVB07) and first-price antitonicity give
$N_r=rV$, $V=N_C$, with $p,r$ absent from $V$ and $5040\mid V$.
The completed integer $pV$ is legal in $\mathcal D_{5040p}$, and
\[
F(pV)-F(rV)=c_p-c_r+f(C)-f(C-\delta)>0.
\]
Thus $v(p)>v(r)$, and $r\nmid N_p$, since otherwise $N_p$ would be
a legal $r$-class competitor. Put $k=v_p(N_p)\ge1$. The two completed
replacements $rN_p/p$ and $pN_r/r$ are legal in their opposite classes;
both retain the full 5040 core, and their clocks $A+\delta,C-\delta$
exceed $1$. Their combined Euler increment is exactly
$c_p-\ell_{p,k}\ge0$, not a first-layer removal when $k>1$.
If $A+\delta>C$, these two replacement clocks are strictly more
spread with the same sum than $A,C$. Strict concavity decreases the
summed $f$ values, so the summed $F$ values strictly increase, contradicting
the two actual maximality comparisons. Consequently $C-A\ge\delta$.
Only now can one deduce $N_A\mid N_C$, $p\nmid N_A$, and $k=1$.
Thus on this nonnested branch
\[
N_p=pU,\quad N_r=rV,\quad U=N_A\mid V=N_C,\quad
p,r\nmid V,\quad D=\log(V/U)=C-A-\delta\ge0.
\tag{AVB11}
\]
The literal legal competitors $pV$ and $rU$ give
\[
c_p-c_r+f(C)-f(C-\delta)
 \le v(p)-v(r)
 \le c_p-c_r+f(A+\delta)-f(A).
\tag{AVB12}
\]
The lower bracket is used only on this branch.

The upper bracket holds on every branch. When $r\nmid N_p$, comparison
with $rN_p/p$ gives
\[
v(p)-v(r)
 \le\ell_{p,k}-c_r+f(A+\delta)-f(A)
 \le c_p-c_r+f(A+\delta)-f(A).
\tag{AVB13}
\]
When $r\mid N_p$, value order and feasibility give equality of values.
The preceding nonnested argument excludes $p\nmid N_r$, so
$N_p\mid N_r$. Least attainment in the $r$-class gives $N_r\le N_p$,
and therefore $N_r=N_p$. The zero drop obeys (AVB13).
This proves both canonical clock order and
\[
A_p\le A_r,\quad v(p)\ge v(r),\qquad
N_p=N_r\ \Longleftrightarrow\ r\mid N_p.
\tag{AVB14}
\]

A repeated-source plateau has $E_N=\varnothing$, since (AVB07)
puts that same extra set in each of two distinct singleton labels.
A distinct-clock equal-value transition is nested, but is retained.
Its arriving source also has empty extra: otherwise $N_r=rV$ with
$p\mid V$, $5040p\mid V$, and $c_r\le\lambda(C)\log r$.
The legal $p$-competitor $V$ has clock $C-\log r>1$, and strict
concavity gives
\[
F(V)-F(N_r)=f(C)-f(C-\log r)-c_r>0,
\]
contradicting $F(N_r)=v(p)$. No existence of such transitions is assumed.

On every nested edge $p\mid N_r$, the distinct labels and (AVB07)
put $p$ in $N_C$. Thus
$\lambda(C)<r_{p,1}<\lambda(p)$, whence
\[
C>p.
\tag{AVB15}
\]
In particular the active price at a nested arrival is
$\lambda(C)<\lambda(p)$. This includes plateaus and will pay their
toll without applying the nonnested lower bracket.

### Convergence before subtraction and the actual competitor deficiencies

Let $p_0=29<p_1<\cdots$ be consecutive ordinary primes.
Write $N_i=N_{p_i}$, $A_i=\log N_i$, $v_i=v(p_i)$,
$c_i=c_{p_i}$, $\delta_i=\log(p_{i+1}/p_i)$ and
$\Delta v_i=v_i-v_{i+1}\ge0$.
For a starting index $j$ set $e_j=v_j-\gamma\ge0$.
By (AVB08), $\sum_{i\ge j}\Delta v_i=e_j$.
Initially define the nonnegative extended sum
\[
L_j=\sum_{i\ge j}\delta_i\lambda(A_{i+1}).
\tag{AVB16}
\]
On nonnested edges, the lower bracket (AVB12) implies
$\delta_i\lambda(A_{i+1})\le\Delta v_i$.
On every other edge (AVB15) bounds the summand by
$\delta_i\lambda(p_i)$.

Bertrand gives $p_{i+1}<2p_i$ and $\delta_i\le\log2$.
On $u\in[\log p_i,\log p_{i+1}]$,
\[
\frac{e^{-\log p_i}/\log p_i}{e^{-u}/u}
 \le2\left(1+\frac{\log2}{\log29}\right)<3.
\]
These consecutive intervals cover the entire logarithmic prime tail.
Therefore
\[
\sum_{i\ge j}\delta_i\lambda(p_i)
 \le3\int_{\log p_j}^\infty\frac{e^{-u}}u\,du
 \le\frac3{p_j\log p_j}.
\tag{AVB17}
\]
It follows first that $L_j\le e_j+3/(p_j\log p_j)<\infty$.
Monotonicity and cofinality of $A_i$ then give
\[
0\le\sum_{i\ge j}\delta_i
 [\lambda(A_i)-\lambda(A_{i+1})]
 \le(\log2)\lambda(A_j).
\tag{AVB18}
\]
This is a full nonnegative telescope, including zero plateau increments.
In particular $\sum_{i\ge j}\delta_i\lambda(A_i)$ is finite.
Only with these convergences established do we sum (AVB13), using
$c_i\to0$ and $v_i\to\gamma$, to obtain
\[
-\frac3{p_j\log p_j}\le e_j-L_j
 \le c_j+(\log2)\lambda(A_j).
\tag{AVB19}
\]

Define the actual upper-bracket allowance and slack by
\[
b_i=f(A_i+\delta_i)-f(A_i)
 =\int_0^{\delta_i}\lambda(A_i+t)\,dt,\qquad
\tau_i=c_i-c_{i+1}+b_i-\Delta v_i\ge0.
\tag{AVB20}
\]
Here $0\le b_i\le\delta_i\lambda(A_i)$, so its sum converges.
At a finite endpoint $m$ the exact identity is
\[
\sum_{i=j}^m\tau_i
 =c_j-c_{m+1}+\sum_{i=j}^m b_i-e_j+e_{m+1}.
\]
Passing to infinity in these convergent terms gives
\[
e_j=c_j+\sum_{i\ge j}b_i-\sum_{i\ge j}\tau_i,\qquad
0\le\sum_{i\ge j}\tau_i
 \le c_j+\frac3{p_j\log p_j}+(\log2)\lambda(A_j).
\tag{AVB21}
\]
For the inequality, use $\sum b_i\le L_j+(\log2)\lambda(A_j)$ and
$L_j-e_j\le3/(p_j\log p_j)$. There is no subtraction of divergent
positive series.

Choose a literal legal successor-class competitor on every edge:
\[
X_i=
 \begin{cases}
 N_i,&p_{i+1}\mid N_i,\\
 p_{i+1}N_i/p_i,&p_{i+1}\nmid N_i,
 \end{cases}
\qquad
\eta_i=v_{i+1}-F(X_i)\ge0.
\tag{AVB22}
\]
The first case is precisely a plateau by (AVB14), with $\eta_i=0$
and $\tau_i=c_i-c_{i+1}+b_i$.
In the second case let $k_i=v_{p_i}(N_i)$.
Finite Euler subtraction, removing the actual terminal $k_i$-layer,
gives exactly
\[
\tau_i=\eta_i+c_i-\ell_{p_i,k_i}.
\tag{AVB23}
\]
Thus $0\le\eta_i\le\tau_i$ on every edge, including distinct nested
arrivals. The kth-layer correction and the plateau allowance are
retained; $\eta_i$ is a deficiency of a legal completed integer.

### Last label, uniform constants and the actual Stieltjes representation

Fix a source $N=N_p$, put $A=\log N$ and $s=P^+(N)$.
Since $s\ge p\ge29$ and $5040s\mid N$, feasibility gives
$v(s)\ge F(N)=v(p)$; value order gives equality.
Least attainment gives $N_s\le N$, while canonical clock order gives
$A_s\ge A_p$. Hence $N_s=N$.
More generally, the labels whose clocks are at most $A$ are exactly
the primes $29\le r\le s$. For $r\le p$ use clock order.
For $p<r\le s$, either this case is empty because the extra is nonempty
and $s=p$, or $N=N_A$ and the first-layer prime prefix gives $r\mid N$.
The legal meet comparison gives $N_r\mid N$, hence $A_r\le A$.
If $r>s$, clock order gives $A_r\ge A$, and equality would give
$N_r=N$, contradicting $r\mid N_r$ and $r\nmid N$.
Thus $s$ is the last label producing this integer. Plateau labels form
a consecutive finite block, whose last label is $s$; a nonempty extra
has only its own label.

The real first-layer cutoff $q_1(A)$ solves
$r_{q_1(A),1}=\lambda(A)$ as in ZE Definition 7.1.
The elementary strict bounds
$r_{A-1,1}>1/[A\log(A-1)]>\lambda(A)$ and
$r_{A,1}<\lambda(A)$ give
\[
A-1<q_1(A)<A.
\]
If the extra is nonempty, $s=p$ and $r_{p,1}\le\lambda(A)$.
The inequality $r_{p,1}>1/[(p+1)\log p]$ excludes $p\le A-1$,
so $s>A-1$.
If it is empty, $N=N_A$. Put $m=\lfloor(A-1)/2\rfloor\ge5$.
Bertrand gives a prime $m<q<2m\le A-1<q_1(A)$, so $q\mid N_A$.
In both cases,
\[
s>\frac A3;
\qquad
\text{in the empty-extra case }
s\ge q>m\ge\frac{A-3}2>\frac A3,\quad s<A.
\tag{AVB24}
\]
The comparison $(A-3)/2>A/3$ uses $A>11$, and $s<A$ uses
$\lambda(A)<r_{s,1}<\lambda(s)$.
An extra prime is not bounded above by $A$.

Relabel the same tail by choosing $j$ with $p_j=s$ and write
$e_s=e_j$, $L_s=L_j$, $u_s=e_s-L_s$.
Since $c_s<1/s<3/A$, $3/(s\log s)\le9/A$, and
$(\log2)\lambda(A)<1/A$, (AVB19)–(AVB23) imply
\[
\boxed{\quad |v(s)-\gamma-L_s|=|u_s|\le\frac9A,\qquad
 \sum_{i\ge j}\eta_i\le\sum_{i\ge j}\tau_i\le\frac{13}A.\quad}
\tag{AVB25}
\]
The upper side of (AVB19) is already less than $4/A$.
With $S_A=A^{11/10}$,
\[
\frac{1/A}{w(A)S_A}
 =A^{-1/10}\frac{(\log A)^2}{1+\log A}\longrightarrow0.
\tag{AVB26}
\]
The bound depends only on $A$, so its supremum over all actual sources
with clocks at least a real $T$ tends to zero as $T\to\infty$.
These are paid errors at the consumed scale. Neither $e_s$ nor $L_s$
is asserted individually small at that scale.

For this terminal tail, denote its cumulative logarithmic label mass by
\[
J_s(t)=\sum_{\substack{i\ge j\\A_{i+1}\le t}}\delta_i
 \quad(t\ge A).
\tag{AVB27}
\]
This local $J_s(t)$ has a real clock argument; the divisor deficit
$J_s(d)$ near the beginning of this note is a different function.
Last-label characterization proves $A_{i+1}>A$ for every $i\ge j$,
so $J_s(A)=0$. The function is right-continuous and locally finite:
$A_{i+1}\le t$ implies $p_{i+1}\le e^t/5040$, leaving only finitely
many labels on every compact interval. Simultaneous future clocks,
including repeated future plateaus, have one aggregated atom of mass
$\sum_{A_{i+1}=t}\delta_i$.

If $p_k$ is the last included successor label, telescoping gives
$J_s(t)=\log(p_k/s)$; if there are no included labels the mass is zero.
Since $5040p_k\le e^t$ and $5040s\le e^A$,
\[
0\le J_s(t)\le t-\log5040-\log s,\qquad
\lambda(t)J_s(t)\longrightarrow0.
\tag{AVB28}
\]
Finite Stieltjes integration by parts, with atoms in $(A,T]$, gives
\[
\int_{(A,T]}\lambda(t)\,dJ_s(t)
 =\lambda(T)J_s(T)+\int_A^T J_s(t)w(t)\,dt.
\]
The left side increases to the already proved convergent $L_s$ in
(AVB16)–(AVB18). Equation (AVB28) removes the boundary at infinity.
Consequently the actual representation is
\[
\boxed{\quad
L_s=\int_{(A,\infty)}\lambda(t)\,dJ_s(t)
    =\int_A^\infty J_s(t)w(t)\,dt<\infty.
\quad}
\tag{AVB29}
\]
This convergence follows from the all-branch value bound before the
integration-by-parts limit. The crude estimate $J_s(t)\le t$ would
not establish it, since $\int^\infty t\,w(t)\,dt$ diverges.

### Weighted nonnested jump width and its limitation

On a nonnested consecutive edge retain (AVB11), with
$N_i=p_iU_i$, $N_{i+1}=p_{i+1}V_i$,
$D_i=\log(V_i/U_i)$, $A=A_i$, $\delta=\delta_i$ and
$C=A_{i+1}=A+D_i+\delta$.
The two literal competitors define distinct nonnegative deficiencies
\[
\alpha_i=v_i-F(p_iV_i),\qquad
\beta_i=v_{i+1}-F(p_{i+1}U_i)=\eta_i.
\]
The equality with $\eta_i$ uses $k_i=1$ on this branch.
The exact comparisons are
\[
\begin{aligned}
\Delta v_i&=c_i-c_{i+1}+f(C)-f(C-\delta)+\alpha_i,\\
\Delta v_i&=c_i-c_{i+1}+f(A+\delta)-f(A)-\beta_i.
\end{aligned}
\]
Subtracting gives the complete bracket width
\[
\alpha_i+\beta_i
 =\int_0^\delta\int_0^{D_i}w(A+x+t)\,dt\,dx
 =\int_0^\delta[\lambda(A+x)-\lambda(A+D_i+x)]\,dx.
\tag{AVB30}
\]
Decrease of $w$ yields the lower bound $w(C)\delta D_i$.
Also $f(C)-f(C-\delta)\ge\delta\lambda(C)$ and
$f(A+\delta)-f(A)\le\delta\lambda(A)$, so the width is at most
$\delta[\lambda(A)-\lambda(C)]$. Enlarging the nonnegative subset sum
to the full telescope (AVB18) proves
\[
\sum_{\substack{i\ge j\\\text{nonnested}}}
 w(A_{i+1})\delta_iD_i
 \le\sum_{\substack{i\ge j\\\text{nonnested}}}(\alpha_i+\beta_i)
 \le(\log2)\lambda(A_j).
\tag{AVB31}
\]
This does not telescope over only the selected edges.

If $D_i=0$, the width forces $\alpha_i=\beta_i=0$.
If $D_i>0$, the legal integer $p_{i+1}U_i$ is strictly smaller than
the least attaining $N_{i+1}$, so $\beta_i>0$.
Least attainment provides no quantitative lower separation of their
real values. The distinction between $\alpha_i$, $\beta_i$ and the
all-branch $\eta_i$ matters: the $13/A$ budget controls replacement
deficiencies $\eta_i$, whereas $\alpha_i$ is controlled here by the
width, and is not that replacement deficiency.

For fixed $A,\delta$, the width in (AVB30) increases with $D$ to the
finite value $f(A+\delta)-f(A)$ as $D\to\infty$, whereas
$w(A+D+\delta)\delta D\to0$.
Thus (AVB31) weights remote jumps weakly and provides no clock mesh.
Nested branches, including distinct equal-value arrivals, remain outside
the nonnested width identity and are still included in (AVB25).

### Correct centered coupling with the original complement

Retain every prime-power reference weight and the unrestricted pressure:
\[
P(x)=\sum_{q^k\le x}\frac1{kq^k},\qquad
\mathscr S(c)=\sum_{q,k}(r_{q,k}-c)_+\log q,\qquad
R(x)=P(x)-\lambda(x)\psi(x)-\mathscr S(\lambda(x)).
\tag{AVB32}
\]
The pressure argument has $c>0$. Here $(z)_+=\max(z,0)$; a positive
part is multiplied by $\log q$.
The sums defining $P$ and the positive pressure are finite at each
admitted point. This is FIB §87.3 and §98.1, with the same pressure
as (QG4) and the original $R$ in (GAK39). The reference coefficient is
$1/(kq^k)$, whereas a $\psi$ or $\Lambda$ atom has mass $\log q$.
They have different roles.

On every compact interval $[a_0,b_0]\subset(1,\infty)$, a positive
minimum price and $r_{q,k}<1/(q^k\log q)$ give one common finite support
for all possible pressure terms and activation ties. There are also
only finitely many reference prime-power atoms.
At $x=q^k$ the jump of $P$ is exactly
$1/(kq^k)=\lambda(q^k)\log q$, so the jump of $\lambda\psi$
cancels it. Between atoms $(P-\lambda\psi)'=\psi w$.
The finite positive-part pressure is continuous at activation ties,
locally absolutely continuous, and has derivative $Kw$ almost
everywhere. Strict choices at the events do not change that derivative.
Thus $R$ is locally absolutely continuous and, for arbitrary endpoint
events and $B>A>1$,
\[
R(B)-R(A)=-\int_A^B Q(t)w(t)\,dt.
\tag{AVB33}
\]
No differentiation of an untruncated infinite pressure series is involved.

Let $H=B-A$, $a=\lambda(A)$, $b=\lambda(B)$ and
$\rho_A(u)=w(A+u)/w(A)$. Keep the original centered definitions
\[
T_\psi(A,H)=\int_0^H[\psi(A+u)-\psi(A)-u]\rho_A(u)\,du,
\quad
S_Q(A,H)=\int_0^H[Q(A+u)-Q(A)]\rho_A(u)\,du.
\]
The original effective-PNT/Mertens normalization of (GAK38) and FIB
§87.3 gives
\[
I_\psi(x)=\int_x^\infty(\psi(t)-t)w(t)\,dt
 =\gamma+f(x)-P(x)+\lambda(x)(\psi(x)-x).
\tag{AVB34}
\]
The convergent tail and its original Euler constant are retained.
Subtracting its tails over $[A,B]$ and then its initial centered value
gives the required identity with the full price-drop factor:
\[
\boxed{\quad
w(A)T_\psi(A,H)
 =I_\psi(A)-I_\psi(B)-(\psi(A)-A)(a-b).
\quad}
\tag{AVB35}
\]
Indeed the centered integrand is
$(\psi(t)-t)-(\psi(A)-A)$ and $\int_A^B w=a-b$.
Similarly (AVB33) yields
\[
w(A)S_Q(A,H)=R(A)-R(B)-Q(A)(a-b).
\tag{AVB36}
\]
These finite centered subtractions preserve the weak-reference initial
atom convention and do not assume an additional infinite-tail limit.

For the same actual source $N=N_s$ at $A=\log N$, write
\[
\delta_N=A-K(A)=\sum_{e\in E_N}h_e,\qquad
d_A(N)=\mathscr S(a)-W(N)+aA
       =\sum_{e\in E_N}(a-r_e)h_e.
\]
Use exactly the (QG1), (QG5) preoccupied inventory and loss:
\[
P_N(x)=\sum_{\substack{e\in E_N\\r_e>\lambda(x)}}h_e,\qquad
V_N(A,H)=\int_0^H P_N(A+u)\rho_A(u)\,du,
\]
\[
w(A)V_N=\sum_{e\in E_N}(r_e-b)_+h_e,\qquad
R_{\rm term}(N,B)=\sum_{e\in E_N}(b-r_e)_+h_e.
\tag{AVB37}
\]
Since every $r_e\le a$, scalar positive-part algebra gives, including
own-price and terminal ties,
\[
d_A(N)+w(A)V_N=(a-b)\delta_N+R_{\rm term}(N,B).
\tag{AVB38}
\]
This is exactly (QG6); the terminal residual is retained.

At its own clock, the unrestricted finite identity (GAK39), also
(OCQ13), gives
\[
I_\psi(A)+R(A)+d_A(N)=\gamma-F(N)=-e_s.
\tag{AVB39}
\]
It concerns this actual integer $N$, not just its subinventory $N_A$.
Adding (AVB35) and (AVB36), using
$\psi(A)-A+Q(A)=K(A)-A=-\delta_N$, and subtracting $w(A)V_N$,
then gives
\[
\begin{aligned}
w(A)(T_\psi+S_Q-V_N)
 &=I_\psi(A)+R(A)-I_\psi(B)-R(B)+(a-b)\delta_N-w(A)V_N\\
 &=-e_s-I_\psi(B)-R(B)-R_{\rm term}(N,B).
\end{aligned}
\tag{AVB40}
\]
Immediately consume (AVB25) and (AVB29), at the same last label
$s=P^+(N)$, by defining
\[
\Xi_s(B)=L_s+I_\psi(B)+R(B)+R_{\rm term}(N,B).
\]
The exact result is
\[
\boxed{\quad w(A)(T_\psi+S_Q-V_N)=-\Xi_s(B)-u_s,\qquad
 |u_s|\le9/A,\quad u_s=o(w(A)S_A)\text{ uniformly}.\quad}
\tag{AVB41}
\]
This pays the replacement of the actual terminal excess by its
actual Stieltjes integral. It does not pay $L_s$, $e_s$, the original
tail, $R(B)$ or the terminal residual separately.

For explicit singleton bookkeeping let $r=r_{s,1}$ and $h=\log s$.
The literal strict successor and clock are
$M_B=\operatorname{lcm}(N,N_B)$ and $Y=Y_N(B)=\log M_B$.
In both extra branches the exact formulas are
\[
\begin{aligned}
Y&=K(B)+\mathbf1_{r\le b}h, &
d_A(N)&=(a-r)_+h,\\
w(A)V_N&=\mathbf1_{r\le a}(r-b)_+h,&
R_{\rm term}(N,B)&=(b-r)_+h.
\end{aligned}
\tag{AVB42}
\]
The indicator in $V_N$ excludes an already active first layer.
When the extra is empty $r>a$ and all the displayed extra terms vanish.
At $r=a$ the forced extra has zero own-price defect but its full
$w(A)V_N=(a-b)h$. At $r=b$ it remains in $Y$ although both its
$V_N$ contribution and terminal residual vanish. At $r<b$ it remains
in $Y$ and has positive terminal residual. Missing neutral terminal
layers are excluded by $N_B$; deliberately adding them would change
the literal $Y$ and its terminal cost.

### A finite actual competitor consumes the jump budget at the same cost

Reuse the exact (QG3) finite identity for the same $N$:
\[
F(M_B)-F(N)=w(A)(T_\psi+S_Q-V_N)+C_B(Y),\qquad
C_B(y)=f(B)+b(y-B)-f(y)\ge0\quad(y>1).
\tag{AVB43}
\]
Here $Y=\log\operatorname{lcm}(N,N_B)$ is literal and need not equal $B$;
strict concavity gives $C_B(y)=0$ exactly when $y=B$.
The existing maximizing-multiple construction
[GoldenFutureExtensionMaximum](../../D5/S3/Arith/GoldenFutureExtensionMaximum.lean),
in particular golden_future_extension_maximum_attained, and
[GoldenColossalClosure](../../D5/S3/Arith/GoldenResource/GoldenColossalClosure.lean),
maximizes $W-b\log n$ over multiples of $N$ by installing all missing
positive-price layers. It is the fixed-price construction used in
(QG1)–(QG3), not an actual-$G$ optimization assertion.

Take a nonnested consecutive edge starting at $N=N_i=p_iU_i$.
Here the departing extra is nonempty, so its last label is $s=p_i$.
Let the literal integer $Z=p_iV_i$ have clock $z=A+D_i$.
Since $U_i\mid V_i$, $Z$ is a multiple of the same $N$, and
$F(Z)=F(N)-\alpha_i$. Fixed-price maximality gives
$W(M_B)-bY\ge W(Z)-bz$.
The identity
$W(X)-b\log X=F(X)+f(B)-bB-C_B(\log X)$
then gives
\[
F(M_B)-F(N)\ge-\alpha_i+C_B(Y)-C_B(A+D_i).
\tag{AVB44}
\]
The $C_B(Y)$ here is exactly the one in (AVB43). Cancelling that
same cost yields the finite, original-objective comparison
\[
T_\psi(A,H)\ge-S_Q(A,H)+V_N(A,H)
 -\frac{\alpha_i+C_B(A+D_i)}{w(A)}.
\tag{AVB45}
\]
From (AVB31) at $j=i$, $\alpha_i\le(\log2)\lambda(A)$, and
$\lambda(A)/w(A)=A\log A/(1+\log A)<A$. Therefore
\[
\boxed{\quad
T_\psi(A,H)\ge-S_Q(A,H)+V_N(A,H)
 -(\log2)A-\frac{C_B(A+D_i)}{w(A)}.
\quad}
\tag{AVB46}
\]
This is a real finite consumer of the weighted nonnested jump estimate.
To consume the actual competitor budget as well, let $\Omega_i$ denote
the width in (AVB30). On this edge $\alpha_i=\Omega_i-\eta_i$, so
(AVB45) is equivalently the bound
\[
T_\psi\ge-S_Q+V_N-\frac{\Omega_i+C_B(A+D_i)}{w(A)}
 +\frac{\eta_i}{w(A)},\qquad
0\le\frac{\eta_i}{w(A)}\le\frac{13}{A\,w(A)}=o(S_A).
\tag{AVB46C}
\]
The last estimate is uniform by (AVB25)–(AVB26). Thus the finite
comparison retains the actual replacement correction, and its omission
costs at most the paid $13/[A\,w(A)]$ allowance.
This uses $\beta_i=\eta_i$ only on the nonnested branch, and does not
replace $\alpha_i$ by $\eta_i$.
The nonnegative cost $C_B(A+D_i)/w(A)$ is still unpaid, and cofinality
does not provide nonnested departures beyond every required common
start. Even if that source supply and an $o(w(A)S_A)$ cost were supplied,
the $O(A)=o(S_A)$ error in (AVB46) would leave only the critical
coefficient $c_Q$, not any fixed $\kappa<c_Q$.
The strict $\beta_i>0$ at $D_i>0$ supplies no such uniform margin.

### Full shorter-Q quantifiers and the unpaid actual-source sign

For the remaining comparison specialize to the existing shorter scale
$H=A^{4/5}$, $B=A+H$ and $S_A=A^{11/10}=H^2/\sqrt A$.
Retain the ordinary GM input exactly as in (QGM): fixed
$\epsilon_{\rm GM}=1/60$, $\beta_{\rm GM}=7/12$, and constants
$C_{\rm GM},Y_0$ for which
\[
|\pi(y+v)-\pi(y)-v/\log y|
 \le C_{\rm GM}v e^{-(\log y)^{1/4}},\qquad
y\ge Y_0,\quad y^{7/12}\le v\le y^{99/100}.
\]
It is an absolute prime-counting error uniform in that range.
The conversion to $\theta$ retains
$O(v\log y\,e^{-(\log y)^{1/4}}+v^2/(y\log y))$, including its logarithmic
factor. The common finite support and growing-index derivative controls
of (QH1)–(QH10), the strict atom correction
$+\operatorname{atom}(y)-\operatorname{atom}(y+v)$, all higher actual
and reference layers, and the actual/reference square coefficients
$\sqrt2/4$ and $1/4$ are those already paid in (QH11)–(QH13).
They give (QQE), with one unknown common all-real start $A_*$:
\[
\left|\frac{S_Q(A,A^{4/5})}{S_A}-c_Q\right|
 \le C\mathcal F_Q(A),\qquad c_Q=\frac{\sqrt2-1}{4},
 \qquad A\ge A_*,
\]
\[
\begin{aligned}
\mathcal F_Q(A)={}&\frac1{\log A}+A^{-1/5}
 +\log A\,e^{-((\log A)/3)^{1/4}}+A^{-1/120}\\
 &+A^{-3/10}\log A+A^{-1/6}(\log A)^{4/3}
 +A^{-19/180}(\log A)^{43/36}.
\end{aligned}
\tag{AVB47}
\]
All seven terms tend to zero. One common start pays the GM threshold,
both square cutoffs, support, all growing-index length tests and the
error tolerance for every sufficiently large real $A$.
No numerical common start is supplied by this estimate.
Its control of $S_Q$ does not supply the main-scale signed $T_\psi$ input:
an absolute GM allowance there, divided by $S_A$, has size
$\sqrt A\log A\,e^{-c(\log A)^{1/4}}$ for a fixed $c>0$,
which is not $o(1)$. The exponent
$(\log A)/2-c(\log A)^{1/4}+\log\log A$ tends to $+\infty$.
This diagnoses an unpaid allowance, not the size or sign of the true
arithmetic error.

The singleton loss is uniform even when the forced prime is much larger
than $A$. If $V_N>0$, its sole extra has $b<r_{s,1}\le a$.
Since $r_{s,1}<\lambda(s)$ and $\lambda$ decreases, $s<B$.
Equation (AVB37) gives
$w(A)V_N\le(a-b)\log s<(a-b)\log B$.
Also $(a-b)/w(A)=\int_0^H\rho_A(u)\,du<H$, since $w$ decreases.
The zero-loss case is immediate. Thus, without a bound $\log s\le\log A$,
\[
0\le V_N(A,A^{4/5})<A^{4/5}\log(2A)
 =g(A)S_A,\qquad
g(A)=A^{-3/10}\log(2A)\longrightarrow0.
\tag{AVB48}
\]
This pays a uniform preoccupied loss. It does not pay a signed
$T_\psi$ allowance.

Combining (AVB41) and (AVB43) exposes the exact GA2 orientation:
\[
\boxed{\quad
\Xi_s(B)+u_s=F(N)-F(M_B)+C_B(Y)
 \ge C_B(Y)\ge0.
\quad}
\tag{AVB49}
\]
The inequality is actual GA2 at the same literal multiple $M_B$.
Reversing it would introduce the missing favorable sign.
In particular the paid $9/A$ and $13/A$ errors do not make
$\Xi_s(B)$ favorably negative.

The exact (QG7) finite Lambda kernel, at that same real $A$, is
\[
k_A(n)=\mathbf1_{A<n\le B}
       \frac{\lambda(n)-\lambda(B)}{w(A)},\qquad
D_0(A)=\frac{f(B)-f(A)-H\lambda(B)}{w(A)},\qquad
T_\psi=\sum_{n\ge1}\Lambda(n)k_A(n)-D_0(A).
\tag{AVB50}
\]
Its initial atom is excluded and its terminal atom has zero weight.
Every prime power $n=q^k$ has its full $\Lambda(n)=\log q$ mass.
Finite integration of
$\psi(t)-\psi(A)=\sum_{A<n\le t}\Lambda(n)$ proves the displayed
formula, including
$D_0(A)=\int_0^H u\rho_A(u)\,du$.
For any real $\kappa$ the exact same-source equivalence is
\[
T_\psi(A,A^{4/5})\ge-\kappa S_A
\ \Longleftrightarrow\
\Xi_s(B)+u_s\le w(A)[\kappa S_A-S_Q(A,H)+V_N(A,H)].
\tag{AVB51}
\]
When $\kappa<c_Q$ is fixed, the right side is
$-(c_Q-\kappa+o(1))w(A)S_A$, a strictly negative margin eventually.
Equation (AVB49) exhibits the opposite GA2 orientation. The desired
contradiction therefore still requires the following actual arithmetic
source-and-sign input:
\[
\boxed{\quad
\exists\text{ fixed }\kappa<c_Q\ \forall\text{ required real }T_0\
 \exists p\ge29\text{ prime}:\quad
 A_p\ge T_0,\qquad
 \sum_{n\ge1}\Lambda(n)k_{A_p}(n)
 \ge D_0(A_p)-\kappa A_p^{11/10}.
\quad}
\tag{AVB52}
\]
This input is unproved. The required start includes a common (QQD)
tolerance start, the uniform (AVB48) tolerance start and every additional
analytic transfer start. Clock cofinality from $N_p\ge5040p$ can pass
each unknown finite start, but it does not supply the favorable sign
in (AVB52).

For its precise consumer let $\varepsilon=(c_Q-\kappa)/4$.
Beyond the common starts, (AVB47)–(AVB48) give
$S_Q\ge(c_Q-\varepsilon)S_A$ and $V_N\le\varepsilon S_A$.
If (AVB52) supplied the additional $T_\psi\ge-\kappa S_A$ there,
then
\[
T_\psi+S_Q-V_N\ge\frac{c_Q-\kappa}{2}S_A,\qquad
F(M_B)-F(N)\ge\frac{c_Q-\kappa}{2}w(A)S_A+C_B(Y)>0.
\tag{AVB53}
\]
The contradiction is at a literal integer multiple of the selected
actual $N$; it uses no standalone theorem with the missing sign
silently assumed as a proved conclusion.

A finite positive average is an equivalent selection interface only
with the same source coverage. Precisely, for every required $T_0$,
take a finite set of actual labels with $A_p\ge T_0$ and nonnegative
weights $a_p$ of positive total weight. A proved inequality
\[
\sum_p a_p\sum_n\Lambda(n)k_{A_p}(n)
 \ge\sum_p a_p[D_0(A_p)-\kappa A_p^{11/10}]
\tag{AVB54}
\]
forces at least one positive-weight label to satisfy (AVB52), since
otherwise the finite sum of its strict failures is negative.
Conversely a single qualifying source gives this finite interface.
Neither inequality is supplied by cofinality or scalar means.
Duplicate plateau labels aggregate weight at one integer and create
no independent samples.

For clarity about an alternative transfer route, the actual weak-$\psi$
stability estimate for $X\ge1024$, $A,C\in[X,2X]$ and
$d=|C-A|\le X^{4/5}/2$ is
\[
|T_\psi(A,A^{4/5})-T_\psi(C,C^{4/5})|
 \le120X^{4/5}(d+1)\log X.
\tag{AVB55}
\]
One direct derivation writes
$Q_a(t)=\psi(t)-\psi(a)-(t-a)$ and $R_a(t)=w(t)/w(a)$ on
$I_a=[a,a+a^{4/5}]$. Put $L=X^{4/5}$ and $\ell_0=\log(3X)$.
The full prime-power count gives
$0\le\psi(v)-\psi(u)\le(v-u+1)\ell_0$ for $X\le u\le v\le3X$,
so $|Q_a(t)|\le5L\ell_0$.
For $C\ge A$, the symmetric-difference length of $I_A,I_C$ is at most
$3d$, including the full upper-endpoint motion. Its cost is at most
$15Ld\ell_0$. On their intersection,
$Q_C-Q_A=d-[\psi(C)-\psi(A)]$, costing at most $4L(d+1)\ell_0$.
Finally $|w'/w|\le4/X$ gives
$0\le R_C-R_A\le4d/X$, costing at most
$40dL^2\ell_0/X\le40dL\ell_0$.
Adding and using $\ell_0\le2\log X$ proves (AVB55).
The $+1$ retains an initial prime-power jump and cannot be removed
merely by continuity of the remaining weights.

Dividing (AVB55) by $X^{11/10}$ shows that
$d=o(X^{3/10}/\log X)$ would suffice for vanishing normalized transfer
error. A fixed-margin favorable center at cofinally many scales together
with paired actual clocks at that distance and all common starts would
therefore suffice. The favorable centers and their paired actual-source
coverage are both unpaid. This sufficient pairing is not inserted as a
premise of (AVB25), (AVB41), (AVB46) or (AVB52).
Bertrand label gaps, the weighted width and monotone cofinal clocks give
no such mesh; no stronger uniform mesh is asserted or required here.

### Source scope and the remaining full target

Euler factorization, positive-price prefix optimization, scalar strict
concavity, Bertrand, Gronwall and finite Stieltjes integration by parts
are standard inputs. The original pressure, $I_\psi$, $R$, same-integer
defect and finite lcm consumer are the existing FIB/ZE/NC interfaces
cited above. The project-derived addition is (AVB19)–(AVB25), the
all-branch actual-value and accumulated literal-competitor error package,
with (AVB29) and (AVB31) making its actual measure and weighted jump
content explicit. Its immediate substantive uses are (AVB41) and
(AVB45)–(AVB46). No global novelty or primary-proof claim is made.

The own-clock event sampling (OCQ1)–(OCQ14) above retains its own
post-event source $N_p=C_{b_p}$ and its separate unproved continuous
signed-head condition (OCQ10). Its (OCQ13) all-integer defect identity
is reused in (AVB39); its sample choice, seven-eighths zero ceiling
and conditional (OCQ14) consumer do not supply (AVB52).
The $N_p$ of this section instead denotes the least actual maximizer
on $\mathcal D_{5040p}$, as explicitly defined above.
No identification of those two source families is used.
Seven-eighths nonvanishing, almost-all centers and bounded multiplicative
correlations likewise supply no stated same-actual-source Lambda sign.

The conditional finite real-clock interval (GAK40)–(GAK51), through
$A=8\cdot10^{46}$, retains its original source/material premises and
each integer's defect in (GAK39). It is a finite interval and source
corollary. Neither it nor the earlier $7.2\cdot10^{46}$ interval is an
unbounded family start, a least-counterexample bound, or payment of
the unknown GM/QQE starts. A separately selected least global maximizer,
a least counterexample, and the cofinal forced-prime family are not
interchangeable sources.

All separate deletion comparisons here occur above the forced exponent
and stay in their stated multiple class with integer at least $3$.
Completed prime replacements are compared only after insertion and
in their legal opposite forced class; no bare forced-prime deletion
comparison is used. The proper-deletion bridge used for a global $n>5040$ source has its own full hypotheses:
a deletion that merely remains above $e$ need not remain above $5040$.
Restricted comparisons cannot replace that bridge, and no integer
replacement is imported from the wrong domain.

The paid errors are $u_s$ and the sum of actual $\eta_i$, at uniform
$o(w(A)S_A)$ precision. The unpaid estimates are the signed cancellation
in (AVB51)–(AVB52), its every-start source coverage, and, for the
nonnested finite-competitor route, source supply, the literal cost
$C_B(A+D_i)$ and a strict coefficient gain beyond the critical $c_Q$.
Formal analytic suppliers and their dependency verification are separate
from this ordinary exposition. The remaining signed estimates are needed for
an independent derivation of (AVB02) by this route.

## Project application: forced windows and exact pairing of actual maximizing multiples

Use the strict inventories, Euler layers, \(f,\lambda,w,K,\psi,Q\),
\(T_\psi,S_Q,V_N\) and concavity cost \(C_t\) of QH1–QH13 and
QG1–QG8. Write \(N_t^{\rm str}\) for that section's strict actual
integer \(N_t\), to distinguish it from a maximizing multiple. Thus
\(K(t)=\log N_t^{\rm str}\), actual equality layers are excluded, and
the reference \(\psi(t)=\sum_{q^k\le t}\log q\) is weak and includes
every prime power. All compact positive-price intervals have one common
finite layer support, including actual ties and reference atoms.

For \(n\ge3\), put \(F(n)=\log G(n)=W(n)-f(\log n)\). For an ordinary
prime \(p\ge29\), let
\[
\mathscr M_p=\mathop{\rm argmax}_{5040p\mid n,\ n\in\mathbb N_{>0}}F(n),
\quad v(p)=\max_{5040p\mid n}F(n),\quad
N_p^{\rm mult}=\min\mathscr M_p,\quad A_p^{\rm mult}=\log N_p^{\rm mult}.
\]
These are maxima of the **actual Robin ratio over the entire multiples
class**. They are distinct from the earlier event-indexed fixed-price
integers \(N_p=C_{b_p}\).

The completed all-branch deductions supply the following intermediate
inputs: actual attainment under the right-half-strip zero condition; for every maximizing tie
over multiples of \(m\ge3\), with clock \(A\),
\[
N=\operatorname{lcm}(m,N_A^{\rm str});
\]
the strict activation of all 5040 layers when \(m=5040p,\ p\ge29\);
and consequently
\[
N=\operatorname{lcm}(p,N_A^{\rm str}),\qquad
E_N\subseteq\{(p,1)\}.
\]
They also supply the global clock/value ordering of the **least**
sources, their finite constant-integer blocks, and the last-label bounds
used below. These all-branch and E1–E8 inputs are reused as recorded in
the [completed forced-window proof, §§2, 8–9](../ArithSums/trureturing2026extrawindowpairing.md).
Global least-source ordering does not assert global ordering of arbitrary
ties. The finite positive-prefix optimizer at an arbitrary positive price
is the existing
[golden_future_extension_maximum_attained](../../D5/S3/Arith/GoldenFutureExtensionMaximum.lean);
its private prefix construction realizes
\(\operatorname{lcm}(N,N_t^{\rm str})\) at price \(\lambda(t)\).
[GoldenColossalClosure](../../D5/S3/Arith/GoldenResource/GoldenColossalClosure.lean)
also has the exponent-max construction, at its base threshold. Neither
fixed-price result is substituted for actual-\(G\) attainment.

### Fixed ordinary suppliers and the forced window

Assume a nontrivial zeta zero lies in the right half-strip. The CNS oscillation input on CA integers, with
\(\Theta=\sup_{\rho\text{ a nontrivial zero of }\zeta}\Re\rho\),
supplies **one fixed**
\[
1-\Theta<b<\tfrac12,\qquad d>0,
\]
and arbitrarily large actual integer witnesses \(m\), with \(X=\log m\),
such that \(F(m)\ge\gamma+dX^{-b}\). Here \(0<b<1/2\), since
\(\Theta\le1\). This is the log-converted form of CNS
[arXiv:1112.6010v2](https://arxiv.org/abs/1112.6010v2), printed p.15,
whose underlying oscillation citation is **Robin 1983, [15], p.241**,
not the separate Robin 1984 criterion.

CNS equation (2), printed p.2, supplies the positive upper envelope.
Using the upper rounding \(0.6483\) also printed on p.15, let
\(K_R=0.6483e^{-\gamma}>0\). For every \(n\ge3\), \(A=\log n>1\),
\[
F(n)-\gamma\le\frac{K_R}{(\log A)^2}.
\]
This is an upper envelope with a positive error. Both published inputs
are ordinary suppliers; their underlying analytic proofs are not
reproved here.

Use QGM with its fixed \(\epsilon_{\rm GM}=1/60\) and
\(\beta=7/12\), for all real starts and only lengths
\(y^\beta\le h\le y^{99/100}\). Enlarge its unknown common start so
that its relative counting error is at most \(1/2\). Then every permitted
interval contains a prime, and eventually the next ordinary prime after
\(p\) is at most \(p+p^\beta\). This remains a label-spacing input.

For each qualifying witness \(X\), define
\[
\ell_X=\frac d8X^{1-b}\log X,\qquad
R_X=\exp\!\left(\sqrt{\frac{2K_R}{d}}X^{b/2}\right),\qquad
\mathcal P_X=\{p\text{ prime}:e^{\ell_X}\le p\le e^{2\ell_X}\}.
\tag{FW0}
\]
\(R_X\) is the **window clock ceiling**, distinct from the original
Robin residual \(R(t)\). In the local proofs abbreviate
\(\ell=\ell_X,\ R=R_X\).

**Theorem N1 (uniform full-domain confinement and label uniqueness).**
There is an unknown witness start \(X_0\) such that for every qualifying
\(X\ge X_0\), every \(p\in\mathcal P_X\), and **every**
\(N\in\mathscr M_p\), with \(A=\log N\),
\[
v(p)\ge\gamma+\frac d2X^{-b},\qquad
\ell\le A\le R,\qquad
N=pN_A^{\rm str},\qquad E_N=\{(p,1)\},\qquad P^+(N)=p.
\tag{FW1}
\]
The same actual integer cannot be a maximizing tie for a different
ordinary label \(q\ge29\), including a label outside this window.
For each fixed \(M>0\),
\[
\frac{e^\ell}{R^M}\longrightarrow\infty
\tag{FW2}
\]
along the witnesses; its eventual start is independent of \(p\) and tie.

*Proof.* Set \(m_0=\operatorname{lcm}(5040,m)\),
\(d_0=\log(m_0/m)\in[0,\log5040]\), and take the literal integer
\(D_p=pm_0\). This is a legal multiple of \(5040p\), even when \(p\)
already divides \(m_0\). With \(k=v_p(m_0)\), exact Euler telescoping gives
\[
F(D_p)-F(m)=W(m_0)-W(m)+\ell_{k+1}(p)
 -[f(X+d_0+\log p)-f(X)].
\]
The two Euler increments are nonnegative. Since \(\lambda\) decreases,
the last cost is at most
\[
\frac{d_0+\log p}{X\log X}
\le\frac d4X^{-b}+\frac{\log5040}{X\log X}
\le\frac d2X^{-b}
\]
eventually, uniformly over the window. Thus \(F(D_p)\) has the required
floor. This uses the \((k+1)\)-st layer, not an absent-prime assumption.

For any integer with clock \(A>R\), the upper envelope is strictly below
that floor, since \(K_R/(\log R)^2=(d/2)X^{-b}\). In particular \(D_p\)
has clock at most \(R\). The nonempty finite set of multiples of
\(5040p\) with clock at most \(R\) therefore attains the entire
infinite-domain maximum, and contains all its ties. The lower clock
bound follows from \(N\ge5040p\); equality at the upper bound is retained.

Write \(a_R=\sqrt{2K_R/d}\). Then
\[
\frac{\ell}{\log R}
=\frac d{8a_R}X^{1-3b/2}\log X\longrightarrow\infty.
\]
Hence \(\ell-M\log R\to\infty\) for every fixed \(M\), proving FW2.
In particular \(p>2R\) eventually. For any tie, \(A\le R<p\), so
\(r_1(p)<\lambda(p)<\lambda(A)\). The reused strict 5040 activation
and all-branch characterization give \(N=pN_A^{\rm str}\), with exactly
one strictly inactive occupied extra. Every prime of \(N_A^{\rm str}\)
is \(<A\le R\), so \(P^+(N)=p\). If the same integer maximized another
label \(q\), its same own-clock nonempty extra set would be contained
in both \(\{(p,1)\}\) and \(\{(q,1)\}\), forcing \(q=p\). ∎

### One finite literal core and all choices of window ties

Define the common finite set and its real-parameter envelope by
\[
\mathcal C_X=\{u\in\mathbb N_{>0}:5040\mid u,\ \log u\le R,\
       \forall q\text{ prime},\ q\mid u\Rightarrow q\le R\},
\qquad
\mathcal V_X(h)=\max_{u\in\mathcal C_X}\{W(u)-f(\log u+h)\}
\quad(\ell\le h\le2\ell).
\tag{FW3}
\]
The set is nonempty eventually, since it contains 5040.

**Theorem N2 (exact envelope and all-choice ordering).**
For every sufficiently large qualifying witness and every
\(p\in\mathcal P_X\),
\[
v(p)=c_p+\mathcal V_X(\log p),\qquad c_p=\ell_1(p).
\tag{FW4}
\]
Multiplication by \(p\) is a bijection from **all** active cores at
\(\log p\) to \(\mathscr M_p\), preserving leastness.
The envelope is strictly decreasing and convex. If \(h_1<h_2\), every
active core clock at \(h_1\) is at most every active core clock at \(h_2\).
In particular, for any choices
\(N=pU\in\mathscr M_p,\ N'=rV\in\mathscr M_r\) at \(p<r\) in the window,
\[
A=\log N<C=\log N',\qquad U\mid V,\qquad
C-A=\log(V/U)+\log(r/p).
\tag{FW5}
\]
At a real \(h\), if active core clocks have extrema \(a_{\min},a_{\max}\),
the left/right derivatives and subgradient interval are
\[
\mathcal V'_{X,-}(h)=-\lambda(h+a_{\min}),\qquad
\mathcal V'_{X,+}(h)=-\lambda(h+a_{\max}),\qquad
\partial\mathcal V_X(h)=
[-\lambda(h+a_{\min}),-\lambda(h+a_{\max})].
\tag{FW6}
\]

*Proof.* FW1 puts every full-domain tie in the form
\(pN_A^{\rm str}\), whose core lies in \(\mathcal C_X\), including all
5040 layers. Conversely every \(u\in\mathcal C_X\) makes \(pu\) legal;
\(p>R\) makes \(p\) absent from that core, so its Euler factor is exactly
\(c_p\). Taking maxima proves both the identity and the full tie
bijection, rather than replacing the multiples domain by a restriction.

Each summand of FW3 has derivative \(-\lambda(\log u+h)<0\) and
second derivative \(w(\log u+h)>0\). Its finite maximum is convex and
strictly decreasing. If \(\log u>\log v\), the derivative of the
\(u\)-summand minus the \(v\)-summand is
\(\lambda(\log v+h)-\lambda(\log u+h)>0\). If \(u\) is active at
\(h_1\), that difference is strictly positive at \(h_2>h_1\).
\(v\) cannot be active there. This proves the all-choice order.
At actual labels, \(C>A\) follows after adding the strictly larger
label clock. Since \(U=N_A^{\rm str}\) and \(V=N_C^{\rm str}\),
monotonicity of strict inventories gives \(U\mid V\) and FW5.

The one-sided derivatives of a finite convex maximum are respectively
the minimum and maximum active derivatives, giving FW6. Actual active
cores remain a finite set of literal integers; intermediate subgradients
need not be clocks of integer cores. No assertion identifying different
ties at one parameter is used. ∎

### Literal replacements and their arriving-scale deficiencies

Let \(p<r\) be consecutive ordinary primes, both in \(\mathcal P_X\),
and choose any of their maximizing ties. Use
\[
N=pU,\quad N'=rV,\quad A=\log N,\quad C=\log N',\quad
\delta=\log(r/p)>0,\quad D=\log(V/U)\ge0,
\]
\[
Z=pV,\quad z=\log Z=A+D=C-\delta,\quad
\varepsilon=F(N)-F(Z),\quad
\varepsilon_r=F(N')-F(rU).
\tag{FW7}
\]
\(Z\) is a literal multiple of the **same original** \(N\).

**Theorem N3 (rectangle identity and uniform arrival errors).**
The sources \(N,N'\) are distinct and neither divides the other.
Both deficiencies in FW7 are nonnegative, and
\[
\varepsilon+\varepsilon_r
=\int_0^\delta\int_0^D w(A+s+t)\,dt\,ds
\le\delta\lambda(A).
\tag{FW8}
\]
Their cross-label value drop satisfies
\[
0<v(p)-v(r)\le\delta[1/p+\lambda(A)].
\tag{FW9}
\]
Put \(E_X=e^{-5\ell/12}\). Uniformly over these pairs and all tie choices,
\[
0<\delta\le E_X,\qquad
0\le\varepsilon\le\frac{E_X}{\ell\log\ell},
\tag{FW10}
\]
\[
\frac{\varepsilon}{w(C)},\ \frac{\varepsilon}{w(z)}
\le\frac{E_XR^2\log R}{\ell\log\ell}\longrightarrow0,
\qquad
\frac{\varepsilon}{w(C)C^{11/10}},\
\frac{\varepsilon}{w(z)z^{11/10}}
\le\frac{E_XR^{9/10}\log R}{\ell\log\ell}\longrightarrow0.
\tag{FW11}
\]
For each fixed \(M>0\), \(\delta R^M\) and \(\varepsilon R^M\)
tend uniformly to zero. No hypothesis controlling \(C/A\) is needed.

*Proof.* Both cores have primes at most \(R<p<r\), so each source
lacks the other's label prime. FW5 gives \(U\mid V\), making \(Z=pV\)
legal in \(N\)'s multiples class, and \(rU\) legal in the \(r\)-class.
Actual maximality gives the nonnegative deficiencies. The two label Euler
factors cancel in their sum, leaving
\[
f(A+D)-f(A)-f(A+D+\delta)+f(A+\delta).
\]
Twice integrating \(f''=-w\) gives FW8; integrating the inner curvature
over its full half-line bounds it by
\(\int_0^\delta\lambda(A+s)\,ds\le\delta\lambda(A)\).
Also
\[
F(pV)-F(rV)=c_p-c_r+f(C)-f(C-\delta)>0.
\]
Comparing with the legal \(rU\) bounds the drop by
\(c_p-c_r+f(A+\delta)-f(A)\).
The exact identity
\[
c_p-c_r=\int_{\log p}^{\log r}\frac{du}{e^u+1}\le\delta/p
\]
proves FW9.

GM is applied at length \(p^\beta\), inside its permitted range; thus
\(r\le p+p^\beta\) and
\(\delta\le p^{-5/12}\le E_X\). This gives FW10. For every
\(t\in[\ell,R]\),
\[
w(t)\ge\frac1{R^2\log R},\qquad
w(t)t^{11/10}\ge\frac1{R^{9/10}\log R}.
\]
Together with \(A\le z<C\le R\), these give the explicitly expanded
arrival estimates FW11. All their ceilings vanish because
\(\log R=o(\ell)\), as do the fixed-\(M\) bounds. The cross-label
drop itself has normalized bound
\[
\frac{v(p)-v(r)}{w(C)C^{11/10}}
\le E_XR^{9/10}\log R
       \left[e^{-\ell}+\frac1{\ell\log\ell}\right]\longrightarrow0.
\]
Thus its strictness supplies no fixed normalized gain. If \(D=0\),
\(Z=N\) and both deficiencies vanish. When \(D>0\),
\(\varepsilon=0\) may still be a same-domain tie; choosing the least
arrival gives \(\varepsilon_r>0\), without a quantitative margin. ∎

### Exact integer rigidity and the signed compensated contact

**Theorem N4 (literal pairing without clock-ratio control).**
For every sufficiently large qualifying window and every FW7 pair,
\[
M_z=\operatorname{lcm}(N,N_z^{\rm str})=Z,\qquad
\log M_z=z,\qquad
N_t^{\rm str}=V\quad(z\le t\le C).
\tag{FW12}
\]
In particular the original arriving clock \(C\) is exactly
\(\delta\) after this optimizer clock. \(Z\) need not be GA2 or a
canonical maximizing source.

For the **canonical least sources**, let \(p=p_j\) be the departure's
last label and reuse the E1–E8 right-continuous arriving-clock sum
\[
J_p(t)=\sum_{\substack{i\ge j\\ A_{p_{i+1}}^{\rm mult}\le t}}
             \log(p_{i+1}/p_i),
\]
where \(p_i\) run through successive ordinary prime labels. Then
\[
J_p(t)=0\quad(A\le t<C),\qquad J_p(C)=\delta.
\tag{FW13}
\]
With \(Y_N(t)=\log\operatorname{lcm}(N,N_t^{\rm str})\), the compensated
endpoint and the preceding integral are exactly
\[
Y_N(C)-C+J_p(C)=0,\qquad
\int_z^C[Y_N(t)-t+J_p(t)]w(t)\,dt=-C_C(z)<0.
\tag{FW14}
\]

*Proof.* Monotonicity and FW5 give
\(U\mid N_z^{\rm str}\mid V\). The label \(p>C\) is absent from these
cores. Thus \(M_z=pN_z^{\rm str}\mid Z=pV\), and its clock \(y\)
satisfies \(A\le y\le z\).

Reuse the literal finite positive-prefix optimizer at price \(\lambda(z)\).
Its deficiency against this same \(Z\) is
\[
\Delta_z=[W(M_z)-\lambda(z)y]-[W(Z)-\lambda(z)z]\ge0.
\]
Directly at these integers, with
\(C_z(y)=f(z)+\lambda(z)(y-z)-f(y)\), one obtains
\[
\varepsilon=[F(N)-F(M_z)]+C_z(y)+\Delta_z.
\tag{FW15}
\]
All three terms are nonnegative: \(M_z\) is an actual multiple of the
actual-GA2 integer \(N\), the cost is concave-tangent cost, and the last
term is fixed-price deficiency. For \(y\le z\),
\[
C_z(y)=\int_y^z(t-y)w(t)\,dt\ge\tfrac12w(z)(z-y)^2.
\]
Consequently the *actual common ceiling* in FW11 gives
\[
(z-y)^2\le
\frac{2E_XR^2\log R}{\ell\log\ell}\longrightarrow0.
\tag{FW16}
\]
Eventually \(z-y<\log2\), uniformly. Since \(Z/M_z\) is a positive
integer, any failure of equality would give \(Z/M_z\ge2\), contradicting
FW16. Therefore \(M_z=Z\) exactly. Cancelling the literal common factor
\(p\) gives \(N_z^{\rm str}=N_C^{\rm str}=V\).
Monotonicity gives equality on the **closed** interval \([z,C]\).
A missing equality layer at \(z\) would become strictly active before
\(C\), contradicting it. A missing tie at \(C\) remains excluded and has
zero terminal pressure.

For canonical sources, FW1 makes both label blocks singletons, including
possible labels outside the window. Their global least-source clock
order, and consecutiveness of \(p,r\), give no arriving-clock atom in
\([A,C)\) and exactly the mass \(\delta\) at \(C\). A later label at
the same clock would produce the same integer as \(N'\), contradicting
FW1's label uniqueness. This proves FW13 with weak arrival indexing;
no general plateau masses are omitted.

On \([z,C]\), \(Y_N(t)=z\). Before \(C\) the compensated integrand is
\(z-t\), and at \(C\) it jumps to \(z-C+\delta=0\). Its integral is
\(-\int_z^C(t-z)w(t)\,dt=-C_C(z)<0\).
The single endpoint atom has zero ordinary integration measure.
The uncorrected envelope integrals from \(A\) to \(z\) and to \(C\),
using the existing finite lcm identity, are respectively
\(-\varepsilon\) and \(-\varepsilon-C_C(z)\).
No divergent tail integrals are subtracted.

The small retained cost also satisfies
\[
0<C_C(z)\le\tfrac12w(z)\delta^2,\qquad
\frac{w(z)}{w(C)}\le e^{4\delta/z}\longrightarrow1.
\]
Here the bound \(|w'/w|\le4/t\) applies once \(t\ge e\). Hence eventually
\[
\frac{C_C(z)}{w(C)C^{11/10}}
\le\frac{\delta^2}{C^{11/10}}\longrightarrow0,
\qquad C_C(z)\le\tfrac12w(\ell)E_X^2.
\]
These uniform estimates retain the negative sign in FW14. ∎

### Cofinal literal forward successors and real-base transport

**Theorem N5 (cofinal exact pairing and a nontrivial forward integer).**
For every finite common start \(T\), and every finite collection of
supplier or tolerance starts, there is a sufficiently large qualifying
window and a canonical FW7 pair with \(A,z,C\) beyond all these starts.
For each such pair put
\[
h=z^{4/5},\quad B_z=z+h,\quad
L=pN_{B_z}^{\rm str},\quad Y=\log L.
\]
Then, eventually and uniformly,
\[
N\mid Z\mid L,\qquad L>Z\ge N,\qquad
V_Z(z,z^{4/5})=0,\qquad V_{N'}(C,C^{4/5})=0.
\tag{FW17}
\]
Applying the existing exact QG accounting at this same \(Z\), and then
subtracting its deficiency against this same original \(N\), gives
\[
F(L)-F(N)
=w(z)[T_\psi(z,z^{4/5})+S_Q(z,z^{4/5})]
       +C_{B_z}(Y)-\varepsilon.
\tag{FW18}
\]
The actual terminal clock \(Y\) and its full nonnegative cost are retained.
At the arriving original source \(N'\), its own literal successor is
\(rN_{C+C^{4/5}}^{\rm str}\).

*Proof.* GM at the real start \(e^\ell\), length \(e^{\beta\ell}\),
gives a prime \(p\) just above \(e^\ell\); GM at \(p\) gives its next
prime \(r\). Eventually \(r<4e^\ell<e^{2\ell}\), so both belong to
\(\mathcal P_X\). Since \(A,z,C\ge\ell\to\infty\), the unbounded
actual witness clocks pass any finite collection of starts together.
These are the original canonical maximizing integers, not the oscillation
seed \(m\) or its padded comparator \(D_p\). FW1 supplies cofinal
extra-bearing canonical source blocks.

FW12 gives \(N_z^{\rm str}=V\), so \(Z=pV\) divides \(L\).
Since \(p>2R\) and \(B_z<2z\le2R\), its unique occupied extra remains
strictly below the price throughout \([z,B_z]\). Thus its entire
preoccupied loss is exactly zero. The same argument with \(r,C\) proves
the arriving source's zero loss. The finite QG2–QG3 accounting only
requires \(N_z^{\rm str}\mid Z\), the strict initial core and the actual
literal successors; GA2 of \(Z\) is not needed. It therefore gives FW18.
All initial \(K(z)\) terms cancel as in QG3; \(K(z)=z\) is not assumed.

For strict nontriviality apply GM at the real start \(z+h/3\) with length
\(h/3\). Its permitted-length inequalities hold eventually because
\(7/12<4/5<99/100\). There is a prime
\[
z+h/3<q\le z+2h/3.
\]
Its first layer is absent from \(N_z^{\rm str}\), since \(q>z\).
Eventually \(q<B_z-1<q_1(B_z)\), by MS2's strict first cutoff enclosure,
so that layer belongs to \(N_{B_z}^{\rm str}\). Also \(q<p\).
Thus \(q\mid L/Z\), proving \(L>Z\) independently of any favorable sign.
This does not imply \(Z>N\), a positive \(D\), or GA2 of either forward
integer.

The Lambda term in FW18 is precisely QG7 evaluated at \((z,h)\):
it sums **every** prime power in \((z,B_z]\), with weight
\(\Lambda(n)[\lambda(n)-\lambda(B_z)]\), and subtracts
\(f(B_z)-f(z)-h\lambda(B_z)\). Its initial atom is excluded and its
terminal atom has zero weight. No prime-only or balanced-tent replacement
is made. If terminal equality layers of mass \(J\) are deliberately
installed, their Euler reward is \(\lambda(B_z)J\), the pressure integral
is unchanged, and the cost becomes \(C_{B_z}(Y+J)\). FW18 consistently
uses the strict successor with its original \(Y\). ∎

The completed real-base \(C_0=120\) estimate applies to **every real**
\(x\ge1024\), centers \(a,c\in[x,2x]\), and
\(|c-a|\le x^{4/5}/2\):
\[
|T_\psi(c,c^{4/5})-T_\psi(a,a^{4/5})|
\le120x^{4/5}(|c-a|+1)\log x.
\]
Reuse this estimate with the **actual real base** \(x=z\), \(a=z\),
\(c=C=z+\delta\). Eventually all its comparable-base hypotheses hold,
since \(\delta\le E_X\le1\). It yields the new uniform partner transfer
\[
\frac{|T_\psi(C,C^{4/5})-T_\psi(z,z^{4/5})|}{C^{11/10}}
\le240z^{-3/10}\log z
\le240\ell^{-3/10}\log\ell\longrightarrow0,\qquad
\frac{C^{11/10}}{z^{11/10}}\longrightarrow1.
\tag{FW19}
\]
The moving upper endpoint, weight normalization and initial prime-power
jumps are included in the reused estimate. Its indispensable \(+1\)
is retained even when \(\delta\) is tiny; \(\log Z\) is not assumed to
be a power of two. This applies to the full discontinuous \(\psi\),
not a Lipschitz surrogate.

### Consuming the cofinal extras at every fixed ratio

Enumerate the distinct canonical source blocks in label order as
\(\mathcal N_j\), with clocks \(\mathcal A_j\), last labels
\(p_j=P^+(\mathcal N_j)\), and next ordinary primes \(r_j\).
Let \(\mathcal C_j=A_{r_j}^{\rm mult}=\mathcal A_{j+1}\).
The reused all-branch replacement is the same-source literal integer
\[
\mathcal Z_j=\operatorname{lcm}(\mathcal N_j,N_{\mathcal C_j}^{\rm str}),
\qquad
\mathcal A_j\le\mathcal z_j=\log\mathcal Z_j\le\mathcal C_j.
\]
This definition preserves all branches, including zero-extra blocks.
Finite blocks and unbounded labels give
\(\mathcal A_j,p_j\to\infty\). The reused **departure last-label**
bounds are
\[
\mathcal A_j<3p_j,\qquad
E_{\mathcal N_j}=\varnothing\ \Longrightarrow\ p_j<\mathcal A_j.
\]
They are not applied at a small arrival label inside a zero-extra plateau.

**Theorem (cofinal geometry consumed from N1 and N5).**
Under the same ordinary RH-false suppliers,
\[
\forall q>1\ \forall T\
\exists j:\quad
T\le\mathcal A_j<\mathcal C_j\le q\mathcal A_j,\qquad
\mathcal A_j\le\mathcal z_j\le\mathcal C_j.
\tag{FW20}
\]
Here \(q\) is fixed first; starts may depend on it. Moreover every
sufficiently large qualifying witness window contains a canonical FW7
pair with \(C\le qA\).

*Proof.* Fix \(q>1\), and choose \(\rho=(1+q)/2\in(1,q)\).
If a zero-extra departure is followed by an extra arrival, that arrival
has the unique label \(r_j\). Its extra first layer cannot have
\(r_j\le\mathcal C_j-1\), by the strict first cutoff enclosure.
Consequently \(\mathcal C_j<r_j+1\). Label spacing and the zero-extra
departure's **last** label give
\[
\mathcal C_j<r_j+1\le p_j+p_j^\beta+1
 <\mathcal A_j+\mathcal A_j^\beta+1<q\mathcal A_j
\]
eventually.

Suppose the edges in FW20 were not cofinal. In a tail every
\(\mathcal C_j>q\mathcal A_j\), so no zero-extra block there can be
followed by an extra block. A zero-extra block would therefore force all
subsequent blocks to have zero extra, contrary to N5's cofinal extras.
This tail must consist wholly of extra blocks. Each arrival then has a
unique label, so \(p_{j+1}=r_j\) are consecutive ordinary primes.
Enlarge the tail until \(p_{j+1}\le\rho p_j\).
For all \(k\ge1\), iteration and the last-label bound would give
\[
q^k\mathcal A_j<\mathcal A_{j+k}<3p_{j+k}\le3\rho^kp_j,
\]
impossible since \(q/\rho>1\). This proves the cofinal assertion.

For the window assertion take
\[
k_X=\left\lfloor\frac{\log(R/\ell)}{\log q}\right\rfloor+1,
\qquad q^{k_X}\ell>R.
\]
The initial \(p_0\) constructed in N5 has
\(\log p_0\le\ell+\log2\). Its actual successive primes satisfy
\[
\log p_i\le\ell+\log2+iE_X<2\ell
\qquad(0\le i\le k_X)
\]
by induction using GM at each permitted label and \(k_XE_X\to0\).
The inequality simultaneously justifies their window membership.
FW1 gives \(k_X+1\) distinct canonical clocks in \([\ell,R]\).
If all their consecutive edges had \(C>qA\), the last clock would exceed
\(q^{k_X}\ell>R\). At least one edge has \(C\le qA\), and \(A\ge\ell\)
makes these edges cofinal. N4's ratio-free rigidity did not require this
additional geometry. ∎

In particular FW20 with \(q=2\) pays the premise of the completed
two-price cofinal geometry consumer recorded in the ordinary proof §8.
Its existing all-branch projection
\(\mathcal y_j=\log\operatorname{lcm}(\mathcal N_j,N_{\mathcal z_j}^{\rm str})\)
therefore obeys, cofinally,
\[
0\le\mathcal C_j-\mathcal y_j
\le8\,3^{5/24}\mathcal A_j^{7/24}\sqrt{\log\mathcal A_j}
      +\log(8\mathcal A_j)
=o\!\left(\frac{\mathcal A_j^{3/10}}{\log\mathcal A_j}\right).
\tag{FW21}
\]
Here \(\mathcal A_j\le\mathcal y_j\le\mathcal z_j\le\mathcal C_j
\le2\mathcal A_j\), so its real comparable base is
\(x=\mathcal y_j\). The same \(C_0=120\) estimate gives transfer
\(o(\mathcal C_j^{11/10})\). This consumes the existing conditional
consumer; its projection estimate is not reproved as a new theorem.
It is separate from the exact, ratio-free window pairing FW12.
FW20 is a fixed-ratio cofinal statement, not convergence on every edge
or a shrinking-rate mesh.

### The remaining full signed obligation

QQE/QQD, with all seven errors and their one unknown all-real tolerance
start, apply at the cofinal clocks just constructed:
\[
S_Q(z,z^{4/5})=(c_Q+o(1))z^{11/10},\qquad
c_Q=(\sqrt2-1)/4.
\]
This is reused FullQ, with both actual and reference higher powers and
the reference square subtraction intact. FW11 pays the same original
source's deficiency at the **arriving** scale, FW17 pays the occupied
loss exactly, and FW19 pays transport without discarding its atom cost.
Actual GA2 of \(N\), however, makes FW18 only the necessary **upper**
comparison
\[
w(z)[T_\psi(z,z^{4/5})+S_Q(z,z^{4/5})]
\le\varepsilon-C_{B_z}(Y).
\tag{FW22}
\]
No favorable lower coefficient follows.

The unchanged selected-source debt is one fixed \(\kappa<c_Q\) such that,
beyond **every** required common start \(T\), some original canonical
\(N_p^{\rm mult}\) has \(A_p^{\rm mult}\ge T\) and
\(T_\psi(A_p^{\rm mult},(A_p^{\rm mult})^{4/5})
\ge-\kappa(A_p^{\rm mult})^{11/10}\).
For this route its support may be confined to the proved cofinal window
sources; that favorable estimate on them is still unpaid. Alternatively
one owes a fixed positive normalized lower margin for the complete
\(w(z)(T_\psi+S_Q)-\varepsilon\) on cofinal proved partners.
FW19 would transport a supplied fixed favorable partner coefficient with
strict slack to the arriving original source; it supplies no such sign.

The existing E1–E8 last-label error budgets \(9/A\) and \(13/A\),
their already proved convergence, and the complete compensation are
unchanged. In particular the corrected E7 identity is reused:
\[
w(A)T_\psi=I_\psi(A)-I_\psi(B)
-(\psi(A)-A)[\lambda(A)-\lambda(B)].
\]
Its necessary comparison and the compensation do not make FW14's
negative local integral positive. No favorable finite nonzero
same-family weighted Lambda/tent average or positive localized
Tauberian estimate is obtained. Neither cofinal \(D>0\) or \(Z>N\),
nor the balanced-left placement \(z-z^{4/5}\ge A\), is supplied.
When a tent extends left of \(A\), its whole occupied crossing sum
remains; FW18 uses the valid forward interval instead.

All analytic starts here remain unknown; the source's separate
conditional finite interval through \(8\cdot10^{46}\) cannot pay them.
The literal sources, endpoint costs and full Lambda sign have not been
replaced by relaxed cores or different integers. The deductions above
are ordinary supplier-relative mathematics and carry no priority claim.
The full signed target
\[
\forall n\in\mathbb N,\quad n>5040\ \Longrightarrow\
I_\psi(\log n)+R(\log n)+d_{\log n}(n)>0
\]
is the desired conclusion of the signed argument.

## Project application: cofinal additive edges and the exact constant core

Under the right-half-strip zero condition, the CNS positive-oscillation and Robin upper-envelope
suppliers, the uniform Guth--Maynard Corollary 1.3 input, and the
[FW0--FW22/N1--N5 suppliers](../ArithSums/trureturing2026extrawindowpairing.md), this
appendix proves cofinal additive edges, exact constant cores, and their
finite forward consumer. It follows that full forced-window section and
uses the same original integer family, the factor \(5040\), and the same
Robin objective. These are project deductions relative to those ordinary
mathematical suppliers; they are not attributed to Nicolas or to the
cited analytic authors.

### Definitions and the supplier interface

For \(x>1\) put

\[
 f(x)=\log\log x,\qquad \lambda(x)=f'(x)=\frac1{x\log x},
 \qquad w(x)=-\lambda'(x)=\frac{\log x+1}{x^2(\log x)^2}.
\]

Thus \(f''=-w<0\), and \(w\) is positive and decreasing.  For an integer
\(n\ge3\), write

\[
 W(n)=\log\frac{\sigma(n)}n,\qquad F(n)=W(n)-f(\log n),
 \qquad G(n)=e^{F(n)}.
\]

For a prime \(q\) and \(k\ge1\), define the Euler-layer data

\[
 h_q=\log q,\quad
 \ell_{q,k}=\log\left(1+\frac1{q+\cdots+q^k}\right),\quad
 r_{q,k}=\frac{\ell_{q,k}}{h_q}.
\]

Finite Euler telescoping gives

\[
 W(n)=\sum_{(q,k)\,\mathrm{occupied\ in}\,n}\ell_{q,k}.
\]

The \(r_{q,k}\) decrease strictly in \(k\), and

\[
 0<r_{q,k}<\frac1{q^k\log q},\qquad r_{q,1}<\lambda(q).
\]

The strict actual inventory and its clock are

\[
 N_t^{\rm str}=\prod_q q^{\#\{k:r_{q,k}>\lambda(t)\}},
 \qquad K(t)=\log N_t^{\rm str},
\]

whereas the reference Chebyshev--von Mangoldt clock is weak:

\[
 \psi(t)=\sum_{q^k\le t}\log q,
 \qquad Q(t)=K(t)-\psi(t).
\]

Every compact interval in \((1,\infty)\) has a common finite support of actual layers,
actual equality layers, and reference prime powers.  These conventions are
the finite inventory and endpoint conventions of [FIB §§85, 87, 98](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md) and [ZE/5040, Definition 7.1, “各指数层的素数截止值”](../../docs/develop/theory/ZECKENDORF_EULER_5040.md).  Equality layers are
excluded from \(N_t^{\rm str}\); reference atoms at their endpoint are
kept with their weak convention.

The analytic suppliers used here are the following.  Under the right-half-strip zero condition,
put \(\Theta=\sup_{\rho\text{ a nontrivial zero of }\zeta}\Re\rho\), and
fix one \(1-\Theta<b<1/2\) and one \(d>0\) supplied by the positive
oscillation on CA integers of Caveney--Nicolas--Sondow. Since
\(1/2<\Theta\le1\), this gives \(0<b<1/2\). The primary is
[arXiv:1112.6010v2, printed p.15](https://arxiv.org/abs/1112.6010v2),
whose cited oscillation input is Robin 1983, [15], p.241.  The stable project source is the [CNS source note](../Arith/caveney2012sacaga.md).  There are arbitrarily large
actual witness integers \(m\), with \(X=\log m\), for which
\[
 F(m)\ge\gamma+dX^{-b}.
\]
The same original Robin upper envelope, in the normalization used by the
comparison file, supplies a constant \(K_R=0.6483e^{-\gamma}\) with
\[
 F(n)-\gamma\le\frac{K_R}{(\log\log n)^2}
 =\frac{K_R}{(\log(\log n))^2}
 \qquad(n\ge3).
\]
Writing \(A=\log n\), the denominator in the last display is
\((\log A)^2\).  No proof of either published analytic input is repeated.

We also use the uniform Corollary 1.3 of Guth--Maynard, as recorded in the [project GM source note](../Analytic/guthmaynard2024largevalues.md),
[arXiv:2405.20552v2](https://arxiv.org/html/2405.20552v2), with
\(\epsilon=1/60\) and \(\beta=7/12\): for every sufficiently large real
\(y\) and every \(y^\beta\le v\le y^{99/100}\),
\[
 \left|\pi(y+v)-\pi(y)-\frac v{\log y}\right|
 \le C_{\rm GM}v\exp\!\bigl(- (\log y)^{1/4}\bigr).
\]
Increase its one unknown common start until
\(C_{\rm GM}\log y\exp(- (\log y)^{1/4})\le1/2\) for every later real
\(y\). Then every permitted interval contains a prime.  That is the only use of this supplier in the counting
argument.

For a qualifying witness define
\[
 \ell=\frac d8X^{1-b}\log X,
 \qquad
 R=\exp(a_RX^{b/2}),\quad a_R=\sqrt{2K_R/d},
 \qquad
 \mathcal P_X=\{p\text{ prime}:e^\ell\le p\le e^{2\ell}\}.
\]
Here \(R\) is a window clock ceiling, not the original signed residual
\(R(t)\).  The accepted FW/N1 supplier says that, after one common
unknown start, every \(p\in\mathcal P_X\) and every maximizing tie in
the full class of positive multiples of \(5040p\) has
\[
 \ell\le A=\log N\le R,\qquad N=pN_A^{\rm str},\qquad
 E_N=\{(p,1)\},\qquad P^+(N)=p,
\]
and that no such integer is a maximizing tie for a different ordinary
label.  The accepted N2 supplier gives, for \(p<r\) in the same window
and any choices of maximizing ties,
\[
 N=pU,\quad N'=rV,\quad A=\log N<C=\log N',\quad U\mid V,
 \quad C-A=\log(V/U)+\log(r/p).
\]
For \(p\ge29\), denote the full multiples class and its canonical source by
\[
 \mathscr M_p=\mathop{\rm argmax}_{5040p\mid n,\ n\in\mathbb N_{>0}}F(n),
 \qquad N_p^{\rm mult}=\min\mathscr M_p,
 \qquad A_p^{\rm mult}=\log N_p^{\rm mult}.
\]
All cofinal and global source conclusions below use these **least
full-domain maximizers**. The N2 all-choice ordering inside a qualifying
window applies, in particular, to these canonical choices; it is not a
global order assertion for arbitrary ties. Each source is actual GA2,
because every positive integer multiple remains in its full \(5040p\)
class. The reused global least-source order and the N1 label uniqueness
make each window source a singleton label block, with last label
\(P^+(N_p^{\rm mult})=p\). Thus consecutive ordinary primes in a window
produce genuine consecutive last-label blocks of the original canonical
family. These are actual maximizers, not fixed-price optimizers or
oscillation padding integers.

The elementary padding behind the window statement is recalled for
source clarity.  Let \(m_0=\operatorname{lcm}(5040,m)\),
\(d_0=\log(m_0/m)\le\log5040\), and \(D_p=pm_0\).  If
\(k=v_p(m_0)\), then
\[
 F(D_p)-F(m)=W(m_0)-W(m)+\ell_{p,k+1}
 -[f(X+d_0+\log p)-f(X)].
\]
The Euler increments are nonnegative and the last term is at most
\((d_0+\log p)/(X\log X)\).  Since \(\log p\le2\ell\), this is at most
\(dX^{-b}/2\) for all sufficiently large witnesses.  Hence every
\(p\)-class has a member above the floor
\(\gamma+dX^{-b}/2\).  The Robin envelope is below that floor once
\(A>R\), because \(K_R/(\log R)^2=dX^{-b}/2\).  The finite part
\(A\le R\) therefore contains every full-domain maximizing tie.  Finally
\[
 \frac{\ell}{\log R}=\frac d{8a_R}X^{1-3b/2}\log X\longrightarrow\infty,
\]
so \(e^\ell/R^M\to\infty\) for every fixed \(M>0\), uniformly over the
window.  In particular \(p>2R\) eventually.

Under these same RH-false suppliers, the finite arithmetic conclusions
to be proved are

\[
\boxed{\begin{gathered}
 \text{for every fixed }\alpha>0\text{ there are cofinally many canonical}\\
 \text{original-source edges }0<C-A\le A^\alpha,\\
 \text{and cofinally many such edges }0<C-A<\log2\text{ with }U=V.
\end{gathered}}
\tag{CW0}
\]

The rest of the appendix proves this box and its exact consumer.

### Membership before counting

The next lemma is the point at which the prime count is used.  It is
proved before either the fixed-\(\alpha\) or the \(\log2\) pigeonhole
count, so no prime is counted merely because it was presumed to lie in
the window.

At \(y=e^\ell\) and \(v=e^{\beta\ell}\), the uniform GM estimate gives a
prime \(p_0\) with
\[
 e^\ell<p_0\le e^\ell+e^{\beta\ell},
 \qquad \log p_0\le\ell+\log2
\]
for large \(\ell\).  Let \(p_{i+1}\) be the actual next ordinary prime
after \(p_i\).  Whenever \(p_i\ge e^\ell\), apply GM at \(y=p_i\) with
\(v=p_i^\beta\).  This interval is permitted and contains a prime, so
\[
 0<\delta_i:=\log\frac{p_{i+1}}{p_i}
 \le\log(1+p_i^{\beta-1})
 \le p_i^{-5/12}\le E,
 \qquad E=e^{-5\ell/12}.
\]
For every specified finite \(k\), induction gives
\[
 \log p_i\le\ell+\log2+iE\qquad(0\le i\le k).
\]
Indeed the successor remains at least \(e^\ell\), and the displayed
bound is precisely the logarithm of the multiplicative successor
estimate.  If \(kE\to0\), choose the witness after the supplier starts
and with \(\ell>\log2+kE\).  Then all \(p_0,\ldots,p_k\) lie in
\([e^\ell,e^{2\ell})\), before any counting conclusion is drawn.  This
finite induction does not assert that an infinite sequence remains in one
fixed window.

For later use, the estimate \(ER^M\to0\) follows directly from
\(\log R=o(\ell)\).  It is uniform for each fixed \(M\), but no uniformity
in a moving \(M\) is claimed.

### The fixed-\(\alpha\) cofinal edge

Fix \(\alpha>0\) before choosing the witness.  Put
\[
 k_\alpha=\left\lceil\frac R{\ell^\alpha}\right\rceil+1.
\]
Then
\[
 k_\alpha E\le E\left(\frac R{\ell^\alpha}+2\right)\longrightarrow0.
\]
The preceding finite induction therefore puts \(p_0,\ldots,p_{k_\alpha}\)
inside \(\mathcal P_X\). Let \(N_i=N_{p_i}^{\rm mult}=p_iU_i\) and
\(A_i=\log N_i\) be the corresponding canonical least maximizers.  By the accepted N2
ordering, \(A_i<A_{i+1}\le R\), \(U_i\mid U_{i+1}\), and
\[
 A_{i+1}-A_i=\log(U_{i+1}/U_i)+\log(p_{i+1}/p_i)>0.
\]
If all \(k_\alpha\) edges had \(A_{i+1}-A_i>A_i^\alpha\), then, since
\(A_i\ge\ell\),
\[
 A_{k_\alpha}>A_0+k_\alpha\ell^\alpha>R,
\]
contradicting \(A_{k_\alpha}\le R\).  Thus one of these distinct
consecutive-label edges satisfies the claimed upper bound.  Since
\(\ell\to\infty\) along the CNS witnesses, choosing \(\ell\ge T\) gives
one with \(A\ge T\) for every finite \(T\).  This proves
\[
\begin{gathered}
 \forall\alpha>0\ \forall T\in\mathbb R\ \exists\text{ a consecutive}\\
 \text{canonical original-source edge with }A\ge T
 \text{ and }0<C-A\le A^\alpha.
\end{gathered}
\tag{CW1}
\]

The quantifiers in this statement are fixed-alpha quantifiers: the start
may depend on \(\alpha\) and on the supplier constants.  It does not say
that every edge has this spacing, that all \(\alpha\)'s work at one common
start, or that any long window has a mesh estimate.

### Exact \(\log 2\) rigidity

Now put
\[
 k_2=\left\lceil\frac{2R}{\log2}\right\rceil+1.
\]
The same membership induction applies because

\[
 k_2E\le\left(\frac{2R}{\log2}+2\right)E\longrightarrow0.
\]

Thus the \(k_2+1\) actual sources associated with
\(p_0,\ldots,p_{k_2}\) are all in the same admitted window.  If each of
the \(k_2\) edges had \(C_i-A_i\ge\log2\), telescoping would give
\[
 A_{k_2}\ge A_0+k_2\log2>2R,
\]
which contradicts \(A_{k_2}\le R\).  Select an edge with
\[
 0<C-A<\log2.
\]
For this edge \(U\mid V\), so \(j=V/U\) is a positive integer.  If
\(j\ge2\), then
\[
 C-A=\log j+\log(r/p)\ge\log2+\log(r/p)>\log2,
\]
which is impossible.  Consequently \(j=1\), and the exact arithmetic
identities are
\[
 U=V,\qquad D:=\log(V/U)=0,\qquad Z:=pV=pU=N,
 \qquad z:=\log Z=A,
\qquad \varepsilon:=F(N)-F(Z)=0.
\tag{CW2}
\]

The same choice can be made beyond every finite collection of analytic
or tolerance starts: choose a sufficiently large qualifying witness with
\(\ell\) above their maximum and satisfying the membership inequalities.
Thus the unchanged-core edges are cofinal in the original canonical
least-source family. Their sources remain distinct: \(N=pU\) and
\(N'=rU\), with \(p<r\). In fact \(C-A=\log(r/p)\le E\) on each
selected edge.  This proves a cofinal exact constant core, not a whole-window
common core, an every-edge equality, a long constant-core run, or a
cofinal assertion that \(D>0\) or \(Z>N\).

For reference, the counting argument is robust under a genuinely supplied
tolerance \(E_c=e^{-c\ell}\), \(c>0\): if the actual prime recurrence
gives \(\delta_i\le E_c\) and \(\log R=o(\ell)\), then
\(k_2E_c\to0\) and, for every fixed \(\alpha>0\),
\(k_\alpha E_c\to0\), so the same membership and both counting proofs
apply. This conditional observation
does not improve the supplied GM exponent and is not used as an input.

### The exact forward successor on the same original integer

Take one of the selected canonical constant-core edges. Its distinct
original integers are \(N=pU\) and \(N'=rU\), with \(p<r\); they share
only the core \(U=N_A^{\rm str}=N_C^{\rm str}\). Put
\[
 h=A^{4/5},\qquad B=A+h,\qquad
 L=pN_B^{\rm str},\qquad Y=\log L.
\]
Since \(B<2A\le2R<p\), the forced layer \((p,1)\) is absent from
\(N_t^{\rm str}\) throughout \([A,B]\).  Since \(U=N_A^{\rm str}\)
and strict inventories are divisibility-monotone,
\[
 N\mid L,\qquad 5040\mid L,
 \qquad L=\operatorname{lcm}(N,N_B^{\rm str}).
\]

The successor is genuinely larger.  Apply GM at the real point
\(A+h/3\) with length \(h/3\).  Eventually
\((A+h/3)^\beta\le h/3\le(A+h/3)^{99/100}\), so there is a prime

\[
 A+h/3<q\le A+2h/3.
\]

The first actual cutoff satisfies \(B-1<q_1(B)<B\).  Hence, for large
\(A\), \(q<B-1<q_1(B)\), so \((q,1)\) is absent from \(N_A^{\rm str}\)
and present in \(N_B^{\rm str}\).  Also \(q<p\), because \(q<B<2R<p\).
Therefore \(q\mid L/N\), and
\[
 L>N=Z.
\]
This is a literal integer successor retaining the full \(5040\) factor;
it is not a scalar relaxed competitor and is not asserted to be GA2.

The unique occupied extra of \(N\) is \((p,1)\), and

\[
 d_A(N)=(\lambda(A)-r_{p,1})\log p>0,
 \qquad
 R_{\rm term}(N,B)=(\lambda(B)-r_{p,1})\log p>0.
\]

Its occupied pressure loss is nevertheless exactly zero:
\[
 P_N(t)=0\ (A\le t\le B),
 \qquad V_N(A,h)=\int_0^hP_N(A+u)\frac{w(A+u)}{w(A)}\,du=0.
\]
The zero loss is caused by strict inactivity of the extra, while the own
defect remains positive.  These are different terms in the exact identity.

More generally, let \(N\ge3\) be an integer, \(A=\log N>1\),
\(h>0\), \(B=A+h\), and \(N_A^{\rm str}\mid N\). Let \(E_N\) be
its finite set of occupied layers excluded from \(N_A^{\rm str}\), and put
\[
 P_N(t)=\sum_{e\in E_N:\ r_e>\lambda(t)}h_e,
 \qquad
 Y_N(t)=\log\operatorname{lcm}(N,N_t^{\rm str}).
\]
The literal lcm clock is
\[
 Y_N(t)=A+K(t)-K(A)-P_N(t).
\]
With \(\rho_A(u)=w(A+u)/w(A)\), define
\[
 T_\psi(A,h)=\int_0^h[\psi(A+u)-\psi(A)-u]\rho_A(u)\,du,
 \quad
 S_Q(A,h)=\int_0^h[Q(A+u)-Q(A)]\rho_A(u)\,du,
 \quad V_N(A,h)=\int_0^hP_N(A+u)\rho_A(u)\,du.
\]
With \(Y=Y_N(B)>1\), the finite strict-lcm identity is
\[
 F(\operatorname{lcm}(N,N_B^{\rm str}))-F(N)
 =w(A)[T_\psi(A,h)+S_Q(A,h)-V_N(A,h)]+C_B(Y),
\]
where
\[
 C_B(Y)=f(B)+\lambda(B)(Y-B)-f(Y)\ge0.
\tag{CW3}
\]

Here \(C_B\) is the actual terminal concavity cost, not a fixed-price
objective term.  The selected branch has \(\operatorname{lcm}(N,N_B^{\rm str})=L\)
and \(V_N=0\).

For completeness, the proof is finite. On \([A,B]\), take one common
support containing all actual layers, equality layers, and reference
atoms. A missing actual layer has \(r_e\le\lambda(A)\) and an activation
\(t_e\ge A\) with \(\lambda(t_e)=r_e\). It is added to the strict
terminal lcm exactly when \(t_e<B\). Its integrated pressure is
\[
 \int_A^B\mathbf1_{t_e<t}h_ew(t)\,dt
 =(r_e-\lambda(B))_+h_e.
\]
A missing tie at \(A\) activates immediately to the right and has this
same weight; a missing tie at \(B\) is excluded and has zero weight.
Write \(\Delta=Y-A\) and
\(\mathcal W=W(\operatorname{lcm}(N,N_B^{\rm str}))-W(N)\). Finite
layer summation and one integration by parts give
\[
 \int_A^B[Y_N(t)-t]w(t)\,dt
 =\mathcal W-\lambda(B)\Delta-[f(B)-f(A)-h\lambda(B)].
\]
Adding \(C_B(A+\Delta)\) gives
\(\mathcal W+f(A)-f(A+\Delta)\), precisely the left side of CW3.
The clock formula and \(K=\psi+Q\) give, pointwise,
\[
 Y_N(A+u)-(A+u)
 =\psi(A+u)-\psi(A)-u+Q(A+u)-Q(A)-P_N(A+u),
\]
which yields its right side. The initial \(K(A)\) cancels without
assuming \(K(A)=A\). Reference atoms retain their weak convention:
\(\psi(t)-\psi(A)=\sum_{A<n\le t}\Lambda(n)\), with the initial
reference atom excluded and the terminal atom carrying zero pressure
weight. Simultaneous actual events retain every separate layer mass.
If missing terminal equality layers of total mass \(J\) are deliberately
installed, their reward is \(\lambda(B)J\); the pressure integral is
unchanged, but the clock and cost become \(Y+J\) and \(C_B(Y+J)\).
CW3 uses the strict successor and its actual \(Y\). No infinite-tail
subtraction is used.

The complete reference term, including every prime power, is
\[
 w(A)T_\psi(A,h)
 =\sum_{A<n\le B}\Lambda(n)[\lambda(n)-\lambda(B)]
 -[f(B)-f(A)-h\lambda(B)].
\tag{CW4}
\]
Indeed integrate each step function \(\mathbf1_{n\le t}\) over
\([A,B]\): its weight is
\(\int_n^B w(t)\,dt=\lambda(n)-\lambda(B)\), while the linear term has
integral \(f(B)-f(A)-h\lambda(B)\).  A prime power \(n=q^k\) carries
the full \(\Lambda(n)=\log q\) weight.  A reference atom at \(A\) is
excluded by the open lower endpoint and one at \(B\) has zero weight.
All simultaneous actual events retain their separate layer masses.

Because \(N\) is an actual GA2 integer and \(L\) is a positive multiple,
\(F(L)-F(N)\le0\).  On the selected edge the exact identity therefore
gives the necessary upper comparison
\[
 w(A)[T_\psi(A,A^{4/5})+S_Q(A,A^{4/5})]
 \le -C_B(Y)\le0.
\tag{CW5}
\]
The [full-Q supplier QH1--QH13/QQE/QQD](../ArithSums/nicolas2025comparison.md#precise-full-signed-q-statement-and-quantified-error)
gives, for every sufficiently large real center,
\(S_Q(A,A^{4/5})=(c_Q+o(1))A^{11/10}\), where
\[
 c_Q=\frac{\sqrt2-1}{4}>0.
\]
More precisely, there are \(C_Q>0\) and one unknown \(A_*>2\) such that
for every real \(A\ge A_*\),
\[
 \left|\frac{S_Q(A,A^{4/5})}{A^{11/10}}-c_Q\right|
 \le C_Q\mathcal F_Q(A),
\]
\[
\begin{aligned}
 \mathcal F_Q(A)={}&\frac1{\log A}+A^{-1/5}
 +\log A\,e^{-((\log A)/3)^{1/4}}+A^{-1/120}\\
 &+A^{-3/10}\log A+A^{-1/6}(\log A)^{4/3}
 +A^{-19/180}(\log A)^{43/36}.
\end{aligned}
\]
All seven errors tend to zero. The actual square coefficient
\(\sqrt2/4\), the subtracted reference square coefficient \(1/4\),
both higher-layer inventories, and the strict endpoint correction
\(+\operatorname{atom}(y)-\operatorname{atom}(y+v)\) remain in this
supplier. Equivalently, for every fixed tolerance \(\eta>0\), there is
one unknown \(A_\eta\ge A_*\) such that
\(\left|S_Q(A,A^{4/5})-c_QA^{11/10}\right|\le\eta A^{11/10}\) for
**every real** \(A\ge A_\eta\). The cofinal canonical sources pass
each such start; no numerical start is supplied.
The displayed direction is an upper direction forced by GA2.  It is not a
favorable lower bound for \(T_\psi\).

### Scope of the project deductions

Under the same RH-false CNS/Robin, uniform GM, and full FW/N1--N5
suppliers, the results proved here are the cofinal additive edge for every
fixed \(\alpha>0\), the cofinal exact unchanged-core edge with
\(0<C-A<\log2\), the conditional tolerance generalization when an actual
\(E_c\) recurrence is supplied, and the exact same-original full-\(\Lambda\)
consumer with its necessary GA2 upper direction. The cofinal sources
are canonical least full-domain maximizers with their original last
labels and clocks. The generalization supplies no new prime estimate.

The mathematical dependencies and remaining obligations are:

| input or result | hypotheses and mathematical use |
|---|---|
| CNS positive oscillation and Robin envelope | a right-half-strip zero supplies fixed \(1-\Theta<b<1/2\), \(d>0\), unbounded actual witnesses; the unconditional envelope gives the upper clock ceiling |
| Guth--Maynard Corollary 1.3 | one unknown all-real start, fixed \(\beta=7/12\), admitted lengths through \(y^{99/100}\); used for actual successor primes and the nontrivial forward integer |
| [FW0--FW22/N1--N5](../ArithSums/trureturing2026extrawindowpairing.md) | full-domain attainment and label uniqueness for all ties, finite-window all-choice ordering, and global ordering of canonical least sources |
| membership, cofinality, rigidity, and CW3--CW5 | proved above on that same source family; strict inventories, full \(\Lambda\), occupied loss, and actual terminal cost are retained |
| [QH1--QH13/QQE/QQD](../ArithSums/nicolas2025comparison.md#precise-full-signed-q-statement-and-quantified-error) | full signed \(Q\)-drift for every sufficiently large real center, with all seven errors and endpoint/higher-layer terms |
| [finite_signed_response_identity](../../D5/S3/Arith/Robin/ActualVonMangoldtBandCompensation.lean) | distinct finite centered-dilation identity; its kernel, theta premise, and finite boundary require a bridge to this forward consumer |
| [OpenAI/math](../Analytic/openai2026quasirh.md), [Mantovanelli/rough-shift](../Analytic/mantovanelli2026primeworkload.md), and [short-uniformity](../Analytic/shortuniformity2026robininterfaces.md) interfaces | their distinct zero-free, shift, weight, model, or testing hypotheses have not been instantiated for these selected full-\(\Lambda\) weights |
| full RH/Robin/5040 statement | \(I_\psi(\log n)+R(\log n)+d_{\log n}(n)>0\) for every actual integer \(n>5040\); strict Robin follows from the frozen RH theorem |

The formal-source consumer just named is
`D5.S3.Arith.Robin.ActualVonMangoldtBandCompensation.finite_signed_response_identity`,
under its actual real-parameter hypotheses \(A\ge e^{78}\),
\(99/100\le c\le101/100\), \(A<R_{\rm cut}\), and
\(cA\le R_{\rm cut}\). Here \(R_{\rm cut}\) denotes that theorem's
finite cutoff parameter, distinct from both the window ceiling and the
original residual.
Its conclusion has the form
\[
 \mathrm{finiteResponse}
 =\mathrm{smoothBoundary}+\mathrm{bandVolume}
 -\mathrm{actualCompensation}.
\]
Its companion `finite_signed_response_upper_of_theta_increment_lower`
additionally requires \(H>0\), \(0\le\epsilon<1\), and
\(\mathrm{ThetaIncrementLower}(99A/100,H,\epsilon)\): for every
\(99A/100\le u<v\le198A/100\) with \(H\le v-u\),
\[
 (1-\epsilon)(v-u)\le\theta(v)-\theta(u).
\]
Its conclusion retains
\(\mathrm{smoothBoundary}+\epsilon\,\mathrm{bandVolume}
+(1-\epsilon)\,\mathrm{shortAllowance}\).
This kernel has a different finite boundary normalization from the
\(T_\psi\) kernel above; the required theta premise and the bridge to
the displayed full-\(\Lambda\) forward consumer remain unpaid.

The selected-source signed obligation for this route remains **one fixed**
\(\kappa<c_Q\) such that, beyond **every** required common unknown finite
start \(T\), there is an original canonical least source
\(N_p^{\rm mult}\) in the proved cofinal window family, with
\(A=A_p^{\rm mult}\ge T\), satisfying
\[
 T_\psi(A,A^{4/5})\ge-\kappa A^{11/10},
\]
or an equivalent fixed positive lower margin for the complete same-source
quantity.  Neither cofinality, zero occupied loss, exact \(Z=N\), positive
\(Q\)-drift, nor least attainment supplies that sign.  In particular, no
finite interval through \(8\cdot10^{46}\) pays an unknown asymptotic start,
and no finite common-start substitution is made.

No every-edge convergence and no every-edge \(A^{4/5}\)-scale spacing is
claimed.  Cofinal original-source \(A^\alpha\)-scale edges are proved for
each fixed \(\alpha>0\), and cofinal exact unchanged-core edges are proved
with \(0<C-A<\log2\), all under the same RH-false suppliers and on
canonical least full-domain sources. The original full signed lower input
remains unpaid. The unchanged all-integer target is
\[
 \forall n\in\mathbb N,\quad n>5040\ \Longrightarrow
 I_\psi(\log n)+R(\log n)+d_{\log n}(n)>0,
\]
and is the desired conclusion of the signed argument. Here \(R(t)\) is the original signed
residual, not the window clock ceiling.

# Integrated weights of the original selected family

Let \(3\le\ell\le\mathcal R\), and let \(S\subset[\ell,\mathcal R]\)
be measurable, of mass \(M=|S|>0\). In the original source application,
\(S\) is the **complete** union of unchanged-core intervals of consecutive
window labels belonging to the canonical least full-domain maximizers
\[
 N_p=\min\operatorname*{argmax}_{5040p\mid n} \left[
 \log(\sigma(n)/n)-\log\log\log n\right].
\]
Nothing in the following weight construction changes these integers.
Put
\[
 f(x)=\log\log x,\quad\lambda(x)=1/(x\log x),\quad
 w(x)=-\lambda'(x),\quad H_t=t^{4/5},\quad B_t=t+H_t.
\]
Define the real kernel by
\[
 k_t(x)=\begin{cases}
 [\lambda(x)-\lambda(B_t)]/[w(t)t^{11/10}],&t<x\le B_t,\\
 0,&\text{otherwise}.
 \end{cases}
\]
Thus no price is evaluated at \(x\le1\). Set
\[
 \mathcal W(x)=\int_S k_t(x)\,dt,\qquad
 a(t)=\frac{f(B_t)-f(t)-H_t\lambda(B_t)}{w(t)t^{11/10}},
 \quad \mathcal D=\int_S a(t)\,dt,
\]
\[
 b(t)=\frac{\lambda(t)-\lambda(B_t)}{w(t)t^{11/10}},
 \qquad\mathcal B=\int_S b(t)\,dt.
\]

For the source geometry, the strict inventory means
\[
 r_{q,k}=\frac{\log(1+1/(q+\cdots+q^k))}{\log q},\quad
 \mathcal N(t)=\prod_{q\ \mathrm{prime}}
 q^{\#\{k\ge1:r_{q,k}>\lambda(t)\}},\quad K(t)=\log\mathcal N(t).
\]
Every compact clock interval has one finite set of potentially active or
tied actual layers, since \(r_{q,k}<1/(q^k\log q)\). Equal-price
layers are excluded from the strict inventory.

**Proposition.** The weight \(\mathcal W\) is nonnegative, compactly
supported, and absolutely continuous. Its derivative is, almost everywhere,
\[
 \mathcal W'(x)=\mathbf1_S(x)b(x)
 -w(x)\int_{\substack{t\in S\\t<x<B_t}}
           \frac{dt}{w(t)t^{11/10}}.
\tag{A1}
\]
In (A1) the two nonnegative densities are defined on \(x>1\) and
are extended by zero on \(x\le1\), without evaluating a price there.
Both densities have integral \(\mathcal B\), and
\[
 \mathcal B\le M\ell^{-3/10},\quad
 \operatorname{Var}(\mathcal W)\le2\mathcal B,\quad
 0\le\mathcal W\le\mathcal B,\quad
 \int_0^\infty\mathcal W(x)\,dx=\mathcal D.
\tag{A2}
\]

*Proof.* Since \(w\) decreases,
\(b(t)\le H_t/t^{11/10}=t^{-3/10}\). For every real \(x\),
\[
 k_t(x)=b(t)\mathbf1_{x>t}
 -\frac1{w(t)t^{11/10}}\int_t^{B_t}\mathbf1_{s<x}w(s)\,ds.
\]
This representation also holds at both endpoints. Integrating in \(t\)
and applying Tonelli expresses \(\mathcal W\) as the difference of the
indefinite integrals of the two integrable densities in (A1). Each has
integral \(\mathcal B\). Absolute continuity and the variation bound
follow. Also \(0\le k_t\le b(t)\), and all kernels vanish outside
\([\ell,2\mathcal R]\). Finally direct integration gives
\(\int k_t=a(t)\); Tonelli proves the last identity. No estimate for
the number of connected components of \(S\) is used. \(\square\)

Let \(\psi(x)=\sum_{n\le x}\Lambda(n)\) use the full von Mangoldt
function, and put
\[
 \Phi(t)=t^{-11/10}\int_0^{H_t}
  [\psi(t+u)-\psi(t)-u]\frac{w(t+u)}{w(t)}\,du,
 \quad\mathcal I=\int_S\Phi(t)\,dt,
 \quad J=\lfloor2\mathcal R\rfloor.
\]

**Corollary (discrete centering with absolute small error).**
With \(\Lambda(1)=0\),
\[
 \mathcal I=\sum_{n=1}^J(\Lambda(n)-1)\mathcal W(n)+e_S,
\quad
 e_S=\int_0^\infty(\{x\}-1/2)\mathcal W'(x)\,dx,
\quad |e_S|\le M\ell^{-3/10}.
\tag{A3}
\]
Equivalently,
\[
 \mathcal I=\sum_{d=1}^J\mu(d)
       \sum_{m=1}^{\lfloor J/d\rfloor}\log m\,\mathcal W(dm)
       -\mathcal D.
\tag{A4}
\]
Every reference power \(q^k\) is present with mass \(\log q\).

*Proof.* The finite step identity for \(\psi\) gives
\(\Phi(t)=\sum_{n=2}^J\Lambda(n)k_t(n)-a(t)\).
An initial atom \(n=t\) is excluded, and an included terminal atom
\(n=B_t\) has zero weight. Finite interchange gives
\(\mathcal I=\sum\Lambda(n)\mathcal W(n)-\mathcal D\).
Integration by parts against \(\lfloor x\rfloor\) and against \(x\)
gives
\[
 \sum_n\mathcal W(n)-\int\mathcal W
 =\int\{x\}\mathcal W'(x)\,dx
 =\int(\{x\}-1/2)\mathcal W'(x)\,dx.
\]
The boundary terms vanish, and (A2) bounds its absolute value by
\(\operatorname{Var}(\mathcal W)/2\le\mathcal B\). This proves (A3).
For (A4), use \(\Lambda=\mu*\log\) and regroup only pairs with
\(dm\le J\). Indeed the coefficient of \(\log p\) in
\(\sum_{d\mid n}\mu(d)\log(n/d)\) is
\((1-1)^{\omega(n)-1}\) for each prime dividing \(n>1\): it is
one for a prime power and zero otherwise. At \(n=1\) the logarithm
vanishes. Thus this regrouping retains every power and every divisor
scale. \(\square\)

For any real or complex sequence indexed by positive integers, \(a_n\), let \(A_a(x)=\sum_{n\le x}a_n\).
The exact testing interface is
\[
 \sum_{n=1}^J a_n\mathcal W(n)
 =-\int_0^\infty A_a(x)\mathcal W'(x)\,dx
 =\int_S\frac1{w(t)t^{11/10}}
     \int_t^{B_t}[A_a(x)-A_a(t)]w(x)\,dx\,dt.
\tag{A5}
\]
The first identity is finite Abel summation. The second uses (A1) and
\(b(t)=\int_t^{B_t}w(x)\,dx/[w(t)t^{11/10}]\); it cancels the
same initial prefix, without changing any integer endpoint.

In particular, if \(C\ge0\), \(c\ge0\), and a supplied ordinary
prefix estimate is
\(|A_a(x)|\le Cx/(\log x)^c\) for every real \(x\ge3\), then
\[
 \left|\sum_n a_n\mathcal W(n)\right|
 \le3C\int_S\frac{t^{7/10}}{(\log t)^c}\,dt.
\tag{A6}
\]
To prove this, bound the jump part of (A1) by
\(b(t)Ct/(\log t)^c\), and its descending part by
\(b(t)2Ct/(\log t)^c\), since \(t\le x\le B_t<2t\).
When \(|a_n|\le1\), positivity and (A3) also give the elementary
bound \(\mathcal D+\mathcal B\); one may take the minimum of the two
allowances.

The pinned OpenAI/math ordinary affine Liouville supplier, at
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`, gives precisely the prefix
premise of (A6) for
\(a_n=\lambda_L(a_1n+b_1)\lambda_L(a_2n+b_2)\), with fixed
\(a_1,a_2\ge1\), \(b_1,b_2\ge0\), and
\(a_1b_2-a_2b_1\ne0\). Here \(\lambda_L\) is Liouville, not the
price \(\lambda\). The exponent is absolute and the constant depends
on these fixed forms. Thus (A6) is a genuine ordinary, supplier-relative
application to the original selection weight, even though that weight is
not multiplicative. The source is the ordinary preprint's quantitative
affine theorem and the actual `OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean`
entry, not the `sorry` comparator interface. No external formal validation
is asserted. Neither this large allowance nor its minimum with the
elementary bound gives the required absolute \(O(M)\) signed estimate.

For every cofactor \(m\), including moving ones, (A5) applied to the
dilated weight gives
\[
 \sum_{d\le\lfloor J/m\rfloor}\mu(d)\mathcal W(md)
 =-\int_0^\infty M_\mu(x/m)\mathcal W'(x)\,dx
 =\int_S\frac1{w(t)t^{11/10}}
       \int_t^{B_t}[M_\mu(x/m)-M_\mu(t/m)]w(x)\,dx\,dt.
\tag{A7}
\]
No factor \(m\) remains: the derivative of the dilated weight cancels
the change-of-variable Jacobian. Its elementary bound is
\(\mathcal D/m+\mathcal B\). A qualitative Mertens supplier gives,
for each fixed \(m\), the alternative bound
\[
 \frac{3\eta_\mu(\ell/m)}m\int_S t^{7/10}\,dt,
 \quad\eta_\mu(s)=\sup_{y\ge s}|M_\mu(y)|/y\longrightarrow0.
\]
This does not provide a uniform small allowance when \(m\) grows up
to \(J\). The full sum in (A4) still needs all its logarithms and rows.

The original good-edge geometry also has an exact continuous comparison.
Let its endpoint sources be \(pU,rU\), with clocks \(A<C\), both
GA2 against all positive multiples, and suppose the strict inventory
\(\mathcal N(t)\) equals \(U\) on the closed interval \([A,C]\).
For sufficiently late original witnesses, both labels exceed
\(2\mathcal R\), whereas all primes in \(V_t=\mathcal N(B_t)\)
are below \(B_t<2\mathcal R\). Also \(U\mid V_t\) and
\(5040\mid U\); hence \(rV_t\) is a legal integer multiple
of \(rU\) retaining 5040. Put
\(D_t=\log(V_t/U)\), \(Y_t=t+D_t\), and
\[
 C_B(Y)=f(B)+\lambda(B)(Y-B)-f(Y)\ge0.
\]
Then, with \(Q=\log\mathcal N-\psi\) and the full signed
\(S_Q(t,H)=\int_0^H[Q(t+u)-Q(t)]w(t+u)/w(t)\,du\),
\[
 w(t)[t^{11/10}\Phi(t)+S_Q(t,H_t)]+C_{B_t}(Y_t)
 \le-\int_t^C[\lambda(s)-\lambda(s+D_t)]\,ds\le0.
\tag{A8}
\]
To prove it, freeze \(V_t\) and differentiate
\[
 W(V_t)-W(U)-f(s+D_t)+f(s),\qquad W(n)=\log(\sigma(n)/n).
\]
Here \(V_t\) and \(D_t\) are frozen while \(s\) varies. Its
derivative is \(\lambda(s)-\lambda(s+D_t)\ge0\), and its value
at \(C\) is \(F(rV_t)-F(rU)\le0\). Finite layer integration between
\(U\) and \(V_t\) identifies its value at \(t\) with the left side
of (A8): an activation at \(t\) is initially absent and integrated on
its right, and an activation tied at \(B_t\) is excluded with zero
integrated weight. Adding the displayed terminal cost cancels the linear
terms. At \(t=A\), \(Y_t\) is the actual original lcm-successor
clock; other real centers are scalar interpolations of that legal
endpoint comparison, not newly claimed integer maximizers.

For the complete original family, the full-Q supplier gives
\(S_Q(t,H_t)/t^{11/10}\to c_Q=(\sqrt2-1)/4\), uniformly beyond
an unknown every-real tolerance start. Integrating (A8) preserves the
interpolated cost and nonnegative comparison slack. Independently, the
actual departures retain their discrete terminal costs. Thus (A3)
provides an absolute \(o(M)\) bridge to the same weighted
\(\Lambda-1\) lower obligation. A fixed lower coefficient
\(\kappa<c_Q\), available on cofinally many complete original
families after every common start, is still **unproved**. All-integer
