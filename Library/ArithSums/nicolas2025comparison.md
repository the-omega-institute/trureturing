---
bibkey: nicolas2025comparison
authors: Jean-Louis Nicolas
year: 2025
title: Comparison of large values of n/φ(n) and σ(n)/n
doi: null
url: https://hal.science/hal-05389053v1
claim: The manuscript gives unconditional asymptotic and effective comparisons between the two separate extremal envelopes Φ(X) and Σ(X); it does not identify common maximizers, arbitrary near-extremal prime profiles, or source-weighted concentration in a prescribed residue class.
strata_touched: []
license: citation-only
triage: anchor
---

# Comparison of large values of n/φ(n) and σ(n)/n

The primary manuscript is Jean-Louis Nicolas's single-author [HAL hal-05389053v1](https://hal.science/hal-05389053v1), with [versioned full text](https://hal.science/hal-05389053v1/document). Its title page is dated **15 July 2025**; the HAL cover and submission record say **29 November 2025**. The PDF has 38 numbered manuscript pages plus the HAL cover. These dates are distinct from later changes to the record's metadata. No journal publication or DOI is asserted here.

This source is not Axler–Nicolas, *Large values of n/φ(n) and σ(n)/n*, *Acta Arithmetica* **209** (2023), 357–383, DOI [10.4064/aa220705-12-10](https://doi.org/10.4064/aa220705-12-10). The latter is reference [2] in the 2025 manuscript and supplies an earlier effective comparison.

This card records the definitions, main theorem statements and relevant proof interfaces checked in the primary manuscript. It is not a full verification of all analytic proofs, external estimates or Maple computations, and supplies no Lean verification.

[Classical RH and strict Robin for every integer above 5040](../Zeros/alpoge2026riemann.md#classical-rh-and-robins-inequality) follow from the frozen statements. The estimates below concern the specific method discussed here.

## The two envelopes and the actual quantifiers

For real $X\ge1$, equation (1.7), printed p.3, defines

$$
\Phi(X)=\max_{1\le n\le X}\frac n{\varphi(n)},
\qquad
\Sigma(X)=\max_{1\le n\le X}\frac{\sigma(n)}n.
$$

The maxima range over positive integers and are taken **separately**. The strict record holders for $n/\varphi(n)$ are the primorials; those for $\sigma(n)/n$ are the superabundant integers. Remark 1.1 reports that the only integers that are both primorial and superabundant are 2 and 6. This observation concerns strict records: because $n/\varphi(n)$ can tie, it does not imply that the two sets of maximizers are always disjoint. No common maximizing integer is supplied for a general $X$.

Theorem 1.2, printed p.4, states that for every fixed integer $J\ge1$, as real $X\to\infty$,

$$
\frac{\Phi(X)}{\Sigma(X)}
=1+\sum_{j=1}^{J}
\frac{c_j\sqrt2}{\sqrt{\log X}(\log\log X)^j}
+O_J\!\left(\frac1{\sqrt{\log X}(\log\log X)^{J+1}}\right),
$$

where, with $a=\log2$,

$$
c_1=2,\qquad c_2=-(2+a),\qquad c_3=8+4a+\frac{3a^2}{4}.
$$

The statement is **unconditional**. The error constant may depend on $J$; there is no uniform assertion for $J$ growing with $X$, and this is not a moment asymptotic with exponent $s$.

Equation (1.10) defines $\tau(X)$ by the exact equality, for $X>e$,

$$
\frac{\Phi(X)}{\Sigma(X)}
=1+\frac{2\sqrt2}{\sqrt{\log X}\log\log X}
-\frac{(2+\log2)\sqrt2}{\sqrt{\log X}(\log\log X)^2}
+\frac{\tau(X)}{\sqrt{\log X}(\log\log X)^3}.
$$

Theorem 1.3, on the same page, supplies **unconditional effective bounds**:

- $6.78\le\tau(X)\le94.73$ for every real $X\ge N^{(0)}$;
- $0.153\le\tau(X)\le129.08$ for every real $4\le X\le N^{(0)}$.

Here $N^{(0)}$ is the specific CA integer defined by its prime factorization in (3.13), with $\log N^{(0)}=1000014552.11\ldots$ in (3.14). The displayed decimal is a description of the threshold, not its definition. The finite part of the proof uses bounds from Axler–Nicolas 2023; this source inspection has not independently rerun that computation.

## What prime-profile information the argument uses

Section 3 parametrizes **CA reference integers** by the usual decreasing prime-power thresholds $F(\xi_k,k)=\epsilon$. Lemmas 3.2–3.4 estimate these thresholds, particularly the square layer $\xi_2$. Lemmas 3.5–3.6 compare $\xi$ with $\log X$ after choosing adjacent parameter-defined CA integers $N'\le X<N$.

Section 4, printed pp.23–24, then uses

$$
\frac{\sigma(N')}{N'}\le\Sigma(X)<\frac{\sigma(N)}N
$$

and the primorial attaining $\Phi(X)$ to compare the envelopes. Its “excess” is

$$
E(X)=\log N-\vartheta(\xi)
=\sum_{k\ge2}\vartheta(\xi_k),
$$

which measures the higher-prime-power content of that CA reference. It is not the deficit $J_s(d)$ of an arbitrary actual divisor from the FIB source.

These are forward estimates of extremizers and their envelopes. The checked theorem and lemma statements do not give an inverse assertion that every integer whose abundancy is close to the envelope shares a specified common core. They also do not preserve the original integer or its residue class when replacing it by a CA or primorial extremizer.

## Relation to the current actual-divisor estimates

| Current object or goal | What this source supplies | Additional obligation |
|---|---|---|
| Replacing $Z(n)=\sigma(n)/n$ by $n/\varphi(n)$ | Quantifies the discrepancy of the two **maxima up to the same $X$**, including its leading $2\sqrt2/(\sqrt{\log X}\log\log X)$ term. | It is not a lower bound for $[n/\varphi(n)]/Z(n)$ at the same integer. Separate maximizers cannot be treated as jointly realized. |
| A bound for an actual $n\le X$ | Any positive lower bound $L(X)$ for $\Phi(X)/\Sigma(X)$ gives the valid global bound $Z(n)\le\Sigma(X)\le\Phi(X)/L(X)$. | Proving this bound below the actual Robin budget requires an additional comparison with $e^\gamma\log\log n$; the envelope theorem does not already make that comparison. |
| The low-loss divisor set $J_s(d)\le O(R)$ for $w_s(d)=b_s(d)/d$ | CA prime-layer estimates provide related extremal arithmetic background. | No stated comparison identifies its CA reference objective with $b_s=\mu*Z^s$, its normalized weights, or $J_s=\log(\max w_s/w_s)$. |
| Uniform editing/common-core bounds for every low-loss divisor | No directly matching inverse theorem was located in the inspected statements. | The source-specific uniform bound remains to be justified; the unweighted §232 count already has the separate classical benefit/PNT simplification. |
| $s=\log A\log\log A$, $R=\log A/(\log\log A)^2$, and the full complementary moment | The paper studies fixed-order expansions of extremal envelopes. | It supplies no $s$-uniform source power sum, $J_s$-tail estimate, or actual-divisor incidence count. |
| Every prescribed growing reduced residue class | No progression or residue-class hypothesis is present in its main results. | A map to an extremizer is not a map preserving $n\equiv c\pmod m$, divisor incidence, or the candidate's complete joint weight. |

The unconditional status of Theorems 1.2–1.3 should be kept separate from RH-conditional bounds in Nicolas's other work. In particular, the frequently quoted bound with a $0.095/\sqrt{\log n}$ subtraction is **not** Theorem 1.2 or Theorem 1.3 of this manuscript; no such corollary is stated here. This card does not reclassify any result from the distinct 2022 paper.

The useful addition is an explicit comparison between the global Euler and divisor-sum envelopes. It does not by itself remove the possible singleton in §232, establish the missing FIB-to-CA transfer, or certify originality of the actual-source weighted concentration argument. The remaining common-implementation and uniformity requirements must not be erased by the shared terminology “large values.”

## Explicit comparison at the same candidate

The following is an application of the cited envelope statements, not an additional theorem attributed to Nicolas. For an actual integer $n>5040$, put $v=\log n$, $L=\log v$ and $t_n=e^\gamma L$. Let $a(n)=0.153$ for $n<N^{(0)}$ and $a(n)=6.78$ for $n\ge N^{(0)}$, with the exact threshold as above. Theorem 1.3 supplies the positive lower bound

$$
R_-(n)=\max\left\{1,\,
1+\frac{2\sqrt2}{\sqrt vL}
-\frac{(2+\log2)\sqrt2}{\sqrt vL^2}
+\frac{a(n)}{\sqrt vL^3}\right\}
\le\frac{\Phi(n)}{\Sigma(n)}.
$$

Here $\Phi(n)>\Sigma(n)$ for $n\ge2$: at any integer attaining $\Sigma(n)$, which is larger than one, $Z(m)<m/\varphi(m)\le\Phi(n)$. Thus the maximum with one preserves a lower bound without assuming that a truncated expression is positive at every parameter.

Write $D_n=\log(\Sigma(n)/Z(n))\ge0$. If $d_n\le D_n$ is independently established, then

$$
\log\frac{\Phi(n)}{t_n}<\log R_-(n)+d_n
$$

suffices for strict Robin at this same $n$. Taking $d_n=0$ uses only the cited envelope comparison. Defining $D_n$ does not establish a positive lower bound for it.

Let $p$ be the last prime for which $P_p=\prod_{q\le p}q\le n$, so that $P_p\le n<P_{p^+}$. The Euler envelope is exactly $\Phi(n)=\prod_{q\le p}(1-1/q)^{-1}$. Consequently the left side above equals

$$
E_M(p)+\log\frac{\log p}{L},\qquad
E_M(p)=\log\frac{\prod_{q\le p}(1-1/q)^{-1}}{e^\gamma\log p}.
$$

Both terms come from the same prime sequence; the second cannot be deleted or assigned a favorable sign. Writing $v=\vartheta(p)+h$ gives $0\le h<\log p^+$, and variation of $h$ contributes only $O(1/v)$ as $n\to\infty$.

The [Dusart estimates already used in the project](../Weil/dusart2010estimates.md) give a coarse $O(L^{-2})$ bound for this joint expression. Its guaranteed error scale is larger than the envelope saving $\log R_-(n)\sim2\sqrt2/(\sqrt vL)$ by a factor of order $\sqrt v/L$. This compares the available bounds, not the actual signed error. Even a fixed inverse-logarithmic error order does not reach the required scale; increasing the fixed order in Nicolas's ratio expansion alone does not repair it.

For fixed $C_0>1$, the growing moment $s=y\log y$ and $n\in[e^y,C_0e^y]$, the logarithmic envelope saving is $s\log R_-(n)\sim2\sqrt2\sqrt y$. This is $o(y/(\log y)^2)$, the scale of the existing global moment excess. It therefore cannot by itself pay that global relaxation cost. The individual candidate need not pay that global cost, so this observation does not refute a bound using additional information about the actual candidate.

Finally, the fixed-price benefit is not $D_n$. If $C$ maximizes $Z(m)m^{-1/s}$ and $\mathcal Q_s=Z(C)^s/C$, then

$$
D_n=\operatorname{Ben}_{C,1/s}(n)-K_s(n),\qquad
K_s(n)=\frac{\log \mathcal Q_s+\log n}{s}-\log\Sigma(n)\ge0.
$$

A benefit lower bound must therefore be accompanied by a bound for this support-line gap before it supplies $d_n$. The [FIB theory volume, §234](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md) gives the separate finite comparison between the actual increment loss and this classical price objective. Neither comparison establishes the missing fixed-residue candidate exclusion.

## Signed prime error at the actual primorial cutoff

The following application combines the envelope comparison above with classical partial summation. It introduces no new prime-distribution estimate. Its sufficient condition remains unproved at the FIB candidates; it is not a proof of Robin's inequality or a claim of originality.

For the same actual integer $N$, put $Y=\log N$ and let $x$ be the prime satisfying $P_x\le N<P_{x^+}$, where $x^+$ is the next prime. Write

$$
\mathcal P(x)=\prod_{p\le x}(1-1/p)^{-1}=\Phi(N),\qquad
f(x)=\frac{e^\gamma\log\vartheta(x)}{\mathcal P(x)},\qquad
b_N=\log\frac{\log Y}{\log\vartheta(x)}\ge0.
$$

Here $\vartheta(u)=\sum_{p\le u}\log p$ and $\psi(u)=\sum_{p^j\le u}\log p$. For any proved positive $\mathscr L(N)\le\Phi(N)/\Sigma(N)$, the exact normalization gives

$$
\log\frac{Z(N)}{e^\gamma\log Y}
\le-\log f(x)-\log\mathscr L(N)-b_N.
$$

This retains the correlation between the Euler product and the primorial logarithm. Also $0\le Y-\vartheta(x)<\log x^+$, so the prime number theorem gives $x\sim Y$ and $b_N=O(1/x)=o(1/(\sqrt x\log x))$ as $N\to\infty$.

### The unconditional Nicolas input and its endpoint term

Jean-Louis Nicolas, *Small values of the Euler function and the Riemann hypothesis*, [arXiv:1202.0729v2](https://arxiv.org/abs/1202.0729v2), Lemma 2.1, printed p.4, states for $x\ge121$ that

$$
I_\vartheta(x)-\frac{(\vartheta(x)-x)^2}{x^2\log x}
\le\log f(x)\le I_\vartheta(x)+\frac1{2(x-1)},
$$

where

$$
k(u)=\frac{1+\log u}{u^2\log^2u},\qquad
I_\vartheta(x)=\int_x^\infty(\vartheta(u)-u)k(u)\,du,\qquad
I_\psi(x)=\int_x^\infty(\psi(u)-u)k(u)\,du.
$$

The paper calls these integrals $K(x)$ and $J(x)$ in (1.15)–(1.16), and attributes Lemma 2.1 to Proposition 1 of its 1983 reference [6]. This lemma has no RH hypothesis. The later RH-dependent bounds in Lemma 2.4 and Proposition 2.1 are not used here.

Consequently, for $x\ge121$, the independently defined margin

$$
\mathfrak m_N=I_\vartheta(x)-\frac{(\vartheta(x)-x)^2}{x^2\log x}
+\log\mathscr L(N)+b_N
$$

gives $Z(N)\le e^\gamma\log\log N\,e^{-\mathfrak m_N}$. Positivity of this margin is sufficient, but has not been established for all actual candidates.

Partial summation also gives an exact version of the endpoint accounting. Put $a=(\vartheta(x)-x)/x$, $v=\log x$ and

$$
Q(x)=\frac a v-\log\left(1+\frac{\log(1+a)}v\right),\qquad
T_2(x)=\sum_{p>x}\sum_{j\ge2}\frac1{jp^j}>0.
$$

For $x\ge121$, all logarithms are defined, and

$$
\log f(x)=I_\vartheta(x)-Q(x)+T_2(x).
$$

Indeed, writing $B_1$ for the Meissel–Mertens constant, partial summation yields $\sum_{p\le x}1/p=\log\log x+B_1+a/v-I_\vartheta(x)$. Add the higher-power terms in $\log\mathcal P(x)$ and use $B_1+\sum_p\sum_{j\ge2}1/(jp^j)=\gamma$. This proves the identity and the positive sign of $T_2$. Thus $I_\vartheta-Q+\log\mathscr L+b_N$ is another valid lower margin. It comes from the same classical identity, not a new analytic estimate.

### What remains after the prime-square contribution

For this paragraph choose the specific $\mathscr L(N)=R_-(N)$ above, which has Nicolas's leading correction $2\sqrt2/(\sqrt Y\log Y)$. An arbitrary positive envelope-ratio lower bound need not have that correction. The unconditional prime number theorem gives

$$
\psi(u)-\vartheta(u)=\vartheta(\sqrt u)+O(u^{1/3}\log u)
=(1+o(1))\sqrt u.
$$

Integrating against the positive kernel gives

$$
I_\psi(x)-I_\vartheta(x)=\frac{2+o(1)}{\sqrt x\log x}.
$$

It follows that

$$
\sqrt x\log x\,\mathfrak m_N
=2\sqrt2-2+\sqrt x\log x\,I_\psi(x)
-\frac{(\vartheta(x)-x)^2}{x^{3/2}}+o(1).
$$

Thus a sufficient candidate-specific input is: there are fixed $\eta>0$ and $N_1$ such that at the associated prime cutoff of **every actual candidate** $N\ge N_1$,

$$
\frac{(\vartheta(x)-x)^2}{x^{3/2}}
-\sqrt x\log x\,I_\psi(x)\le2\sqrt2-2-\eta.
$$

This would give strict Robin with a positive margin of order $1/(\sqrt{\log N}\log\log N)$ for sufficiently large candidates. It permits compensation between the signed tail and endpoint error. The endpoint penalty cannot be discarded from the prime number theorem alone: its being negligible at this scale requires $\vartheta(x)-x=o(x^{3/4})$. The exact $Q$ version has

$$
\sqrt x\log x\,Q(x)=\frac{(\vartheta(x)-x)^2}{2x^{3/2}}
\left(1+\frac1{\log x}+O(|a|)\right).
$$

For example, bounds $I_\psi(x)\ge-\kappa/(\sqrt x\log x)$ and $|\vartheta(x)-x|\le Kx^{3/4}$ with fixed nonnegative constants satisfying $\kappa+K^2/2<2\sqrt2-2$ would suffice. These are additional prime-distribution hypotheses, not consequences of a large divisor core or of a FIB address. No equivalence between this restricted sufficient condition and RH is asserted.

### The endpoint condition at actual self-tangent sources

There is a more specific source condition under which the squared endpoint
term above is already negligible. Take an actual regular self-tangent CA
integer $N=C_A$ with $A=\log N$ as in the
[archived workload interface](../Analytic/mantovanelli2026primeworkload.md).
Keep $x$ as the primorial cutoff of this same $N$:
$\vartheta(x)\le A<\vartheta(x^+)$, with $x^+$ the next prime.
It is not the largest prime factor of $C_A$ or the clock coordinate $A$.

The archived manuscript's §8, `thm:theta-normal-form`, equation
`eq:self-tangent-theta`, already gives

$$
A-\vartheta(A)=\sqrt{2A}\,(1+o(1))
$$

along regular returns tending to infinity. The source uses a strict
prime cutoff; changing to the weak $\vartheta$ used here costs at most
$O(\log A)$ and preserves this assertion. This return identity is reused,
not rederived. The manuscript's §11, `lem:external-extremal-input` and
`thm:persistent-obstruction`, also supplies the existing reduction to a
proper GA1 regular source at or above the Robin level if a nontrivial zeta zero lies in the right half-strip.
The estimates here apply to that selected source class; GA1, CA status,
or a five-window address alone is not the self-tangency hypothesis.

The [existing uniform short-interval supplier and inverse-$\vartheta$
argument](../Analytic/guthmaynard2024largevalues.md) can now be applied at
this actual $A$. With $H=A^{2/3}$, it gives
$\vartheta(A+H)-\vartheta(A)\sim H$. Since the return deficit is only
$O(\sqrt A)$, eventually $\vartheta(A+H)>A$.
There is a prime in $(A,A+H]$; at the first such prime the added mass is
$O(\log A)$, smaller than the return deficit, so its $\vartheta$ value
is still below $A$. Monotonicity therefore locates the same primorial
cutoff and its residual as

$$
0<x-A\le A^{2/3},\qquad
0\le h_N:=A-\vartheta(x)<\log x^+=O(\log A).
$$

Consequently $\vartheta(x)-x=-(x-A)-h_N$ and

$$
\frac{(\vartheta(x)-x)^2}{x^{3/2}}=O(A^{-1/6})=o(1),
\qquad
\sqrt x\log x\,Q(x)=O(A^{-1/6}).
$$

The second estimate uses the already displayed expansion of the exact
endpoint $Q$. The exponent $2/3$ is a convenient choice within the cited
uniform short-interval range, not a new prime-gap estimate. This application
does not require an effective starting threshold or assume RH, and it
does not claim the endpoint estimate at arbitrary FIB candidates.

There is also a controlled transfer of the unnormalized tail. The same
manuscript's §8, `thm:psi-normal-form`, gives
$\psi(A)-A=-(\sqrt2-1)\sqrt A+o(\sqrt A)$ at a regular return.
At the primorial cutoff, $\vartheta(x)=A-h_N$ and the classical
prime-power decomposition gives $\psi(x)=A+O(\sqrt A)$.
For $A\le u\le x$, monotonicity of $\psi$ hence bounds
$|\psi(u)-u|=O(A^{2/3})$. Integrating over the same interval against
$k(u)=O(A^{-2}/\log A)$ yields

$$
I_\psi(x)=I_\psi(A)+O\!\left(\frac{A^{-2/3}}{\log A}\right).
$$

With $Z_\psi(t)=\sqrt t\log t\,I_\psi(t)$ this is precisely

$$
Z_\psi(x)=c_NZ_\psi(A)+O(A^{-1/6}),\qquad
c_N=\frac{\sqrt x\log x}{\sqrt A\log A}
=1+O(A^{-1/3}).
$$

The factor $c_N$ must remain unless a suitable bound on $Z_\psi(A)$ is
available; $x/A\to1$ alone does not justify an additive $o(1)$ comparison
of the normalized tails. A fixed one-sided lower bound at $A$ can be
transported with this factor. No such lower bound follows from the return
identity, which fixes a point value of $\psi$ rather than its entire tail.

For $\mathscr L(N)=R_-(N)$, the existing comparison margin therefore
simplifies on this source class to

$$
\sqrt x\log x\,\mathfrak m_N
=2\sqrt2-2+Z_\psi(x)+o(1).
$$

This pays the endpoint requirement of that comparison, not its signed-tail
requirement. The source-clock pressure identity and its reserve constant
$2(\sqrt2-1)$ are already recorded in the FIB volume, §§87 and 93;
rewriting the remaining tail condition is not a new RH criterion or a
stronger Robin estimate. This is a paper application connecting two
existing observation cutoffs, with no Lean or originality certification.

### The 2026 signed formula and the available absolute-error scale

Broadbent–Fiori–Kadiri–Ng–Wilk, *Bounds for Mertens sums*, [arXiv:2608.01498v1](https://arxiv.org/abs/2608.01498v1), Proposition 13(i), equation (55), gives an unconditional explicit formula for $I_\psi(x)$ for $x\ge2$. Its proof, equations (82)–(83), also gives the form

$$
\begin{aligned}
I_\psi(x)={}&\frac{\log x+1}{\log^2x}
\sum_\rho\frac{x^{\rho-1}}{\rho(\rho-1)}\\
&-\sum_\rho\frac1{\rho(\rho-1)}
\int_x^\infty t^{\rho-2}\left(\frac1{\log^2t}+\frac2{\log^3t}\right)dt
-\frac{\log(2\pi)}{x\log x}-\frac12\kappa_0(x),
\end{aligned}
$$

where the sums run over the nontrivial zeta zeros with multiplicity and $\kappa_0(x)=\int_x^\infty\log(1-t^{-2})k(t)\,dt$. The proof uses absolute convergence after integration by parts to pass to the infinite endpoint. This is a signed formula; Proposition 13(ii) is a separate absolute-value estimate. Merely expressing the integral through zeros gives no needed one-sided bound at FIB-selected cutoffs. Equation (54) is also the partial-summation identity used above. The relevant statements and these proof steps were inspected; no complete proof audit or Lean verification of the preprint is claimed.

Fiori–Jaskari, *Explicit bounds for the prime number theorem*, [arXiv:2609.23222v2](https://arxiv.org/abs/2609.23222v2), Theorem 1.1 and Table 1, state for $u\ge e^3$ that

$$
\frac{|\psi(u)-u|}{u}
<0.2390\exp\left[-D\left(1+\frac{\log\log\log u}{15\log\log u}\right)
\frac{(\log u)^{3/5}}{(\log\log u)^{1/5}}\right],\qquad
D=\frac52\left(\frac53\right)^{1/5}\left(\frac{2000}{161967}\right)^{3/5}.
$$

This is a September 2026 unconditional preprint statement. Its theorem and table were read in the primary text; its full analytic proof and computations have not been independently audited. Even this error shape, with any fixed constant $c>0$ in its leading exponential, is asymptotically larger than the required scale:

$$
\frac{\exp[-c(\log x)^{3/5}/(\log\log x)^{1/5}]}{1/(\sqrt x\log x)}
\longrightarrow\infty.
$$

Integration introduces no improvement to a power of $x$: with a slightly smaller fixed $c$, the same exponential shape bounds $|I_\psi(x)|$. This compares the **guaranteed upper bounds**, not the unknown actual signed error, and does not prove that the candidate condition fails.

There is a stronger obstruction to a different proposed shortcut. Diamond–Pintz, *Oscillation of Mertens' product formula*, [JTNB 21 (2009), Theorem 1.1, printed p.524](https://doi.org/10.5802/jtnb.687), prove that $\sqrt x(\mathcal P(x)-e^\gamma\log x)$ has arbitrarily large positive and negative values. Hence no fixed $K$ gives $\mathcal P(x)\le e^\gamma\log x+K/\sqrt x$ for all sufficiently large $x$. This refutes that raw-product certificate; it does not refute Robin or the comparison normalized by $\log\vartheta(x)$.

### Return to the actual source budget

Use the notation of the FIB volume's §233.5: $t=e^\gamma\log\log A$, $s=\log A\log\log A$, and $C_*+H_*=(Z(N)/t)^s$ at the possible actual candidate. Put $B_N=(\log\log N/\log\log A)^s$. Either valid margin above gives

$$
C_*+H_*\le B_Ne^{-s\mathfrak m_N}.
$$

Therefore $B_Ne^{-s\mathfrak m_N}+\varepsilon_A<B_N$ suffices for the already stated target $C_*+\varepsilon_A<B_N$. For $0<\varepsilon_A<B_N$, the needed margin for this certificate is exactly

$$
\mathfrak m_N>-\frac1s\log(1-\varepsilon_A/B_N).
$$

The fixed-slack prime condition above is stronger. In a fixed-ratio window $N\in[A,C_0A]$, with $C_0>1$ fixed and $y=\log A$, it supplies $s\mathfrak m_N\gg\sqrt y$ and $B_N=(N/A)(1+o(1))$. Conditional on the previously stated high-loss estimate $\varepsilon_A=\exp[-(\pi^2/9)y/(\log y)^2+o(y/(\log y)^2)]$, the budget then holds eventually. This application stays at the same integer throughout. It does not supply the missing signed-error hypothesis, certify an effective starting threshold, or extend a candidate-only result to the full RH criterion.

At a common primorial cutoff, the signed integral and endpoint terms coincide. FIB information must independently restrict the attained cutoffs or supply an actual-candidate lower bound for $D_N=\log(\Sigma(N)/Z(N))$; an address change alone supplies neither.

On the full CA test set this self-cutoff deficit is identically zero, including after restriction to each integer's actual residue; see the [classical CA scope note](../Arith/alaoglu1944highly.md). A positive-deficit estimate is therefore only an option for other candidates. The signed comparison remains applicable to CA integers with $d_C=0$, without providing the missing prime-error estimate.

The [Guth–Maynard short-interval application](../Analytic/guthmaynard2024largevalues.md) makes one limitation precise. On the cutoffs at the lower endpoints of **all** prime-index FIB windows, a uniform eventual square-root-scale lower bound for $I_\psi$ already implies RH: monotonicity controls interpolation between samples, and the cited short-interval theorem bounds their gaps. The same implication has not been established for the cutoffs of actually existing low-loss candidates, whose gaps are unknown. These two sets of cutoffs must remain distinct when using the sufficient condition above.

## The exponent-excess bound at an actual tied CA candidate

The following connects the existing CA estimate to the actual exception
budget in the [Pollack application](../Scale/pollack2017nonresidues.md).
It is an application of the cited estimates, not a new analytic theorem
or a Lean-verified result.

Fix a threshold parameter $\epsilon_i$ from (3.3), and let
$N=N_{\epsilon_i}>N^{(0)}$ be the representative defined by (3.8),
including every prime-power layer whose activation price equals
$\epsilon_i$. Let $n$ be any actual CA maximizer at this same parameter.
Remark 3.1, printed p.11, describes both ordinary and extraordinary
ties: every such $n$ divides $N$. This comparison transports no
canonical composition or discriminant from $N$ to $n$.

The exponent excess is monotone under divisibility, so

$$
B_{\rm exp}(n)=\log\frac n{\operatorname{rad}(n)}
\le\log\frac N{\operatorname{rad}(N)}
=E=\sum_{k\ge2}\vartheta(\xi_k).
\tag{C1}
$$

Here $\operatorname{rad}(N)=\prod_{p\le\xi}p$ follows from (3.8);
the final equality is (4.3)–(4.4), printed p.23. To apply Lemma 4.1,
printed p.24, take $X=N'=N_{\epsilon_{i-1}}$. Since $N>N^{(0)}$,
the adjacent representative satisfies $X=N'\ge N^{(0)}$ and $X<N$.
Thus, with $t=\log\xi$,

$$
E\le U(\xi):=\sqrt{2\xi}
\left(1-\frac{\log2}{2t}+\frac{19.512}{t^2}\right).
\tag{C2}
$$

The boundary $N=N^{(0)}$ is not covered by this particular
instantiation of the lemma. For the same actual $n$ with canonical
unit bit one and nonsquare signed discriminant, reuse the Pollack
application's $H_1,T_1,R_1,m_1$. Combining its exponent inequality
with (C1)–(C2) gives the explicit comparison

$$
\log H_1(n)\le\log5+U(\xi).
\tag{C3}
$$

This includes intermediate tied maximizers. It changes neither their
actual $c\bmod H_1$, their primitive conductor $q$, nor the signed
Euler budget.

For clarity, the upper bound already recorded in the Pollack
application is $m_1\le\mathcal U_n:=|D|R_1/T_1^2$. Its numerical
value itself satisfies

$$
\mathcal U_n\ge\frac{|D|}{H_1^2}
\ge\frac{|D|}{25}\exp[-2U(\xi)],
\tag{C4}
$$

because $T_1\mid H_1$ and $R_1\ge1$. Under the **additional**
same-candidate assumptions $|D|\asymp n$ and $\xi\sim\log n$,
this lower bound on $\mathcal U_n$ is $n^{1-o(1)}$. Consequently
this upper-bound certificate cannot establish $m_1^b\le\log n$
for fixed $b>0$ in that regime, even after maximizing the allowed
supported square-factor removal. This is not a lower bound on $m_1$.
Independent conductor information or square factors outside this
supported exception budget could still give a smaller modulus.
The assumption $|D|\asymp n$ has not been established for the actual
remaining extremal candidates; (C4) is conditional in that comparison.

## An effective core bound at the selected GA2 source

This application improves the effective positive-core allowance, while
leaving the complete signed Robin tail unbounded. It uses the same
critical integer and clock throughout. The envelope theorem, GA2
comparisons, prime-power estimates, and core identity are existing
results; no originality or Lean verification is claimed for their
combination.

Under a Robin counterexample, use the selected source in the
[Polak application](../Analytic/polak2026finiterobinca.md#application-at-the-same-critical-source-and-clock):
$N$ is CA and GA2, $A=\log N$, $P=P^+(N)$, and $P<A<P^+$.
Its actual exponents attain the full-support minimum at price
$1/(A\log A)$, so

$$
\Delta(N)=I_\psi(A)+D^*(A),\qquad
D^*(A)=R_{\rm core}(N,A)-C_{\rm pp}(A).
\tag{G1}
$$

Set $L=\log A$ and $T=\sqrt A L$. The classical CA record property in
[Alaoglu–Erdős](../Arith/alaoglu1944highly.md) gives
$\Sigma(N)=Z(N)$, where $Z(n)=\sigma(n)/n$.
Let $x$ be the primorial cutoff
$\vartheta(x)\le A<\vartheta(x^+)$, so
$\Phi(N)=\mathcal P(x)$, with
$\mathcal P(u)=\prod_{q\le u}(1-1/q)^{-1}$.
Since $\vartheta(P)\le A$, we have $x\ge P$.
Every prime in $(P,x]$ is absent from $N$ and exceeds $A$.

### Cancelling the suffix at the actual clock

For each such prime $q$, the GA2 comparison with $qN$ gives

$$
\log(1+1/q)
\le\log\frac{\log(A+\log q)}{\log A}
\le\frac{\log q}{A\log A}.
\tag{G2}
$$

The final inequality is the concavity tangent for
$u\mapsto\log\log(A+u)$ at $u=0$. Equivalently, the already established
CA optimality at price $1/(A\log A)$ supplies this local upper bound.
It is not a new gain from jointly optimizing different integers.
Using $\log(q/(q-1))=\log(1+1/q)-\log(1-q^{-2})$ yields

$$
\log\frac{\mathcal P(x)}{\mathcal P(P)}
\le\frac{\vartheta(x)-\vartheta(P)}{A\log A}
  +\sum_{q>A}-\log(1-q^{-2}).
\tag{G3}
$$

Put $m=\lfloor A\rfloor$. The prime sum is at most the integer sum,
which telescopes:

$$
\sum_{q>A}-\log(1-q^{-2})
\le\sum_{n=m+1}^\infty-\log(1-n^{-2})
=\log\frac{m+1}{m}<\frac1{A-1}.
\tag{G4}
$$

Consequently Nicolas's effective $R_-(N)$ above and
$\Sigma(N)=Z(N)$ give

$$
\begin{aligned}
R_{\rm core}(N,A)
&=\frac{A-\vartheta(P)}{A\log A}
  +\log\frac{\mathcal P(P)}{Z(N)}\\
&>\log R_-(N)+\frac{A-\vartheta(x)}{A\log A}
                -\frac1{A-1}\\
&\ge\log R_-(N)-\frac1{A-1}.
\end{aligned}
\tag{G5}
$$

This uses the primorial cutoff only to cancel its missing-prime suffix.
It neither transports $I_\psi(A)$ to $x$ nor requires an effective
prime-gap bound or an endpoint estimate for $\vartheta(x)-x$.

### An effective allowance stronger than the existing core envelope

The [Dusart prime-power input](../Weil/dusart2010estimates.md#同一-robin-来源的有效素数幂修正),
Proposition 3.2, gives
$TC_{\rm pp}(A)<2.00014+2.67A^{-1/6}$.
For $N\ge N^{(0)}$ and $L\ge26$, put

$$
b(L)=2\sqrt2-\frac{(2+\log2)\sqrt2}{L}+\frac{6.78}{L^2}.
$$

Then $0<b(L)<3$, and $R_-(N)=1+b(L)/T$.
The elementary inequality $\log(1+u)\ge u-u^2/2$, $u\ge0$, gives
$T\log R_-(N)>b(L)-5/T$.
Also $T/(A-1)<2L/\sqrt A$. Combining these inequalities with
(G1) and (G5) gives the explicit bound

$$
\boxed{\sqrt A\log A\,D^*(A)>\mathcal E(L),}
\tag{G6}
$$

where

$$
\mathcal E(L)=2\sqrt2-\frac{(2+\log2)\sqrt2}{L}
 +\frac{6.78}{L^2}-2.00014-2.67e^{-L/6}
 -(2L+5/L)e^{-L/2}.
\tag{G7}
$$

This is strictly stronger than the published $D_{\rm lb}(A)$ on the
whole range $L\ge26$, not just its half-unit simplification.
To check the comparison, set $a=\log2$ and

$$
U(L)=\frac1{\sqrt2}
\left(\frac L{L+a}-\frac{2L}{(L+a)^2}\right).
$$

The displayed definition of $D_{\rm lb}$ in the Polak note, with
$j_A>0$ and $s_A>0$, gives $D_{\rm lb}(A)<j_A/2<U(L)$.
For $L\ge26$,

$$
U'(L)=\frac1{\sqrt2}
\left(\frac a{(L+a)^2}+\frac{2(L-a)}{(L+a)^3}\right)
<\frac{a+2}{\sqrt2L^2}.
$$

Both exponential error terms in (G7) decrease, hence

$$
(\mathcal E-U)'(L)>
\frac1{L^2}\left(\frac{a+2}{\sqrt2}-\frac{13.56}{L}\right)>0.
$$

Elementary rational bounds
$1.414<\sqrt2<1.415$, $0.69<\log2<0.70$,
$e^{13/3}>75$, and $e^{13}>400000$ give
$\mathcal E(26)>0.65$ and $U(26)<0.64$.
For the exponential bounds one can use
$\sum_{j=0}^9 4^j/j!>54$,
$e^{1/3}>25/18$, and $e>8/3$.
The comparison therefore has the uniform strict surplus

$$
\mathcal E(L)>D_{\rm lb}(A)+0.01\qquad(L\ge26).
\tag{G8}
$$

Moreover $\mathcal E$ is increasing on this range and
$\lim_{L\to\infty}\mathcal E(L)=2\sqrt2-2.00014$.
This is the limit of the lower-bound function, not a new assertion
about the attained core's asymptotic. The core asymptotic
$2(\sqrt2-1)$ is already recorded in the FIB volume, §93.

### Paying the thresholds and retaining the signed obligation

The existing [Axler finite stop](../notes/axler2023robin.md),
Lemma 2.3, puts this selected source above the $K$th primorial,
$K=999999476056$. Hence $A>K\log2>K/2$ and $L>26$.
For the latter comparison, $e<11/4$ and
$(11/4)^{26}<4\cdot10^{11}<K/2$ suffice.

The exact $N^{(0)}$ in Nicolas's (3.13), printed p.12, has largest prime
$1000000007$ and maximum exponent $33$. It divides the $33$rd power of
that primorial. Dusart's Theorem 5.2, $k=0$, therefore gives

$$
\log N^{(0)}\le33\vartheta(1000000007)
<66(1000000007)<K/2<A.
$$

Thus the $6.78$ branch of Theorem 1.3 is paid using the same finite
supplier as the previous core application. The decimal approximation
to $\log N^{(0)}$ is not used to define or certify its threshold.
No new finite computation, unbounded source sequence, or additional
large finite Robin theorem is needed for (G6)–(G8).

At this fixed source the resulting sufficient condition is

$$
\sqrt A\log A\,I_\psi(A)\ge-\mathcal E(\log A).
\tag{G9}
$$

The strict core inequality then supplies strict Robin.
For a zero-response representation, retain the elementary terms from the
full signed formula above. With $L=\log A$, write

$$
\begin{aligned}
R_{\rm elem}(A)
&=\frac{\log(2\pi)}{AL}
 +\frac12\int_A^\infty\log(1-x^{-2})k(x)\,dx,\\
r_A&=\sqrt A L\,R_{\rm elem}(A).
\end{aligned}
$$

Thus $R_{\rm elem}=\log(2\pi)/(AL)-T_{\rm triv}$ in the notation
of (V4)–(V6), and it is $R_{\rm Ak}(1;A)$ in the Akatsuka formula below.
For $A\ge e^2$, the already used inequality
$-\log(1-u)\le u/(1-u)$ and $\int_A^\infty k(x)\,dx=1/(AL)$ give

$$
0<\frac{\log(2\pi)-1/[2(A^2-1)]}{\sqrt A}
\le r_A\le\frac{\log(2\pi)}{\sqrt A}.
$$

This is the elementary correction to the nontrivial-zero response,
not another zero term. In particular, the exact source identity and
(G9) read

$$
-\sqrt A L\,I_\psi(A)=\sqrt A L\,Z_{\rm orig}(A)+r_A,
\qquad
\sqrt A L\,Z_{\rm orig}(A)+r_A\le\mathcal E(L).
$$

The second inequality is equivalent to (G9). Although $r_A\to0$, its
positive sign must be retained in exact budgets. Every subsequent
approximation to $Z_{\rm orig}$ still requires this correction when
used to bound the full integral. These are applications of the existing
explicit formula, not a new signed estimate or Lean verification.

A selected counterexample would instead have to satisfy
$\sqrt A\log A\,I_\psi(A)<-\mathcal E(\log A)$.
The new allowance is weaker as a tail requirement than the existing
$-D_{\rm lb}(A)$ requirement; neither signed tail bound has been proved.
The full integral over $[A,\infty)$ remains in (G9).
This paper-level improvement does not prove RH, and finite source
checks and source inspection do not certify its external premises.

## The same effective allowance on actual GA2 cores

The allowance $\mathcal E$ in (G7) also bounds the actual extended core
of an arbitrary large GA2 integer. This uses the envelope theorem at
the original integer, without identifying it with an envelope maximizer
or a CA optimizer. It does not strengthen the independent $D^*(A)$.

Let $N$ be GA2, $A=\log N$, $L=\log A$, and $T=\sqrt A L$, with
$N\ge N^{(0)}$ and $L\ge26$. The
[GA2 support argument](../Analytic/polak2026finiterobinca.md#application-to-arbitrary-ga2-sources-including-extra-prime-support)
gives every $p\le A$ as a divisor of $N$. In particular
$\vartheta(A)\le A$. Let $x$ be the last prime for which
$\vartheta(x)\le A<\vartheta(x^+)$; its prime set includes all primes
at most $A$. Numeric $x\ge A$ is unnecessary. As above,
$\Phi(N)=\mathcal P(x)$ and $Z(N)\le\Sigma(N)$, so

$$
\frac{\mathcal P(x)}{Z(N)}
\ge\frac{\Phi(N)}{\Sigma(N)}\ge R_-(N).
\tag{A1}
$$

Every prime $q$ in the suffix $(A,x]$ satisfies
$\log(1+1/q)<1/q<\log q/(A\log A)$, whether or not $q$ divides
$N$. The Euler-factor splitting used in (G3), followed by the same
integer-tail payment (G4), therefore gives

$$
\begin{aligned}
\log\frac{\mathcal P(x)}{\mathcal P(A)}
&\le\frac{\vartheta(x)-\vartheta(A)}{A\log A}
 +\sum_{q>A}-\log(1-q^{-2})\\
&<\frac{\vartheta(x)-\vartheta(A)}{A\log A}+\frac1{A-1}.
\end{aligned}
\tag{A2}
$$

The non-strict first comparison and strict positive tail allowance also
cover an empty suffix. No absent-prime premise is used here.

The actual core in the linked extra-support identity is

$$
\begin{aligned}
K_N(A)
&=\frac{A-\vartheta(A)}{A\log A}
   +\log\frac{\mathcal P(A)}{Z(N)}-C_{\rm pp}(A)\\
&=\sum_{p\le A}\Phi_{p,A}(v_p(N))-C_{\rm pp}(A)
  +\sum_{\substack{p>A\\p\mid N}}\Xi_{p,A}(v_p(N)),\\
\Delta(N)&=I_\psi(A)+K_N(A).
\end{aligned}
\tag{A3}
$$

Combining (A1)–(A2) and $\vartheta(x)\le A$ gives

$$
K_N(A)>\log R_-(N)-\frac1{A-1}-C_{\rm pp}(A).
\tag{A4}
$$

The existing estimates used in (G6)–(G7) apply to this right-hand side
unchanged. They give

$$
\boxed{T K_N(A)>\mathcal E(L)>D_{\rm lb}(A)+0.01.}
\tag{A5}
$$

The $D_{\rm lb}$ comparison is (G8), not a new computation. Since GA2
gives $\Delta(N)\le0$, every such actual source must satisfy

$$
\boxed{T I_\psi(A)<-\mathcal E(L).}
\tag{A6}
$$

Thus the [conditional unbounded GA2 family](../Arith/caveney2012sacaga.md#the-published-unbounded-ga2-supplier-under-rh-failure)
can be used with this stronger allowance. An eventual lower bound
$T I_\psi(A)\ge-\mathcal E(L)$ on all sufficiently large GA2 clocks
would contradict that family under the right-half-strip zero condition. This signed lower bound
remains unproved.

The result estimates $K_N(A)$, not $D^*(A)$: the inequality
$K_N(A)\ge D^*(A)$ does not transport a lower bound backwards to the
minimum. The selected CA source has equality by (G1); arbitrary GA2
sources have no such equality here. This is a source-scope application
of the existing envelope and payment estimates, without a new core
theorem, originality claim, finite verification, or Lean result.

### All-integer forward comparisons bound the envelope deficit

The CNS tail maximizers also retain more information than GA2 alone
provides for this argument. Let $N>e$ satisfy
$G(m)\le G(N)$ for every integer $m\ge N$, and keep the existing
$D_N=\log(\Sigma(N)/Z(N))\ge0$. Choose an actual $d\le N$ attaining
$\Sigma(N)$ and put

$$
m=d\left\lceil\frac Nd\right\rceil,
\qquad N\le m<N+d\le2N.
$$

Divisibility monotonicity gives $Z(d)\le Z(m)$. Applying the same
forward record condition at this actual $m$ gives

$$
\frac{\Sigma(N)}{Z(N)}
\le\frac{Z(m)}{Z(N)}
\le\frac{\log\log m}{\log\log N}
<\frac{\log\log(2N)}{\log\log N}.
$$

Hence, with the same $A=\log N$ and $L=\log A$,

$$
\boxed{0\le D_N
<\log\frac{\log(A+\log2)}{\log A}
<\frac{\log2}{A\log A}.}
$$

The last comparison is the strict concavity tangent used in (G2).
The case $d=N$ or $m=N$ has $D_N=0$ and satisfies these strict
positive allowances. The constructed $m$ need not be a multiple of
$N$, so this proof uses the all-integer forward comparisons of the
published tail maximizers, rather than just their GA2 comparisons.

Along the CNS family under the right-half-strip zero condition,

$$
0\le\sqrt A\log A\,D_N<\frac{\log2}{\sqrt A}\longrightarrow0.
$$

Thus replacing $Z(N)$ by $\Sigma(N)$ loses only a vanishing amount at
the original critical scale on these actual sources. Conversely, an
upper bound of this size cannot supply a fixed positive lower funding
term from $D_N$. It neither identifies an exponent profile nor makes
$N$ CA or GA1. This is a short application of standard divisibility
monotonicity and the existing source comparisons, without a priority
claim, new Lean wrapper, or signed-tail estimate.

## A fixed positive scale mixture cannot remove the functional-equation weight

The signed formula above and the actual-source condition (G9) are
retained here. Durkan–Hughes–Pearce-Crump, *Generalisations of the
Landau–Gonek theorem and applications to mean values of zeta*,
[arXiv:2601.18025v1](https://arxiv.org/abs/2601.18025v1), Theorem 5,
instead estimates the dyadic sum

$$
D_T(X)=\sum_{T<\operatorname{Im}\rho\le2T}\chi(\rho)X^\rho,
\qquad \zeta(s)=\chi(s)\zeta(1-s).
$$

The sum uses the actual zeros with multiplicity. Its complex,
zero-dependent weight is part of the theorem; the RH-dependent errors
cannot be used unconditionally. This application addresses only one
proposed weight-removal interface. It does not reassess that theorem,
claim an original transform obstruction, or provide Lean verification.

Fix the same cutoff $A>1$ throughout. The coefficient contributed by
the original tail to a zero $s$ is

$$
F_A(s)=\frac1s\int_A^\infty
u^{s-2}\frac{1+\log u}{\log^2u}\,du,
\qquad 0<\operatorname{Re}s<1.
\tag{M1}
$$

In the signed explicit formula its contribution is $-F_A(\rho)$.
The pole term and the trivial-zero integral remain those displayed
above. Integration by parts identifies (M1) with the two corresponding
terms of that existing formula; no zero tail is truncated here.

### The original coefficient already has a positive Mellin representation

Put $k(u)=(1+\log u)/(u^2\log^2u)$. Since

$$
\int_v^\infty k(u)\,du=\frac1{v\log v}\qquad(v>1),
$$

integrating $x^{s-1}$ over $0<x<u$ and changing the order gives

$$
F_A(s)=\int_0^\infty
\frac{x^{s-1}}{\max(A,x)\log\max(A,x)}\,dx.
\tag{M2}
$$

For real $0<s<1$ this follows by Tonelli. For complex $s$ in the
same strip, the absolute integral is the finite integral with exponent
$\operatorname{Re}s$, so Fubini gives the identical formula. Thus
$F_A(s)=\int x^s\,d\nu_A(x)$ for the positive scale measure

$$
d\nu_A(x)=\frac{dx}{x\max(A,x)\log\max(A,x)}.
$$

This representation by itself supplies no one-sided bound for the
signed zero sum. Applying it directly to $D_T$ would retain the unwanted
$\chi(\rho)$ factor.

### The reciprocal weight destroys fixed positive scale representability

The classical functional equation, in
[DLMF 25.4.2](https://dlmf.nist.gov/25.4.E2), has

$$
\chi(s)=2^s\pi^{s-1}\sin(\pi s/2)\Gamma(1-s).
$$

Consequently, for real $\sigma\uparrow1$,
$\chi(\sigma)>0$ and $\chi(\sigma)^{-1}\sim(1-\sigma)/2$.
For $0<\sigma<1$, $F_A(\sigma)/\chi(\sigma)$ is strictly positive,
but

$$
\lim_{\sigma\uparrow1}\frac{F_A(\sigma)}{\chi(\sigma)}=0.
\tag{M3}
$$

To verify the endpoint, set $\epsilon=1-\sigma$ and
$w(u)=(1+\log u)/\log^2u$, which tends to zero. For every $\eta>0$,
choose $B\ge A$ with $w(u)\le\eta$ for $u\ge B$. The finite-prefix
contribution to $\epsilon\int_A^\infty u^{-1-\epsilon}w(u)\,du$
tends to zero, while its tail is at most
$\eta\epsilon\int_B^\infty u^{-1-\epsilon}du
=\eta B^{-\epsilon}\le\eta$. This proves (M3), including the
complete infinite tail and the fixed original cutoff.

Suppose a nonnegative Borel measure $\mu_A$ on $(0,\infty)$ had
finite real moments throughout $0<\sigma<1$ and satisfied the exact
all-strip transport identity

$$
F_A(s)=\chi(s)\int_0^\infty X^s\,\mu_A(dX),
\qquad 0<\operatorname{Re}s<1.
\tag{M4}
$$

It may depend on $A$, but is fixed as $s$ varies. Fatou along any real
sequence $\sigma\uparrow1$ and (M3) imply

$$
0\le\int_0^\infty X\,\mu_A(dX)
\le\liminf_{\sigma\uparrow1}\int_0^\infty X^\sigma\,\mu_A(dX)=0.
$$

Since $X>0$ everywhere on the scale domain, $\mu_A=0$. This contradicts
the strict positivity of $F_A(\sigma)/\chi(\sigma)$. Hence no such
nonnegative measure exists, even without requiring finite total mass
or a finite first moment in advance. Matching the real interval alone
already produces the contradiction.

If (M4) held, each finite dyadic actual-zero multiset would obey
$\sum F_A(\rho)=\int D_T(X)\,\mu_A(dX)$, with its multiplicities
unchanged. The result rules out this fixed positive, all-strip kernel
transport before any summation over heights. It does not rule out
signed or complex measures, interpolation only on the actual zero
set, height-dependent transforms, or approximation with a separately
bounded remainder. Those are different interfaces requiring their own
integrability, uniform error and sign estimates. In particular, an
all-strip identity is a sufficient universal matching requirement,
not a necessary condition for every use of the weighted theorem.

No estimate for the original signed $I_\psi(A)$ follows. Condition
(G9) remains unproved at the same selected integer with the full tail.

## Exact signed scale transport and the cost of its large-scale tail

The preceding positive-measure exclusion leaves signed and complex
transports open. For the same fixed $A>1$ and original coefficient
$F_A$ in (M1), a classical cosine–Mellin calculation constructs a real
signed transport. Its absolute moments also explain why the displayed
error in Durkan–Hughes–Pearce-Crump's Theorem 5 cannot simply be
integrated over all scales. This is an application of classical
transforms and the already assessed theorem, with no originality or
Lean-verification claim.

### A reciprocal-coordinate cosine transform

Let $h_A(u)=1/[\max(A,u)\log\max(A,u)]$ and put

$$
v_A(x)=\frac{h_A(1/x)}x=
\begin{cases}
1/\log(1/x),&0<x\le1/A,\\
1/(A\log A\,x),&x\ge1/A.
\end{cases}
\tag{S1}
$$

The two branches agree at $1/A$. Set $v_A(0)=0$.
The function is locally absolutely continuous, tends to zero at
infinity, and has the integrable derivative

$$
v_A'(x)=
\begin{cases}
1/[x\log^2(1/x)],&0<x<1/A,\\
-1/(A\log A\,x^2),&x>1/A,
\end{cases}
\qquad \int_0^\infty|v_A'(x)|\,dx=\frac2{\log A}.
$$

Define the improper cosine transform for $X>0$ by

$$
g_A(X)=2\int_0^\infty v_A(x)\cos(2\pi Xx)\,dx
=-\frac1{\pi X}\int_0^\infty v_A'(x)\sin(2\pi Xx)\,dx.
\tag{S2}
$$

The first integral converges by Dirichlet on its $1/x$ tail; the
second is absolutely convergent. Integration by parts gives the
equality without a boundary term. In particular,

$$
|g_A(X)|\le\frac2{\pi X\log A}.
\tag{S3}
$$

At the other endpoint, splitting the tail at $1/X$ gives

$$
g_A(X)=\frac2{A\log A}\log(1/X)+O_A(1)
\qquad(X\downarrow0).
\tag{S4}
$$

Indeed, the compact part is bounded. In the tail integral, subtracting
one from the cosine between $1/A$ and $1/X$ has a bounded integral
after the substitution $t=Xx$, and the integral from $1/X$ to
infinity is bounded by Dirichlet. Thus
$\int_0^\infty X^{\sigma-1}|g_A(X)|\,dX<\infty$ for every
$0<\sigma<1$.

The standard cosine moment in
[DLMF 5.9.6](https://dlmf.nist.gov/5.9.E6), followed by integration
by parts, yields

$$
\int_0^\infty t^{s-2}\sin t\,dt
=\frac{\Gamma(s)\cos(\pi s/2)}{1-s}
\qquad(0<\operatorname{Re}s<1).
$$

Applying this to the second integral in (S2) is a justified Fubini
step: its absolute double integral is a finite constant depending on
$\sigma=\operatorname{Re}s$ times
$\int_0^\infty|v_A'(x)|x^{1-\sigma}\,dx<\infty$.
Integration by parts in $x$ then gives

$$
\begin{aligned}
\int_0^\infty X^{s-1}g_A(X)\,dX
&=2(2\pi)^{-s}\Gamma(s)\cos(\pi s/2)
\int_0^\infty v_A(x)x^{-s}\,dx\\
&=\frac{F_A(s)}{\chi(s)}.
\end{aligned}
\tag{S5}
$$

Here $x=1/u$ identifies the last integral with (M2), and the
classical functional equation identifies its prefactor with
$\chi(1-s)=1/\chi(s)$. Thus $d\mu_A(X)=g_A(X)dX/X$ is a locally
finite real signed Borel scale measure with finite absolute moments
throughout the open strip; finite total variation is not required.
The preceding positive-measure result and the strictly positive real
moments imply that this density has both signs; no large-$X$
pointwise asymptotic or sign location is assumed.

For each finite actual dyadic zero multiset, (S5) gives the exact
coefficient identity

$$
\sum_{T<\operatorname{Im}\rho\le2T}F_A(\rho)
=\int_0^\infty D_T(X)\,\mu_A(dX).
\tag{S6}
$$

Absolute strip moments justify the finite sum interchange and preserve
all multiplicities. Summing over infinitely many height blocks is a
separate interchange or remainder obligation; (S6) alone does not pay it.

### Every absolutely integrable exact transport has a missing higher moment

There is a sharper endpoint than (M3). With $L=\log A$ and
$\epsilon=1-\sigma\downarrow0$, substituting $u=e^y$ in (M1) gives

$$
F_A(1-\epsilon)=\frac1{1-\epsilon}
\int_L^\infty e^{-\epsilon y}\left(\frac1y+\frac1{y^2}\right)dy
=\log(1/\epsilon)+O_A(1).
$$

For the $1/y$ integral, split at $1/\epsilon$: replacing the
exponential by one below that point changes the answer by at most
one, while the rescaled tail is a fixed convergent integral. The
$1/y^2$ integral is at most $1/L$. Since
$\chi(1-\epsilon)^{-1}=\epsilon/2+O(\epsilon^2)$,

$$
\frac{F_A(1-\epsilon)}{\chi(1-\epsilon)}
=\frac\epsilon2\log(1/\epsilon)+O_A(\epsilon).
\tag{S7}
$$

Suppose any locally finite signed or complex Borel scale measure
$\mu$, allowing infinite total variation, had finite absolute
moments at every $0<\sigma<1$, realized the exact all-strip
identity (M4), and also had a finite absolute moment at $1+\delta$
for some $\delta>0$. For $\sigma$ in a neighborhood of one,
$X^\sigma\log X$ is dominated against $|\mu|$ by a fixed
subunit moment on $0<X<1$ and the $1+\delta$ moment on $X\ge1$.
Dominated convergence therefore makes $\int X^\sigma\,\mu(dX)$
differentiable at one, with a finite derivative. Its value there is
zero by (M3). But (S7) forces its left difference quotient to tend
to $-\infty$, a contradiction. Hence every such exact transport has

$$
\boxed{\int_0^\infty X^{1+\delta}\,|\mu|(dX)=\infty
\quad\text{for every }\delta>0.}
\tag{S8}
$$

This includes the constructed real density. Its divergent higher
moment comes from $X\ge1$, because its absolute subunit moments
already bound the contribution of $0<X<1$. No explicit asymptotic
for $g_A$ is needed for this moment obstruction.

### Consequence for the existing error supplier

Theorem 5, printed p.4, equation (2.1), is uniform for $X\ge1$ and
$T>1$. One term in its displayed absolute-error majorant is

$$
\frac{(\log T)^2}{\sqrt T}\,X^{1+1/\log T}.
$$

For every fixed $T>1$, (S8) shows that integrating this term against
the total variation of any exact all-strip transport is infinite.
Thus the displayed error majorant cannot, by direct absolute
integration over $[1,\infty)$, control the complete signed transport
in (S6). This is a limitation of that guaranteed majorant, not a
claim that the actual error integral diverges. The source theorem
also leaves the scale interval $(0,1)$ to a separate argument.

Using a scale truncation requires an independent bound for its
complement. A cancellation-sensitive integrated remainder, a
different large-scale error estimate, or matching only on the actual
zero set could change the conclusion. No such supplier is established
here. The original infinite $I_\psi(A)$ tail, same selected integer,
and sufficient condition (G9) remain unproved.

## A finite first absolute moment controls a scale complement

The higher-moment obstruction (S8) does not assert that the first
absolute moment is infinite. For the constructed density, that endpoint
is finite and has an explicit tail allowance. The following estimates
use (S1)–(S6), without repeating the cosine–Mellin transport proof or
the Durkan–Hughes–Pearce-Crump theorem. They are paper-level applications
of the elementary Dirichlet estimate for an oscillatory integral; no
originality, numerical-experiment or Lean-verification claim is made.

### An explicit bound at the large-scale endpoint

Let $A\ge e^2$, $L=\log A$ and $k=2\pi X\ge A$. On
$0<x\le1/A$ the function

$$
u(x)=\frac1{x\log^2(1/x)}
$$

is decreasing: its derivative is
$-(\log(1/x)-2)/[x^2\log^3(1/x)]\le0$. Split the first branch of
$v_A'$ in (S2) at $1/k$. On its initial part,

$$
\left|\int_0^{1/k}u(x)\sin(kx)\,dx\right|
\le k\int_0^{1/k}\frac{dx}{\log^2(1/x)}
\le\frac1{\log^2k}.
$$

For a nonnegative decreasing function $w$ on $[a,b]$, integrating
against the primitive $\int_a^x\sin(kt)dt$, whose modulus is at most
$2/k$, gives
$|\int_a^bw(x)\sin(kx)dx|\le2w(a)/k$.
Apply this once to $u$ on $[1/k,1/A]$, and once to
$1/(ALx^2)$ on $[1/A,\infty)$. These contributions are bounded by
$2/\log^2k$ and $2A/(kL)$ respectively. Thus

$$
\boxed{
|g_A(X)|\le\frac3{\pi X\log^2(2\pi X)}
             +\frac A{\pi^2X^2L}
\qquad(2\pi X\ge A\ge e^2).}
\tag{C1}
$$

This is a bound rather than an asserted asymptotic or an eventual sign
for the density. Integrating it gives, for $R\ge A$,

$$
J_A(R):=\int_R^\infty|g_A(X)|\,dX
\le\frac3{\pi\log(2\pi R)}+\frac A{\pi^2RL}
<\frac2{\log R}.
\tag{C2}
$$

For the last inequality, put $v=R/A\ge1$ and use
$1+\log v/L\le v$, so $A/(RL)\le1/\log R$; also
$3/\pi+1/\pi^2<2$. The existing small-$X$ estimate (S4) and local
continuity of (S2) then give

$$
\int_0^\infty X\,|\mu_A|(dX)
=\int_0^\infty|g_A(X)|\,dX<\infty.
\tag{C3}
$$

Dominated convergence at the endpoint $\sigma\uparrow1$, using (S4),
(C3) and the exact strip moments, also transports (M3) to the signed
identity

$$
\int_0^\infty X\,\mu_A(dX)
=\int_0^\infty g_A(X)\,dX=0.
\tag{C4}
$$

This signed cancellation coexists with a finite, positive first
absolute moment and with the divergent higher moments in (S8).

### Bound the actual block remainder on its scale complement

Keep the actual positive-ordinate zero multiset
$\mathcal Z_T=\{\rho:T<\operatorname{Im}\rho\le2T\}$, with every
multiplicity, and $D_T$ from the preceding note. Let $M_T(X)$ be the
three-branch main expression in the already assessed Theorem 5, and
define its actual remainder by

$$
\mathcal E_T(X)=D_T(X)-M_T(X),\qquad X\ge1.
$$

For $X\ge R\ge\max(A,T)$ its third branch applies. With
$y=\pi X/T>1$ it is

$$
M_T(X)=-X\sum_{y\le n<2y}\frac{\Lambda(n)}n
                                    e^{2\pi iX/n}.
$$

The [already inspected Dusart inputs](../Weil/dusart2010estimates.md)
$\vartheta(t)<2t$ and
$\psi(t)-\vartheta(t)<1.00007\sqrt t+1.78t^{1/3}$ give
$\psi(t)<5t$ for $t\ge1$. Hence

$$
|M_T(X)|\le\frac Xy\psi(2y)<10X.
$$

Define the finite block factor

$$
K_T=\sum_{\rho\in\mathcal Z_T}
                   |\chi(\rho)|T^{\operatorname{Re}\rho-1}.
$$

Because $0<\operatorname{Re}\rho<1$ and $X\ge T$,
$|D_T(X)|\le XK_T$. Thus the actual remainder, independently of
its printed superlinear majorant, obeys

$$
\boxed{
\int_R^\infty|\mathcal E_T(X)|\,|\mu_A|(dX)
\le(K_T+10)J_A(R)
<\frac{2(K_T+10)}{\log R}
\quad(R\ge\max(A,T),\ A\ge e^2).}
\tag{C5}
$$

The factor $K_T$ refers to the same actual finite multiset; it is not
an RH assumption, a numerical zero certificate or a selected favorable
configuration. In particular (C5) does not change the real parts to
$1/2$. It shows that this constructed transport's actual large-scale
remainder is absolutely integrable for each fixed block, although
direct integration of the published majorant remains infinite.
The two statements concern different integrands and do not contradict
one another.

### The omitted scale complements can receive a full height budget

Let $T_j=2^{j-1}T_0$, $j\ge1$, for any fixed $T_0>1$.
For any chosen $\varepsilon>0$, select finite cutoffs

$$
R_j\ge\max(A,T_j),\qquad
\log R_j\ge\frac{2^{j+1}(K_{T_j}+10)}{\varepsilon}.
\tag{C6}
$$

Then the entire, unbounded sequence of scale-complement remainders
has the absolute allowance

$$
\sum_{j\ge1}\left|
\int_{R_j}^\infty\mathcal E_{T_j}(X)\,\mu_A(dX)\right|
<\varepsilon.
\tag{C7}
$$

This follows directly from (C5) and $\sum_{j\ge1}2^{-j}=1$.
All ordinates above $T_0$ remain assigned to their original dyadic
blocks. No finite-height RH verification, critical-line substitution
or discarded infinite-height suffix is involved. The cutoffs depend
on $A$, the block factor and the requested allowance; a fixed moderate
cutoff is not asserted to suffice.

For each block, its exact coefficient sum in (S6) can consequently
be kept in the grouped form

$$
\begin{aligned}
\sum_{\rho\in\mathcal Z_{T_j}}F_A(\rho)
={}&\int_0^1D_{T_j}(X)\,\mu_A(dX)
   +\int_1^\infty M_{T_j}(X)\,\mu_A(dX)\\
 &+\int_1^{R_j}\mathcal E_{T_j}(X)\,\mu_A(dX)
   +r_j,\qquad \sum_{j\ge1}|r_j|<\varepsilon.
\end{aligned}
\tag{C8}
$$

The small-scale term is retained, and the main-expression integral
exists by (C3) and its finite-scale branches. The original integrated
explicit formula already supplies absolute convergence of the
$F_A(\rho)$ zero series. Together with (C7), this permits summing
(C8) with its first three terms **grouped per block**; it does not
permit separating those three infinite series without further
estimates. In the real signed explicit formula the conjugate blocks
give $-2\operatorname{Re}\sum F_A(\rho)$, so the complementary error
allowance is $2\varepsilon$ before the original
$\sqrt A\log A$ normalization. Pole and trivial-zero contributions
are unchanged.

This pays one complement obligation without proving the original
one-sided Robin bound. The remaining grouped small-scale, main and
retained-error terms still require a signed estimate at the same
selected cutoff. The printed theorem's error can be integrated on
each finite retained scale interval, but (C6) supplies no bound making
that increasing cost fit the Robin reserve. No such uniform balance,
effective zero computation or proof of RH is asserted here.


## Centering the large-scale arithmetic main expression

The first-moment cancellation (C4) also removes the continuous
prime-density contribution of the third branch of $M_T$. The
[previously assessed Fiori–Jaskari application](../Weil/broadbent2026mertens.md)
supplies an independent bound for the remainder. This concerns the
arithmetic main expression, with the same kernel and height blocks;
it does not estimate the actual zero remainder $\mathcal E_T$ or
reproduce the prime-number-theorem proof. These deductions are
paper-level applications with no originality or Lean-verification claim.

### Keep the moving frequency in the prime-error estimate

Reuse the explicit positive constant

$$
d=\frac52\left(\frac53\right)^{1/5}
            \left(\frac{2000}{161967}\right)^{3/5}
$$

from that existing application. Its unconditional conclusion is

$$
|\psi(u)-u|\le0.239u\,e^{-d\sqrt{\log u}}
\qquad(u\ge e^3).
\tag{P1}
$$

No new inspection or certification of its source computation is
claimed. In particular the prime powers are part of $\psi$.

Put $\psi_-(u)=\sum_{n<u}\Lambda(n)$. The endpoint difference
$\psi(u)-\psi_-(u)$ is at most $\log u$. Also $d<1$: use
$5/3<2$ and $2000/161967<1/64$ to get $d<5/16$.
For $v\ge3$, $v-\log v\ge\sqrt v$, hence
$\log u\le u e^{-d\sqrt{\log u}}$. Consequently

$$
|\psi_-(u)-u|<2u\,e^{-d\sqrt{\log u}}
\qquad(u\ge e^3).
\tag{P2}
$$

This includes the endpoint convention of the actual interval
$y\le n<2y$, including when $y$ or $2y$ is a prime power.

For $T>1$, $X$ with $y=\pi X/T\ge e^3$, write

$$
S_T(X)=\sum_{y\le n<2y}\frac{\Lambda(n)}n e^{2\pi iX/n},
\qquad
b_T=\int_T^{2T}\frac{e^{it}}t\,dt.
$$

Substituting $t=2\pi X/u$ gives
$\int_y^{2y}u^{-1}e^{2\pi iX/u}du=b_T$.
For $w_X(u)=u^{-1}e^{2\pi iX/u}$, Stieltjes integration with the
retained endpoints gives exactly

$$
\begin{aligned}
S_T(X)-b_T={}&w_X(2y)[\psi_-(2y)-2y]
             -w_X(y)[\psi_-(y)-y]\\
 &-\int_y^{2y}[\psi(u)-u]w_X'(u)\,du.
\end{aligned}
\tag{P3}
$$

The integral may use either endpoint version of $\psi$, since their
difference is supported at integers. As
$|w_X'(u)|\le u^{-2}+2\pi Xu^{-3}$, (P1)–(P2), with
$\delta_y=e^{-d\sqrt{\log y}}$, give

$$
|S_T(X)-b_T|
\le(4+2\log2+2T)\delta_y
<8T\delta_y.
\tag{P4}
$$

The factor $T$ records the moving phase. It has not been replaced by
a fixed-frequency constant or omitted after changing variables.
Ordinary integration by parts also gives $|b_T|\le2/T$.

### A signed cancellation and a controlled centered complement

Since $M_T(X)=-XS_T(X)$ on this large-scale branch, define the
centered expression on all $X\ge1$ by

$$
\widetilde M_T(X)=M_T(X)+Xb_T.
$$

Here the other two branches of $M_T$ remain their original formulas;
(P4) is used only where its threshold holds. Combining (P4) with
(C2) gives the independent complement estimate

$$
\boxed{
\int_R^\infty|\widetilde M_T(X)|\,|\mu_A|(dX)
<\frac{16T}{\log R}
       e^{-d\sqrt{\log(\pi R/T)}}
\quad\left(R\ge\max(A,e^3T/\pi),\ A\ge e^2\right).}
\tag{P5}
$$

The linear part is eliminated by the full signed moment, not by
discarding a part of the scale interval:

$$
\int_1^\infty M_T(X)\,\mu_A(dX)
=\int_1^\infty\widetilde M_T(X)\,\mu_A(dX)
 +b_T\int_0^1g_A(X)\,dX.
\tag{P6}
$$

Thus the small-scale term in (C8) changes to
$\int_0^1[D_T(X)+Xb_T]\,\mu_A(dX)$ when its main term is
replaced by the centered one. The actual zero remainder
$\mathcal E_T=D_T-M_T$ is unchanged. This retains all endpoint,
small-scale and conjugate contributions at the same cutoff.

### Cutoffs for the centered arithmetic contribution

With the same $T_j=2^{j-1}T_0$, any requested
$\varepsilon>0$ has explicit sufficient main-term cutoffs

$$
\begin{aligned}
V_j&=\max\left(3,
  d^{-2}\left[\max\left(0,
          \log\frac{16T_j2^j}{\varepsilon}\right)\right]^2\right),\\
Q_j&=\max\left(A,\frac{T_j}{\pi}e^{V_j}\right).
\end{aligned}
\tag{P7}
$$

Since $\log Q_j\ge2$, (P5) gives

$$
\sum_{j\ge1}\int_{Q_j}^\infty
|\widetilde M_{T_j}(X)|\,|\mu_A|(dX)<\varepsilon.
\tag{P8}
$$

For fixed $A,T_0,\varepsilon$, this choice has
$\log Q_j=O(j^2)$ as $j\to\infty$. It is a sufficient allowance
for the centered **arithmetic main** complement, not a necessary
cutoff or a replacement for (C6)'s zero-remainder cutoffs. It uses
the same cumulative error law for each prime interval and does not
combine independently favorable phases.

These estimates control another scale complement and make its
continuous cancellation explicit. They do not bound the signed
combination left in (C8): the small-scale zero sum, retained centered
main and actual zero remainder must still be compared together.
The growing-scale error cost is still uncontrolled. Bounding
$\sqrt A\log A\,I_\psi(A)$ by this argument requires the signed
comparison in (C8) at the selected integer.


## A finite scale band already costs a growing absolute-error allowance

The infinite-moment obstruction (S8) and complement estimates (C5)–(C8)
leave a different question: can a retained scale cutoff make the printed
Durkan–Hughes–Pearce-Crump error majorant small enough? For the constructed
transport, a finite band gives a quantitative obstruction even before
its large-scale complement is considered. This is a paper-level
application of (S2) and the already assessed Theorem 5, not a new source
audit, originality claim or Lean-verified result.

### Locate a positive band of the same signed kernel

Let $A\ge e^8$, $L=\log A$, and write $X=A\xi$ and $k=2\pi\xi$.
Rescale the two branches of $v_A'$ in (S2), without changing the
original cutoff. Then

$$
ALg_A(A\xi)=\frac2k\left[B(k)-LI_L(k)\right],
\qquad
B(k)=\int_1^\infty\frac{\sin(kt)}{t^2}\,dt,
\quad
I_L(k)=\int_0^1\frac{\sin(kt)}{t(L-\log t)^2}\,dt.
\tag{R1}
$$

For $0<k\le1/2$, the sine is nonnegative on $[1,\pi/k]$.
Its chord bound on $[1,\pi/(2k)]$, followed by an absolute bound
on the remaining tail, gives

$$
B(k)\ge\frac{2k}{\pi}\log\frac\pi{2k}-\frac k\pi
>\frac k4.
\tag{R2}
$$

Here $\log(\pi/(2k))\ge\log\pi>1$ and $\pi<4$.
Also $\sin(kt)\le kt$ on $0<t<1$, so
$LI_L(k)\le k/L\le k/8$. Thus (R1) gives the uniform, explicit
positive band

$$
\boxed{g_A(X)>\frac1{4A\log A}
\qquad\left(\frac A{8\pi}\le X\le\frac A{4\pi},\ A\ge e^8\right).}
\tag{R3}
$$

This does not claim positivity on all scales; (C4)'s complete signed
first moment is still zero. The band is contained in $[1,R]$ for
every $R\ge A$. From $d|\mu_A|(X)=|g_A(X)|dX/X$, (R3),
$\log2>1/2$ and $\pi<4$ imply

$$
\int_1^R|\mu_A|(dX)>\frac1{8A\log A},\qquad
\int_1^RX^{1+\delta}|\mu_A|(dX)
>\frac{(A/32)^\delta}{128\log A}\quad(\delta>0).
\tag{R4}
$$

Both lower bounds concern the transport's absolute weights, not an
actual prime or zero error. No critical-line assumption, zero count
or finite zero computation is used.

### Balance the two printed height costs at every height

Theorem 5, printed p.4, (2.1), includes the two error shapes

$$
\sqrt T(\log T)^2,
\qquad \frac{(\log T)^2}{\sqrt T}X^{1+1/\log T}
\qquad(T>1,\ X\ge1).
$$

Their uniform implied constants are not numerically certified here.
Define the **unit-coefficient majorant allowance**, after the original
Robin normalization, by

$$
\mathcal B_A(T,R)=\sqrt A\log A\,(\log T)^2
\int_1^R\left(\sqrt T+\frac{X^{1+1/\log T}}{\sqrt T}\right)
|\mu_A|(dX).
\tag{R5}
$$

For $h=\log T>0$ and $R\ge A\ge e^8$, (R4) gives

$$
\mathcal B_A(T,R)>
 h^2\left[\frac18\sqrt{T/A}
       +\frac1{128}\sqrt{A/T}(A/32)^{1/h}\right]
\ge\frac{h^2}{16}\exp\left(\frac{\log(A/32)}{2h}\right).
\tag{R6}
$$

For any $c>0$, the minimum of $h^2e^{c/(2h)}$ over $h>0$
is $e^2c^2/16$, attained at $h=c/4$. Consequently

$$
\boxed{\mathcal B_A(T,R)>
\frac{e^2}{256}\,[\log(A/32)]^2
\quad\text{for every }T>1,\ R\ge A\ge e^8.}
\tag{R7}
$$

This is a lower bound on the allowance produced by integrating these
two positive majorant shapes. It is not a lower bound on
$|\mathcal E_T|$, on its actual integral, or on a Robin violation.
The other two printed error shapes can only increase this particular
absolute allowance. If the two shapes receive any fixed positive
coefficients $c_1,c_2$, the same argument has (R7)'s right side
multiplied by $\sqrt{c_1c_2}$. No numerical value for those coefficients
or effective failure threshold is inferred from big-$O$ notation.

The core reserve $\mathcal E(\log A)$ in (G7) remains bounded as
$A\to\infty$. In contrast, (R7) grows quadratically in $\log A$
for every choice of height $T$, including a height depending on $A$.
Thus this direct absolute-majorant transfer on retained intervals
$[1,R]$ with $R\ge A$ cannot provide a uniform bounded Robin allowance
uniformly as the clock tends to infinity. No unbounded sequence of
selected sources is asserted. Increasing those cutoffs, or improving
only their omitted complements, does not remove the finite band.
An actual-remainder bound that improves on these shapes, integration
that controls the remainder's sign, or a different scale decomposition
could change this conclusion; none is excluded by (R7).

The result specifies a finite retained-scale obstruction to one
estimate method. It does not supply the required signed estimate at
the same selected integer, drop any zero multiplicity or infinite
height block, or settle RH. The centered arithmetic-main estimates
(P5)–(P8) remain valid independently; they do not alter the actual
zero remainder used in (R5).


## Fixed Gaussian probes leave a coefficient remainder at unbounded height

Moriya, *A Gaussian-Perron Prime-Side Defect and Local Profiles Near
Critical-Line Zeros of the Riemann Zeta Function*,
[arXiv:2607.04316v2](https://arxiv.org/abs/2607.04316v2), Theorem 3.3,
printed p.7, gives an exact smoothed prime-defect formula with crossed
zero, pole, trivial-zero and shifted-contour terms. Its zero coefficient,
at a fixed observation point $z$, is

$$
G_{X,\alpha,z}(s)
=\frac{X^{s-z}\exp\!\bigl(\alpha^2\log X\,(s-z)^2\bigr)}{s-z},
\qquad X>1,\quad\alpha>0.
$$

Only zeros in the source's crossed strip contribute to that zero term.
The conditional localization in Theorem 7.4 requires its stated damping,
pole and contour hypotheses and concerns a fixed simple critical-line
zero. For Theorem 7.6, [`riemannHypothesis`](../../D5/S3/Zeros/GRH.lean) supplies the global zero location. Those local conclusions are
not used below. The following paper-level application compares the
coefficient in Theorem 3.3 with the unchanged original $F_A$ in (M1),
without repeating the source's explicit-formula proof or asserting
originality or Lean verification.

### The original coefficient has a uniform algebraic lower bound

Fix $A\ge e^2$, put $L=\log A$, and define

$$
w(u)=\frac{1+\log u}{\log^2u},\qquad
h(u)=uw'(u)=-\frac{\log u+2}{\log^3u}.
$$

For $s=\sigma+it$ with $0<\sigma<1$, two integrations by parts in
(M1) give

$$
F_A(s)=\frac{w(A)A^{s-1}}{s(1-s)}
 +\frac{h(A)A^{s-1}+\int_A^\infty u^{s-1}h'(u)\,du}
        {s(1-s)^2}.
\tag{H1}
$$

The boundary terms at infinity vanish in this strip. Moreover
$h'(u)=2(\log u+3)/(u\log^4u)>0$ and $h(u)\to0$, so the numerator
of the remainder has modulus at most $2|h(A)|A^{\sigma-1}$.
Relative to the leading term its bound is

$$
\frac{2|h(A)|}{w(A)|1-s|}
=\frac{2(L+2)}{L(L+1)|1-s|}
\le\frac4{3|t|}.
$$

Thus, uniformly throughout the actual critical strip,

$$
\boxed{
|F_A(\sigma+it)|
\ge\frac{2w(A)A^{\sigma-1}}{3|s||1-s|}
\ge\frac{2w(A)}{3A(1+t^2)}
\qquad(A\ge e^2,\ |t|\ge4).}
\tag{H2}
$$

No real part has been replaced by $1/2$. This is a lower bound on an
individual complex coefficient's modulus, not on the signed zero sum
or on the Robin margin.

### Compare any finite family of fixed probes

For this same $A$, choose any finite nonempty family
$(X_j,\alpha_j,z_j,b_j)$, with $X_j>1$, $\alpha_j>0$ and arbitrary
complex coefficients $b_j$. The family may depend on $A$, but its
parameters are fixed as the zero height varies. Put

$$
a_j=\alpha_j^2\log X_j,\qquad
a_0=\min_j a_j>0,\qquad H=\max_j|\operatorname{Im}z_j|,
$$

$$
C_j=\max_{0\le\sigma\le1}
 X_j^{\sigma-\operatorname{Re}z_j}
 e^{a_j(\sigma-\operatorname{Re}z_j)^2},\qquad
C=\sum_j|b_j|C_j.
$$

Let $\eta_j(s)$ be the source's crossed-strip indicator; the same
argument permits any $|\eta_j(s)|\le1$. Define the zero coefficient
of the proposed finite reconstruction by

$$
Q(s)=\sum_j b_j\eta_j(s)G_{X_j,\alpha_j,z_j}(s).
$$

For $0<\sigma<1$ and $|t|\ge\max(4,2H)$, each denominator has
modulus at least $|t|/2$, and each Gaussian factor has its height part
at most $e^{-a_0t^2/4}$. Consequently

$$
\boxed{|Q(\sigma+it)|\le\frac{2C}{|t|}e^{-a_0t^2/4}.}
\tag{H3}
$$

The discrepancy even has an explicit height threshold. Since
$e^x\ge x^2/2$ for $x>0$, (H3) is at most
$64C/(a_0^2|t|^5)$. Set

$$
\Gamma=\max\!\left(4,2H,
 \left[\frac{384AC}{a_0^2w(A)}\right]^{1/3}\right).
$$

For $|t|\ge\Gamma$, this upper bound is at most
$w(A)/(3A(1+t^2))$. The triangle inequality and (H2) therefore give

$$
\boxed{
|F_A(\sigma+it)-Q(\sigma+it)|
\ge\frac{w(A)}{3A(1+t^2)}
\qquad(0<\sigma<1,\ |t|\ge\Gamma).}
\tag{H4}
$$

The classical zero-counting theorem supplies actual nontrivial zeros
at unbounded positive ordinates. Applying (H4) to those zeros shows
that this finite family cannot match $F_A(\rho)$ at every actual zero,
even with complex coefficients. Multiplicities remain unchanged:
multiplying a coefficient by its positive multiplicity cannot remove
the mismatch. Matching only on the actual zero set already fails in
this class; an all-strip identity is not required for the conclusion.

This restriction concerns exact coefficient reconstruction by finitely
many probes with positive fixed Gaussian parameters. It does not
exclude an identity for the aggregate signed sum, an inequality using
these probes, or an approximation with an independently paid remainder.
No conclusion is asserted here for infinite or height-dependent
reconstructions; unbounded center heights or $\inf_j a_j=0$ are not
covered by (H3). Pole, trivial-zero and shifted-contour terms from the
source still need their own treatment; they have not been discarded or
declared to satisfy the original Robin budget.

The calculation identifies a remainder that any such finite exact
replacement would otherwise omit. Controlling its signed sum, or
constructing a different reconstruction with a uniform remainder at
the same selected integer, remains necessary. Condition (G9), its full
infinite tail and the strict core remain unproved.

### The discrepancy also survives real conjugate pairing

The modulus restriction (H4) alone does not control a real part. The
existing [Ford–Zaharescu fixed-phase input](../Weil/fordzaharescu2005zerophases.md),
Corollary 2, supplies a way to select actual zero phases where the
real coefficient remains large. This is an application of that
published theorem and (H1)–(H3), not a new phase-distribution theorem,
source proof audit or Lean-verified result.

Keep the same fixed $A\ge e^2$, $L=\log A$ and finite fixed family
$Q$ above. For $s=\sigma+it$ with $0<\sigma<1$, put

$$
B_A(\sigma,t)=\frac{w(A)A^{\sigma-1}}{t^2}>0.
$$

Since
$s(1-s)=t^2+\sigma(1-\sigma)+it(1-2\sigma)$, with
$0<\sigma(1-\sigma)\le1/4$ and $|1-2\sigma|\le1$, comparison of
its reciprocal with $t^{-2}$ and the remainder estimate in (H1) give

$$
\begin{aligned}
\left|F_A(\sigma+it)-B_A(\sigma,t)e^{itL}\right|
&\le B_A(\sigma,t)
 \left(\frac7{3|t|}+\frac1{4t^2}\right)\\
&\le\frac13B_A(\sigma,t)\qquad(|t|\ge8).
\end{aligned}
\tag{H5}
$$

In particular $\operatorname{Re}F_A(s)\ge B_A/6$ when
$\cos(tL)\ge1/2$, and $\operatorname{Re}F_A(s)\le-B_A/6$ when
$\cos(tL)\le-1/2$. The actual real part $\sigma$ is still present
in $B_A$.

For an actual zero $\rho=\beta+i\gamma$ with $\gamma>0$, define the
real discrepancy of its conjugate pair by

$$
\Delta_A(\rho)=2\operatorname{Re}F_A(\rho)
 -\operatorname{Re}\!\left[Q(\rho)+Q(\overline\rho)\right].
$$

This definition allows arbitrary complex probe weights; $Q$ need not
commute with conjugation. The same estimate (H3) applies at both
ordinates. For

$$
\Gamma_{\mathrm R}=\max\!\left(8,2H,
 \left[\frac{768AC}{a_0^2w(A)}\right]^{1/3}\right),
$$

the elementary exponential bound used above gives

$$
\left|Q(\rho)+Q(\overline\rho)\right|
\le\frac{128C}{a_0^2\gamma^5}
\le\frac{w(A)}{6A\gamma^2}
\le\frac16B_A(\beta,\gamma)
\qquad(\gamma\ge\Gamma_{\mathrm R}).
$$

Consequently, at those actual heights,

$$
\boxed{
\begin{aligned}
\cos(\gamma L)\ge\tfrac12
&\ \Longrightarrow\quad
\Delta_A(\rho)\ge\tfrac16B_A(\beta,\gamma)
                 \ge\frac{w(A)}{6A\gamma^2},\\
\cos(\gamma L)\le-\tfrac12
&\ \Longrightarrow\quad
\Delta_A(\rho)\le-\tfrac16B_A(\beta,\gamma)
                 \le-\frac{w(A)}{6A\gamma^2}.
\end{aligned}}
\tag{H6}
$$

### Both signs occur on a positive proportion of actual zero pairs

Use the published theorem only with the **fixed** frequency
$\eta=L/(2\pi)>0$. Take the fixed $C^2(\mathbb T)$ minorants

$$
f_+(u)=8\bigl(\cos(2\pi u)-\tfrac12\bigr)_+^3,
\qquad f_-(u)=f_+(u-\tfrac12).
$$

Here $v_+=\max(v,0)$.
They lie in $[0,1]$ and have the same mean $c_0$. On
$|u|\le1/12$ modulo one, $\cos(2\pi u)\ge\sqrt3/2>3/4$, so
$f_+(u)\ge1/8$ and $c_0\ge1/48$.
Let $\mathcal N(T)$ count actual nontrivial zeros with
$0<\gamma\le T$, including every multiplicity. The fixed smooth-test
sum below ranges over distinct zeros, with $m_\rho$ supplying their
multiplicities. The expansion already supplied by Ford–Zaharescu, together with the
classical $\mathcal N(T)\sim T\log T/(2\pi)$, gives

$$
\frac1{\mathcal N(T)}
\sum_{0<\gamma_\rho\le T}m_\rho f_\pm(\eta\gamma_\rho)
\longrightarrow c_0.
$$

The source's correction is $O_A(T)$ and its error is $o_A(T)$,
so neither changes this normalized limit. No interval indicator is
substituted into its $C^2$ theorem.

Let $\mathcal C_+(T)$ count, with multiplicity, the zeros satisfying
$\Gamma_{\mathrm R}\le\gamma\le T$ and
$\Delta_A(\rho)\ge B_A(\beta,\gamma)/6$; define
$\mathcal C_-(T)$ using $\Delta_A(\rho)\le-B_A(\beta,\gamma)/6$.
The support of $f_\pm$ lies in the corresponding phase region of
(H6). Removing the finite head below $\Gamma_{\mathrm R}$ does not
change the normalized limit, hence

$$
\boxed{
\liminf_{T\to\infty}\frac{\mathcal C_\pm(T)}{\mathcal N(T)}
\ge c_0\ge\frac1{48}.}
\tag{H7}
$$

Conjugate zeros have the same positive multiplicity, so this also
prevents the fixed finite family from reproducing every real
conjugate-pair coefficient. The conclusion is asymptotic for each
fixed $A$ and probe family; it supplies no effective first qualifying
height and no uniform transition when $A$ or the family varies with
$T$.

The original zero contribution has the negative of these real pair
coefficients. Both signs of the discrepancy therefore remain in the
original bookkeeping. Counts of phases cannot replace its weights
$A^{\beta-1}/\gamma^2$ or control their joint signed sum. Neither
(H6) nor (H7) pays the full Robin remainder, rules out an aggregate
identity or a paid approximation, or changes the sufficient target
(G9) at the original selected integer. That bound remains unproved.

## A signed infinite-height allowance from the existing Landau formula

The existing [Gonek uniform Landau input](../Weil/gonek1985landau.md),
Theorem 1, printed pp.92–93, can be applied with the arithmetic variable
fixed at the original $A$. Integrating its actual-zero sum in **height**
retains a prime-power main term. This is different from the continuum
scale pairing in that note, where the point-supported main term has
zero ordinary integral. The following applies the already inspected
unconditional theorem and (H5); it is not a new Landau formula, source
proof audit, numerical zero computation, originality claim or Lean
certification.

The [existing real-part density allowance](../Analytic/polak2026finiterobinca.md#keeping-the-real-part-weights-in-the-complete-high-zero-tail),
(W1)–(W11), already pays a complete infinite-height tail on a finite
source-clock range and restricts the selected source to $A>10^{34}$.
Those results are reused. The application here instead estimates the
signed height suffix uniformly in both $A$ and a variable cut $T$.
Its implied constants are not numerically certified, and its moving
finite head remains unpaid.

### Preserve the arithmetic variable and the whole original coefficient

Let $A\ge e^2$, $L=\log A$, $T\ge8$, and
$\mathcal J(A)=\log(2A)\log\log(3A)$. Sums below range over distinct
actual nontrivial zeros, with $m_\rho$ supplying their multiplicities
exactly once. Define

$$
S_A(U)=\sum_{0<\gamma_\rho\le U}m_\rho A^\rho,
\qquad \rho=\beta+i\gamma_\rho.
$$

Gonek's uniform formula, with $x=A$ and height $U$, gives

$$
S_A(U)=-\frac{U}{2\pi}\Lambda(A)+E_A(U),
\qquad
|E_A(U)|\ll A[\mathcal J(A)+\log(2U)]+LU
\quad(U\ge8).
\tag{J1}
$$

The implied constant is absolute on the stated domain. To obtain this
weaker uniform remainder from the displayed source errors, use only

$$
L\min\!\left(U,\frac A{\langle A\rangle}\right)\le LU,
\qquad
\min\!\left(\frac{\log U}{L},U\log U\right)
\le\frac{\log U}{L}\le A\log(2U).
$$

No separation from prime powers is assumed. $\Lambda(A)$ remains the
source's nonnegative point-supported real-variable function, equal to
$\log p$ at $A=p^k$ and zero otherwise. It is not replaced by a prime
measure, and no assertion that $A$ avoids prime powers is needed.

Keep the complete original coefficient $F_A$ from (M1), and set

$$
\mathcal T_A(T)=\sum_{\gamma_\rho>T}m_\rho F_A(\rho).
$$

The more precise first inequality in (H5) retains the actual real part
and gives

$$
\left|F_A(\rho)-\frac{w(A)}A\frac{A^\rho}{\gamma_\rho^2}\right|
\ll\frac{w(A)A^{\beta-1}}{\gamma_\rho^3}
\le\frac{w(A)}{\gamma_\rho^3}.
$$

The classical zero count gives
$\sum_{\gamma>T}m_\rho\gamma^{-3}\ll\log(2T)/T^2$.
Thus, with uniform implied constants,

$$
\mathcal T_A(T)=\frac{w(A)}A
 \sum_{\gamma_\rho>T}\frac{m_\rho A^\rho}{\gamma_\rho^2}
 +O\!\left(\frac{w(A)\log(2T)}{T^2}\right).
\tag{J2}
$$

Both sums converge absolutely for each fixed $A$: use
$|A^\rho|\le A$ and the reciprocal-square zero count, together with
the preceding remainder. This step pays the coefficient approximation;
it does not replace $F_A$ by its leading term without a remainder.

### Integrate in zero height with the endpoint convention fixed

Stieltjes partial summation, with the inclusive head and exclusive
suffix specified above, gives

$$
\sum_{\gamma_\rho>T}\frac{m_\rho A^\rho}{\gamma_\rho^2}
=-\frac{S_A(T)}{T^2}
 +2\int_T^\infty\frac{S_A(u)}{u^3}\,du.
\tag{J3}
$$

The boundary term at infinity vanishes. If $T$ is a zero ordinate,
its full multiplicity stays in $S_A(T)$ and outside the suffix;
(J3) retains that convention. The linear main term in (J1)
contributes exactly $-\Lambda(A)/(2\pi T)$.

For the remainder use

$$
\int_T^\infty\frac{du}{u^3}=\frac1{2T^2},\qquad
\int_T^\infty\frac{\log(2u)}{u^3}\,du
=\frac{\log(2T)}{2T^2}+\frac1{4T^2},\qquad
\int_T^\infty\frac{du}{u^2}=\frac1T.
$$

Combining (J1)–(J3) therefore bounds the **entire** suffix:

$$
\boxed{
\mathcal T_A(T)
=-\frac{w(A)\Lambda(A)}{2\pi AT}
 +O\!\left(w(A)\left[
 \frac{\mathcal J(A)+\log(2T)}{T^2}+\frac{L}{AT}
 \right]\right),
\quad A\ge e^2,\ T\ge8.}
\tag{J4}
$$

This is an unconditional uniform application for actual complex zeros,
not a critical-line formula. No infinite height block, real part or
multiplicity has been omitted. Keeping $A$ fixed during the height
integration is compatible with the uniform estimate holding for all
$A,T$ in the stated domain.

### A moving cut makes this signed suffix allowance tend to zero

In the original explicit formula the high-zero contribution is
$-2\operatorname{Re}\mathcal T_A(T)$. Its normalized prime-power
main term is favorable. Equation (J4) gives an absolute constant $C_*>0$
such that

$$
\begin{aligned}
\sqrt A L\,[-2\operatorname{Re}\mathcal T_A(T)]
\ge{}&\frac{(1+1/L)\Lambda(A)}{\pi\sqrt A\,T}\\
&-C_*\left[
 \frac{\sqrt A[\mathcal J(A)+\log(2T)]}{T^2}
 +\frac{L+1}{\sqrt A\,T}\right].
\end{aligned}
\tag{J5}
$$

The nonnegative main term can be kept or discarded for this lower
bound; it must not be assigned an adverse sign. No numerical value
of $C_*$ or resulting effective source-clock threshold is asserted.

For the admissible moving cut $T=A^{1/4}L$, the adverse allowance in
(J5) is

$$
O\!\left(
 \frac{\mathcal J(A)+\log(2A^{1/4}L)}{L^2}
 +\frac{L+1}{A^{3/4}L}\right)
=O\!\left(\frac{\log L}{L}\right)\longrightarrow0.
\tag{J6}
$$

Thus the complete infinite-height suffix has an asymptotically vanishing
one-sided allowance at this moving cut. This gains height cancellation
over a direct reciprocal-square absolute sum, whose normalized generic
allowance is of order $\sqrt A\log(2T)/T$. It leaves the actual
finite signed head $0<\gamma\le A^{1/4}\log A$ in the original
formula, including all its real parts and multiplicities. That head
eventually exceeds the existing verified height and has not been
bounded uniformly here. The pole and trivial-zero terms are still
those in the original explicit formula.

For any prescribed positive allowance, (J6) gives an existential
large-$A$ threshold for this suffix alone. It supplies no certified
numerical threshold at the conditional source $A>10^{34}$, no new
finite-zero verification, and no assertion of an unbounded sequence
of selected sources. The original same-source condition (G9), with
its complete signed integral and strict core remains unproved.
The remaining obstacle includes the signed
moving finite head; the infinite suffix cannot simply be dropped.


## A continuous Gaussian approximation of the complete original zero response

The fixed-family comparison (H3)–(H7) leaves continuous scale mixtures
and paid approximations available. The following application uses the
same original coefficient (M1), the already assessed Gaussian coefficient
of Moriya's Theorem 3.3, and the classical Riemann–von Mangoldt count.
It supplies a uniform coefficient-error estimate, rather than repeating
any source proof or claiming an original analytic theorem or Lean
verification. No nontrivial zero is moved to the critical line.

Fix $A\ge e^2$, $L=\log A$ and $0<a\le1/16$. Retain
$w(X)=(1+\log X)/\log^2X$. At observation $z=0$ choose, separately
for each $X\ge A$,

$$
\alpha_X=\sqrt{a/\log X},\qquad
G_{X,\alpha_X,0}(s)=\frac{X^s e^{as^2}}s.
$$

The positive scale measure $w(X)X^{-2}dX$ gives the exact identity

$$
Q_{A,a}(s):=\int_A^\infty G_{X,\alpha_X,0}(s)
                      \frac{w(X)}{X^2}\,dX
=e^{as^2}F_A(s),\qquad 0<\operatorname{Re}s<1.
\tag{U1}
$$

For every such $s$, the scale integral is absolutely convergent. The
width parameter varies with $X$, while the Gaussian coefficient $a$
is fixed throughout the integral. This realizes the damped coefficient
exactly; it does not claim exact reconstruction of $F_A$ by a finite
family of fixed probes.

### A bound valid before taking the infinite scale endpoint

For $R\ge A$ put

$$
F_{A,R}(s)=\frac1s\int_A^R X^{s-2}w(X)\,dX.
$$

Since $w$ is positive and decreasing, one integration by parts gives,
for $\sigma=\operatorname{Re}s<1$ and $s\ne0$,

$$
|F_{A,R}(s)|\le
\frac{2w(A)A^{\sigma-1}}{|s||1-s|}.
\tag{U2}
$$

Indeed the two endpoint terms and the derivative integral are bounded
by $A^{\sigma-1}[w(A)+w(R)+\int_A^R|w'(X)|dX]$, which is
$2A^{\sigma-1}w(A)$. The bound is uniform in $R$. Passing to the
infinite endpoint gives the same bound for $F_A$. In particular, for
an actual zero $\rho=\beta+i\gamma$ with $\gamma\ge4$,

$$
|F_{A,R}(\rho)|,\ |F_A(\rho)|\le\frac{2w(A)}{\gamma^2}.
$$

This is the same reciprocal-square coefficient control used in the
existing [Fiori density application](../Analytic/fiori2026shortzerodensity.md),
now also applied to finite scale intervals. It will justify the
scale-endpoint passage below; it is not a new zero-density input.

### Pay the discrepancy over all actual zeros

With multiplicities $m_\rho$ retained, uniformly in $A$ and $a$,

$$
\boxed{
\sum_{\operatorname{Im}\rho>0}m_\rho
 |F_A(\rho)-Q_{A,a}(\rho)|
\ll w(A)\sqrt a\log(2/a).}
\tag{U3}
$$

To prove this, set $U=a^{-1/2}\ge4$. For $4\le\gamma\le U$,

$$
|e^{a\rho^2}-1|
=\left|a\rho^2\int_0^1e^{ta\rho^2}\,dt\right|
\le ae^a|\rho|^2\ll a\gamma^2,
$$

because $0<\beta<1$. The preceding coefficient bound and
$N(U)\ll U\log(2U)$ give a contribution
$O(w(A)aU\log(2U))$. For $\gamma>U$ use
$|e^{a\rho^2}-1|\le1+e^a$ and the classical consequence
$\sum_{\gamma>U}m_\rho/\gamma^2\ll\log(2U)/U$ of the same
zero count. Their sum has the size in (U3).

The finite multiset $0<\gamma<4$ is not omitted or assumed empty.
Directly from the defining integral,

$$
|F_A(\rho)|\le\frac{w(A)}{|\rho|(1-\beta)},
$$

so its discrepancy is at most
$ae^aw(A)\sum_{0<\gamma<4}m_\rho|\rho|/(1-\beta)=O(aw(A))$.
This fixed zeta-dependent constant is finite and independent of $A,a$;
it is absorbed into (U3). No finite-height verification is needed for
this step. All implied constants here are uniform but not numerically
certified.

Consequently the original conjugate-paired response has allowance

$$
\sqrt A L\left|2\operatorname{Re}
 \sum_{\gamma>0}m_\rho(F_A(\rho)-Q_{A,a}(\rho))\right|
\ll\sqrt{Aa}\log(2/a).
\tag{U4}
$$

The admissible choice

$$
a_A=\frac1{A(\log A)^4}
$$

makes (U4) $O(1/\log A)$ as $A\to\infty$. This estimate covers the
complete positive-ordinate multiset and infinite height tail, with
actual real parts and multiplicities unchanged. It pays unsmoothing
of the zero response, while giving no signed lower bound for that
response. Positivity of the scale measure in (U1) is not positivity
of a sum of complex zero coefficients.


## Transport to a centered Gaussian prime integral with the contour paid

The coefficient approximation (U1)–(U4) can be realized on the prime
side without discarding the pole, the shifted contour, or the original
trivial-zero correction. Use only Moriya,
[arXiv:2607.04316v2](https://arxiv.org/abs/2607.04316v2),
Proposition 2.2, equations (17)–(19), Theorem 3.3, equations (35)–(36),
and Lemma 3.1. This is an application of those assessed interfaces;
none of their explicit-formula proofs or RH-dependent localization
claims is reproved or used.

### Center the pole before the infinite scale integration

For $A\ge e^2$ and $0<a\le1/16$ define

$$
\Psi_a(X)=\sum_{n\ge1}\Lambda(n)\,
 \frac12\operatorname{erfc}\!\left(
 \frac{\log n-\log X}{2\sqrt a}\right).
\tag{V1}
$$

In the cited formula take observation $s=0$, right line $c=2$, left
line $-d=-1/2$, and $\alpha_X^2\log X=a$. The observation is not a
zero or the pole of $\zeta$. All nontrivial zeros and the pole at $1$
are crossed; no trivial zero is crossed. The left line avoids all
zeros and the pole. The source's prime term is $-\Psi_a(X)$, and
$\zeta'/\zeta(0)=\log(2\pi)$, so its exact formula reads

$$
\Psi_a(X)-e^aX
=-\sum_\rho m_\rho\frac{X^\rho e^{a\rho^2}}\rho
 -\log(2\pi)-R_a(X),
\tag{V2}
$$

where

$$
R_a(X)=\frac1{2\pi i}\int_{\operatorname{Re}z=-1/2}
 \frac{\zeta'}\zeta(z)\frac{X^z e^{az^2}}z\,dz.
$$

For each fixed $a>0$ this contour integral and the zero sum in (V2)
converge absolutely. Define the centered improper integral

$$
J_a(A)=\lim_{R\to\infty}\int_A^R
 [\Psi_a(X)-e^aX]\frac{w(X)}{X^2}\,dX.
\tag{V3}
$$

The prime and pole terms must be centered before taking this limit.
Their separate integrals diverge, since $w(X)/X\sim1/(X\log X)$
and $\Psi_a(X)\sim e^aX$. The latter asymptotic also follows from
(V2): its Gaussian zero series divided by $X$ tends to zero by
absolute domination, and the fixed-$a$ contour is $O_a(X^{-1/2})$.

For finite $R$, Gaussian decay allows exchange of the scale integral
and the zero sum. Its zero coefficients are
$e^{a\rho^2}F_{A,R}(\rho)$. The bound (U2) and the finite low-zero
bound dominate them independently of $R$ by a summable multiset.
Thus dominated convergence passes $R\to\infty$. This uses finite
scale intervals first; no absolute exchange over the infinite scale
range is assumed. The constant integrates exactly to
$\log(2\pi)/(A\log A)$.

For the contour, the scale exchange over $[A,\infty)$ is absolutely
convergent for each fixed $a>0$, using $X^{-5/2}w(X)$ on the scale
side and Gaussian decay on the vertical line. Therefore (V3) exists
and

$$
J_a(A)=-2\operatorname{Re}\sum_{\gamma>0}m_\rho Q_{A,a}(\rho)
 -\frac{\log(2\pi)}{A\log A}-C_a(A),
\tag{V4}
$$

$$
C_a(A)=\frac1{2\pi i}\int_{\operatorname{Re}z=-1/2}
 \frac{\zeta'}\zeta(z)e^{az^2}F_A(z)\,dz.
$$

Here $F_A$ is defined by the same integral (M1) at $\operatorname{Re}z<1$,
$z\ne0$. No new analytic continuation assumption is needed.

### Bound the contour after integrating the scale

The infinite-endpoint version of (U2) on $z=-1/2+it$ gives

$$
|F_A(-1/2+it)|\ll\frac{w(A)A^{-3/2}}{1+t^2}.
$$

This line has a fixed positive distance from every zero and the pole,
so the source's Lemma 3.1 gives
$|\zeta'/\zeta(-1/2+it)|\ll\log^2(3+|t|)$.
Moreover $|e^{az^2}|\le e^{a/4}$. Taking absolute values after the
scale integration, rather than before it, therefore gives

$$
\boxed{|C_a(A)|\ll w(A)A^{-3/2}}
\quad(A\ge e^2,\ 0<a\le1/16),
\tag{V5}
$$

since $\log^2(3+|t|)/(1+t^2)$ is integrable. The implied constant is
independent of the shrinking width $a$, but is not numerically certified.

The original signed formula already recorded above is

$$
I_\psi(A)=-2\operatorname{Re}\sum_{\gamma>0}m_\rho F_A(\rho)
 -\frac{\log(2\pi)}{A\log A}+T_{\rm triv}(A),
\qquad
T_{\rm triv}(A)=-\frac12\int_A^\infty
 \log(1-X^{-2})\frac{w(X)}{X^2}\,dX.
$$

In particular $0\le T_{\rm triv}(A)\ll w(A)A^{-3}$. Thus the pole
constant matches exactly, the Gaussian shifted contour is paid by
(V5), and the original trivial term is retained. Combining (U4)
and (V5) yields the full prime-side approximation

$$
\boxed{
\sqrt A\log A\,|I_\psi(A)-J_a(A)|
\ll\sqrt{Aa}\log(2/a)+A^{-1}.}
\tag{V6}
$$

For $a_A=1/[A(\log A)^4]$ this is
$O(1/\log A+1/A)\to0$. The bound alone does not assert convergence
at fixed $A$ as $a\to0$, because its $A^{-1}$ allowance remains.

### The estimate still needed at the selected Robin source

At the same conditional least integer $N>5040$ attaining the global
Robin-ratio maximum, retain $A=\log N$ and condition (G9). The
[existing density restriction](../Analytic/polak2026finiterobinca.md)
requires $A>10^{36}$ if a nontrivial zeta zero lies in the right half-strip and its cited inputs hold. An eventual
bound of the form

$$
\sqrt A\log A\,J_{a_A}(A)
\ge-\mathcal E(\log A)+\eta(A)
$$

would imply (G9) wherever $\eta(A)$ pays the discrepancy in (V6).
This is a sufficient condition, not an estimate established here.
its validity at this selected source remains unproved. Without a
numerical constant in (V6), no explicit margin or new source threshold
is certified. Neither positive prime weights nor positive scale
weights give a lower bound after subtracting the pole main term.

The application closes the full-coefficient approximation and its
prime-side contour transport, not the signed Robin estimate. It does
not discard an infinite zero tail, use RH-dependent localization,
replace real parts by $1/2$, or turn the selected global maximizer into
the least counterexample. All conclusions are
paper-level applications without Lean certification.


## A signed heat-weight application permits a broader Gaussian window

The absolute all-zero discrepancy (U3) pays a narrow Gaussian window.
The uniform actual-zero phase sum (J1) also controls a signed
heat-weight discrepancy. The following application combines those
already assessed inputs, (H5)'s paid coefficient approximation and
the classical zero count. It does not repeat Landau's formula or
claim an original phase theorem or Lean verification.

Keep $A\ge e^2$, $L=\log A$, $0<a\le1/16$, and
$\mathcal J(A)=\log(2A)\log\log(3A)$. All sums run over distinct
actual zeros $\rho=\beta+i\gamma$ with $\gamma>0$, with each
multiplicity $m_\rho$ included once. Define

$$
b_a(u)=\frac{1-e^{-au^2}}{u^2}=\int_0^a e^{-vu^2}\,dv\quad(u>0),
\qquad b_a(0)=a.
$$

This is a nonnegative decreasing real function. Its total variation
and first weighted variation are

$$
\int_0^\infty(-b_a'(u))\,du=a,\qquad
\int_0^\infty u(-b_a'(u))\,du
=\int_0^\infty b_a(u)\,du=\sqrt{\pi a}.
\tag{W1}
$$

For the final equality, integrate
$(1-e^{-au^2})/u^2$ by parts and use the classical Gaussian integral.
Boundary terms vanish both at zero and at infinity. With
$U=a^{-1/2}\ge4$, the bounds $b_a(u)\le\min(a,u^{-2})$ also give

$$
\begin{aligned}
\int_0^\infty\log(2+u)(-b_a'(u))\,du
&=a\log2+\int_0^\infty\frac{b_a(u)}{2+u}\,du\\
&\le a\log(2+U)+a/2\ll a\log(2/a).
\end{aligned}
\tag{W2}
$$

### Apply the existing Landau sum to this variation measure

Use exactly the sum $S_A(u)=\sum_{0<\gamma\le u}m_\rho A^\rho$
from (J1). Its remainder
$E_A(u)=S_A(u)+u\Lambda(A)/(2\pi)$ has the bound

$$
|E_A(u)|\ll A[\mathcal J(A)+\log(2+u)]+Lu
\qquad(u\ge0).
$$

For $u\ge8$ this is (J1). For $0\le u<8$ the same weaker envelope
follows from the fixed finite zero count, $|A^\rho|\le A$ and
$0\le\Lambda(A)\le L$; no low zero is assumed absent or verified.
The implied constant remains independent of $A,u$.

Stieltjes partial summation over the entire positive-ordinate multiset
now yields

$$
\begin{aligned}
\sum_{\gamma>0}m_\rho A^\rho b_a(\gamma)
&=-\int_0^\infty S_A(u)b_a'(u)\,du\\
&=-\frac{\Lambda(A)\sqrt a}{2\sqrt\pi}
 +O\!\left(Aa[\mathcal J(A)+\log(2/a)]+L\sqrt a\right).
\end{aligned}
\tag{W3}
$$

At zero $S_A(0)=0$; at infinity the boundary term vanishes by (J1)
and $b_a(u)\le u^{-2}$. The series is absolutely convergent for
fixed $A$, by $|A^\rho|\le A$ and the reciprocal-square zero count.
Equations (W1)–(W2) pay the remainder integral. This applies the
existing uniform formula to a new weight; it is not a reproof of
that formula. $\Lambda(A)$ retains its point-supported real-variable
meaning, and no nonzero main term is assumed at a selected source.

### Pay the coefficient and the actual-real-part phase changes

The first inequality in (H5) gives, uniformly for $\gamma\ge8$,

$$
F_A(\rho)=\frac{w(A)}A\frac{A^\rho}{\gamma^2}
 +O\!\left(\frac{w(A)A^{\beta-1}}{\gamma^3}\right).
$$

After multiplication by $1-e^{-a\gamma^2}$, the total error is
$O(w(A)a\log^2(2/a))$. Indeed, the classical count gives

$$
\sum_{\gamma\ge8}m_\rho
 \frac{\min(a\gamma^2,1)}{\gamma^3}
\ll a\log^2(2/a),
$$

by splitting at $U$ and using the existing reciprocal-cube tail
estimate. The finite multiset $0<\gamma<8$ contributes $O(aw(A))$
to this comparison, using the pointwise finite-zero bound in (U3).
Its fixed constants are independent of $A,a$; it is retained even
when $U<8$.

The Gaussian in (U1) contains the actual square $\rho^2$, not just
$-\gamma^2$. The additional phase change is explicitly bounded by

$$
|e^{a\rho^2}-e^{-a\gamma^2}|
\le ae^a(1+2\gamma)e^{-a\gamma^2},
$$

since $0<\beta<1$. Applying (U2) and the same zero count gives

$$
\sum_{\gamma>0}m_\rho|F_A(\rho)|
 |e^{a\rho^2}-e^{-a\gamma^2}|
\ll w(A)a\log^2(2/a).
\tag{W4}
$$

For large ordinates split at $U$: below it
$\sum m_\rho/\gamma\ll\log^2(2U)$; above it Gaussian decay and
the same count give $O(\log(2U))$ for the weighted reciprocal-first
sum. The finite low multiset again costs $O(aw(A))$. These are
absolute error estimates for the changes, not critical-line
replacements of the zeros themselves.

Consequently the full signed coefficient discrepancy obeys

$$
\boxed{\begin{aligned}
D_{A,a}&:=\sum_{\gamma>0}m_\rho F_A(\rho)(1-e^{a\rho^2})\\
&=-\frac{w(A)\Lambda(A)\sqrt a}{2\sqrt\pi A}
 +O\!\left(w(A)\left[
 a\bigl(\mathcal J(A)+\log^2(2/a)\bigr)
 +\frac{L\sqrt a}{A}\right]\right).
\end{aligned}}
\tag{W5}
$$

This is a uniform estimate for a complex signed sum. The actual real
parts, multiplicities, finite low zeros and infinite height tail have
not been discarded. Its cancellation comes from (J1), while (W4)
pays the mismatch between real-ordinate damping and the actual
Gaussian coefficient. No numerical value for the implied constants
is asserted.


## The broader window retains a vanishing full Robin transport allowance

Use the exact centered prime integral $J_a(A)$ in (V3), the matching
pole constant in (V4), the uniform contour bound (V5), and the original
trivial-zero correction already retained there. Subtracting their
exact formulas gives

$$
I_\psi(A)-J_a(A)=-2\operatorname{Re}D_{A,a}
 +T_{\rm triv}(A)+C_a(A).
$$

Therefore (W5) supplies the complete normalized transport estimate

$$
\boxed{\begin{aligned}
\sqrt A L\,[I_\psi(A)-J_a(A)]
={}&\frac{(1+1/L)\Lambda(A)\sqrt a}{\sqrt\pi\sqrt A}\\
&+O\!\left(
 \sqrt A\,a\bigl[\mathcal J(A)+\log^2(2/a)\bigr]
 +\frac{L\sqrt a}{\sqrt A}+\frac1A\right).
\end{aligned}}
\tag{Y1}
$$

The nonnegative displayed main term is favorable for a lower bound
on $I_\psi$ in terms of $J_a$. No positive main term is presumed at
the selected integer, and no effective value for the error constant
is certified. The pole, contour and trivial-zero contributions are
those of the full exact formulas, with no further truncation.

### A larger admissible Gaussian width

For $A\ge e^2$ choose

$$
a_A^\sharp=\frac1{\sqrt A(\log A)^3}\le\frac1{16}.
$$

Then $\log(2/a_A^\sharp)=L/2+3\log L+\log2=O(L)$ and
$\mathcal J(A)=O(L\log L)$, so the adverse allowance in (Y1) is

$$
O\!\left(\frac1L+\frac{\log L}{L^2}
 +\frac1{A^{3/4}\sqrt L}+\frac1A\right)=O(1/L).
\tag{Y2}
$$

The displayed main term is also $O(A^{-3/4}/\sqrt L)$, because
$\Lambda(A)\le L$. Thus the full normalized absolute discrepancy
is $O(1/\log A)$ at this larger width as well.

Compared with $a_A=1/[A(\log A)^4]$ in (V6),
$a_A^\sharp/a_A=\sqrt A\log A\to\infty$. The reciprocal Gaussian
height scale changes from $\sqrt A(\log A)^2$ to
$A^{1/4}(\log A)^{3/2}$. This specifies damping of the full response,
not a cutoff that permits any zero to be omitted.

At the larger width, the earlier generic absolute allowance
$\sqrt{Aa}\log(2/a)$ grows like $A^{1/4}/\sqrt{\log A}$.
Equation (Y1) instead uses the existing signed Landau cancellation
and the paid actual-real-part phase error to obtain (Y2). This compares
the two guaranteed allowances; it does not claim the earlier bound
is attained by the actual discrepancy.

### The unchanged selected-source obligation

At the same conditional least integer $N>5040$ attaining the global
Robin-ratio maximum, set $A=\log N$ and retain the existing condition
(G9), its complete infinite integral and strict core. The existing
restriction $A>10^{36}$ under the right-half-strip zero condition and the cited inputs remains
unchanged. A lower bound

$$
\sqrt A\log A\,J_{a_A^\sharp}(A)
\ge-\mathcal E(\log A)+\eta(A)
$$

would suffice wherever $\eta(A)$ pays the adverse allowance in (Y1).
Such a signed lower bound is not proved here. The new estimate allows
a broader Gaussian window with a vanishing transport cost; it does
not certify that cost numerically at $A>10^{36}$, control the remaining
signed response, verify a new zero height, or turn the selected global
maximizer into the least counterexample. All inputs are reused
paper-level interfaces without Lean certification.

## Related research notes

- <a name="a-smaller-moving-cut-from-joint-density-and-zero-free-support"></a>[A smaller moving cut from joint density and zero-free support](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-smaller-moving-cut-from-joint-density-and-zero-free-support)
  - <a name="pay-coefficient-error-below-the-whole-response-cut"></a>[Pay coefficient error below the whole-response cut](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#pay-coefficient-error-below-the-whole-response-cut)
  - <a name="the-same-layer-estimate-with-a-reciprocal-cube"></a>[The same layer estimate with a reciprocal cube](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#the-same-layer-estimate-with-a-reciprocal-cube)
  - <a name="retain-the-exact-lower-head-and-the-oscillatory-middle"></a>[Retain the exact lower head and the oscillatory middle](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#retain-the-exact-lower-head-and-the-oscillatory-middle)
  - <a name="localized-complex-mellin-transport-of-the-moving-middle"></a>[Localized complex Mellin transport of the moving middle](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#localized-complex-mellin-transport-of-the-moving-middle)
  - <a name="localize-the-kernel-and-pay-the-compensating-weight"></a>[Localize the kernel and pay the compensating weight](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#localize-the-kernel-and-pay-the-compensating-weight)
  - <a name="absolute-inversion-on-the-actual-complex-zeros"></a>[Absolute inversion on the actual complex zeros](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#absolute-inversion-on-the-actual-complex-zeros)
  - <a name="pay-the-entire-frequency-tail-within-a-fixed-source-range"></a>[Pay the entire frequency tail within a fixed source range](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#pay-the-entire-frequency-tail-within-a-fixed-source-range)
  - <a name="height-weights-endpoint-atoms-and-the-remaining-source-error"></a>[Height weights, endpoint atoms and the remaining source error](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#height-weights-endpoint-atoms-and-the-remaining-source-error)
  - <a name="restore-the-complete-original-response"></a>[Restore the complete original response](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#restore-the-complete-original-response)
  - <a name="a-norm-floor-for-the-local-gss-absolute-endpoint-allowance"></a>[A norm floor for the local GSS absolute endpoint allowance](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-norm-floor-for-the-local-gss-absolute-endpoint-allowance)
  - <a name="the-actual-transform-has-an-in-range-weighted-norm-floor"></a>[The actual transform has an in-range weighted norm floor](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#the-actual-transform-has-an-in-range-weighted-norm-floor)
  - <a name="the-defined-endpoint-budget-cannot-tend-to-zero"></a>[The defined endpoint budget cannot tend to zero](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#the-defined-endpoint-budget-cannot-tend-to-zero)
  - <a name="a-shrinking-strip-improvement-alone-leaves-the-first-band-allowance-large"></a>[A shrinking strip improvement alone leaves the first-band allowance large](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-shrinking-strip-improvement-alone-leaves-the-first-band-allowance-large)
  - <a name="actual-zero-jumps-obstruct-a-uniform-inverse-height-prefactor"></a>[Actual zero jumps obstruct a uniform inverse-height prefactor](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#actual-zero-jumps-obstruct-a-uniform-inverse-height-prefactor)
  - <a name="scope-of-the-gaussian-single-zero-sum-formula"></a>[Scope of the Gaussian single-zero-sum formula](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#scope-of-the-gaussian-single-zero-sum-formula)
  - <a name="a-real-parameter-heat-integral-transports-the-rational-high-response"></a>[A real-parameter heat integral transports the rational high response](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-real-parameter-heat-integral-transports-the-rational-high-response)
  - <a name="the-heat-prime-response-has-a-paid-finite-arithmetic-window"></a>[The heat prime response has a paid finite arithmetic window](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#the-heat-prime-response-has-a-paid-finite-arithmetic-window)
  - <a name="whole-multiplicative-sums-do-not-control-prescribed-prime-blocks"></a>[Whole multiplicative sums do not control prescribed prime blocks](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#whole-multiplicative-sums-do-not-control-prescribed-prime-blocks)
  - <a name="the-same-source-price-minimum-gives-a-nonnegative-heat-cost"></a>[The same-source price minimum gives a nonnegative heat cost](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#the-same-source-price-minimum-gives-a-nonnegative-heat-cost)
  - <a name="a-positive-kernel-row-with-the-correct-atom"></a>[A positive kernel row with the correct atom](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-positive-kernel-row-with-the-correct-atom)
  - <a name="the-arithmetic-correction-vanishes-at-the-paid-heat-scale"></a>[The arithmetic correction vanishes at the paid heat scale](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#the-arithmetic-correction-vanishes-at-the-paid-heat-scale)
  - <a name="exact-direction-and-the-remaining-upper-requirement"></a>[Exact direction and the remaining upper requirement](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#exact-direction-and-the-remaining-upper-requirement)
  - <a name="an-unconditional-primary-source-already-contains-the-full-response-coefficient"></a>[An unconditional primary source already contains the full response coefficient](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#an-unconditional-primary-source-already-contains-the-full-response-coefficient)
  - <a name="quantitative-tauberian-hypotheses-for-the-complete-response"></a>[Quantitative Tauberian hypotheses for the complete response](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#quantitative-tauberian-hypotheses-for-the-complete-response)
  - <a name="a-bounded-shape-gamma-mixture-retains-an-original-coefficient-remainder"></a>[A bounded-shape Gamma mixture retains an original coefficient remainder](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-bounded-shape-gamma-mixture-retains-an-original-coefficient-remainder)
  - <a name="uniform-control-of-the-combined-gamma-remainder"></a>[Uniform control of the combined Gamma remainder](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#uniform-control-of-the-combined-gamma-remainder)
  - <a name="convergence-and-the-dilation-representation"></a>[Convergence and the dilation representation](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#convergence-and-the-dilation-representation)
  - <a name="a-bound-valid-on-both-sides-of-the-unit-cutoff"></a>[A bound valid on both sides of the unit cutoff](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-bound-valid-on-both-sides-of-the-unit-cutoff)
  - <a name="a-directed-prime-weight-comparison-for-the-complete-gamma-response"></a>[A directed prime-weight comparison for the complete Gamma response](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-directed-prime-weight-comparison-for-the-complete-gamma-response)
  - <a name="a-global-tangent-majorant-on-the-infinite-prime-tail"></a>[A global tangent majorant on the infinite prime tail](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-global-tangent-majorant-on-the-infinite-prime-tail)
  - <a name="centering-and-absolute-convergence-of-the-full-prime-difference"></a>[Centering and absolute convergence of the full prime difference](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#centering-and-absolute-convergence-of-the-full-prime-difference)
  - <a name="pay-the-remainder-and-retain-the-original-signed-target"></a>[Pay the remainder and retain the original signed target](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#pay-the-remainder-and-retain-the-original-signed-target)
  - <a name="an-explicit-one-sided-bound-for-the-combined-gamma-remainder"></a>[An explicit one-sided bound for the combined Gamma remainder](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#an-explicit-one-sided-bound-for-the-combined-gamma-remainder)
  - <a name="a-larger-finite-clock-from-the-verified-height-gamma-response"></a>[A larger finite clock from the verified-height Gamma response](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-larger-finite-clock-from-the-verified-height-gamma-response)
  - <a name="uniform-damping-with-the-actual-real-parts-retained"></a>[Uniform damping with the actual real parts retained](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#uniform-damping-with-the-actual-real-parts-retained)
  - <a name="pay-the-constants-at-the-same-selected-source"></a>[Pay the constants at the same selected source](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#pay-the-constants-at-the-same-selected-source)
  - <a name="a-one-sided-entire-envelope-retaining-the-original-cutoff"></a>[A one-sided entire envelope retaining the original cutoff](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-one-sided-entire-envelope-retaining-the-original-cutoff)
  - <a name="a-finite-centered-prime-comparison"></a>[A finite centered prime comparison](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#a-finite-centered-prime-comparison)

- <a name="joint-short-interval-cancellation-in-the-gamma-comparison"></a>[Joint short-interval cancellation in the Gamma comparison](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#joint-short-interval-cancellation-in-the-gamma-comparison)
  - <a name="the-local-prime-input-and-its-uniform-range"></a>[The local prime input and its uniform range](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#the-local-prime-input-and-its-uniform-range)
  - <a name="remove-only-the-exactly-centered-linear-dilation"></a>[Remove only the exactly centered linear dilation](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#remove-only-the-exactly-centered-linear-dilation)
  - <a name="pay-the-shrinking-cutoff-interval-including-its-atoms"></a>[Pay the shrinking cutoff interval, including its atoms](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-the-shrinking-cutoff-interval-including-its-atoms)
  - <a name="a-smaller-shape-family-with-vanishing-full-comparison-error"></a>[A smaller shape family with vanishing full comparison error](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#a-smaller-shape-family-with-vanishing-full-comparison-error)
  - <a name="reusing-the-coefficient-remainder-on-a-larger-finite-clock"></a>[Reusing the coefficient remainder on a larger finite clock](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#reusing-the-coefficient-remainder-on-a-larger-finite-clock)
  - <a name="use-the-full-coefficient-remainder-separately-on-the-two-height-ranges"></a>[Use the full coefficient remainder separately on the two height ranges](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#use-the-full-coefficient-remainder-separately-on-the-two-height-ranges)
  - <a name="pay-the-complete-response-on-the-added-interval"></a>[Pay the complete response on the added interval](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-the-complete-response-on-the-added-interval)
  - <a name="an-effective-directed-gamma-comparison-retaining-the-cutoff-sign"></a>[An effective directed Gamma comparison retaining the cutoff sign](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#an-effective-directed-gamma-comparison-retaining-the-cutoff-sign)
  - <a name="pay-the-regular-part-using-only-the-global-error"></a>[Pay the regular part using only the global error](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-the-regular-part-using-only-the-global-error)
  - <a name="retain-the-negative-local-residual-including-the-endpoint-atoms"></a>[Retain the negative local residual, including the endpoint atoms](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#retain-the-negative-local-residual-including-the-endpoint-atoms)
  - <a name="pay-all-gamma-scales-outside-the-narrow-interval"></a>[Pay all Gamma scales outside the narrow interval](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-all-gamma-scales-outside-the-narrow-interval)
  - <a name="preserve-the-complete-original-zero-response"></a>[Preserve the complete original zero response](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#preserve-the-complete-original-zero-response)
  - <a name="a-further-finite-clock-from-the-effective-cutoff-sign-payment"></a>[A further finite clock from the effective cutoff-sign payment](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#a-further-finite-clock-from-the-effective-cutoff-sign-payment)
  - <a name="pay-the-actual-global-arithmetic-error"></a>[Pay the actual global arithmetic error](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-the-actual-global-arithmetic-error)
  - <a name="pay-every-original-zero-above-the-verified-height"></a>[Pay every original zero above the verified height](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-every-original-zero-above-the-verified-height)
  - <a name="absolute-full-weight-cost-at-a-fixed-negative-heat-time"></a>[Absolute full-weight cost at a fixed negative heat time](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#absolute-full-weight-cost-at-a-fixed-negative-heat-time)
  - <a name="continue-the-complete-coefficient-keeping-its-cancellation"></a>[Continue the complete coefficient, keeping its cancellation](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#continue-the-complete-coefficient-keeping-its-cancellation)
  - <a name="obtain-enough-distinct-actual-zeros-from-the-sources-shifts"></a>[Obtain enough distinct actual zeros from the source's shifts](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#obtain-enough-distinct-actual-zeros-from-the-sources-shifts)
  - <a name="a-necessary-absolute-budget-condition-including-equality"></a>[A necessary absolute-budget condition, including equality](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#a-necessary-absolute-budget-condition-including-equality)
  - <a name="the-subcritical-full-spectrum-absolute-boundary"></a>[The subcritical full-spectrum absolute boundary](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#the-subcritical-full-spectrum-absolute-boundary)
  - <a name="a-uniform-comparison-on-the-entire-right-half-plane"></a>[A uniform comparison on the entire right half-plane](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#a-uniform-comparison-on-the-entire-right-half-plane)
  - <a name="every-sufficiently-high-zero-lies-in-a-logarithmic-region"></a>[Every sufficiently high zero lies in a logarithmic region](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#every-sufficiently-high-zero-lies-in-a-logarithmic-region)
  - <a name="count-the-whole-spectrum-and-use-the-complete-original-coefficient"></a>[Count the whole spectrum and use the complete original coefficient](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#count-the-whole-spectrum-and-use-the-complete-original-coefficient)
  - <a name="a-joint-small-negative-time-comparison-of-the-complete-signed-trace"></a>[A joint small-negative-time comparison of the complete signed trace](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#a-joint-small-negative-time-comparison-of-the-complete-signed-trace)
  - <a name="center-the-small-time-error-before-taking-a-logarithmic-derivative"></a>[Center the small-time error before taking a logarithmic derivative](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#center-the-small-time-error-before-taking-a-logarithmic-derivative)
  - <a name="transport-the-complete-coefficient-on-these-curves"></a>[Transport the complete coefficient on these curves](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#transport-the-complete-coefficient-on-these-curves)
  - <a name="the-whole-trace-has-an-exact-contour-cut-and-pole-balance"></a>[The whole trace has an exact contour, cut and pole balance](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#the-whole-trace-has-an-exact-contour-cut-and-pole-balance)
  - <a name="pay-the-signed-trace-difference-on-the-same-arithmetic-clock"></a>[Pay the signed trace difference on the same arithmetic clock](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-the-signed-trace-difference-on-the-same-arithmetic-clock)
  - <a name="project-supplement-a-uniform-selected-source-interval-through-403e46"></a>[Project supplement: a uniform selected-source interval through 4.03e46](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#project-supplement-a-uniform-selected-source-interval-through-403e46)
  - <a name="keep-the-selected-integer-exact-clock-and-source-premises"></a>[Keep the selected integer, exact clock and source premises](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#keep-the-selected-integer-exact-clock-and-source-premises)
  - <a name="uniform-arithmetic-and-gamma-enclosures"></a>[Uniform arithmetic and Gamma enclosures](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#uniform-arithmetic-and-gamma-enclosures)
  - <a name="transcendental-enclosures-and-the-strict-core"></a>[Transcendental enclosures and the strict core](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#transcendental-enclosures-and-the-strict-core)
  - <a name="contradiction-and-remaining-boundary"></a>[Contradiction and remaining boundary](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#contradiction-and-remaining-boundary)
  - <a name="project-application-every-integer-on-the-same-finite-clock-interval"></a>[Project application: every integer on the same finite clock interval](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#project-application-every-integer-on-the-same-finite-clock-interval)
  - <a name="the-signed-estimate-does-not-require-source-selection"></a>[The signed estimate does not require source selection](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#the-signed-estimate-does-not-require-source-selection)
  - <a name="the-effective-actual-reserve-pays-this-same-clock"></a>[The effective actual reserve pays this same clock](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#the-effective-actual-reserve-pays-this-same-clock)
  - <a name="retain-the-defect-for-every-integer"></a>[Retain the defect for every integer](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#retain-the-defect-for-every-integer)
  - <a name="project-application-a-seven-eighths-ceiling-lowers-the-actual-sample-cut"></a>[Project application: a seven-eighths ceiling lowers the actual-sample cut](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#project-application-a-seven-eighths-ceiling-lowers-the-actual-sample-cut)
  - <a name="every-event-retains-its-own-clock-and-complete-response"></a>[Every event retains its own clock and complete response](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#every-event-retains-its-own-clock-and-complete-response)
  - <a name="consume-the-existing-density-layer-at-its-new-endpoint"></a>[Consume the existing density layer at its new endpoint](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#consume-the-existing-density-layer-at-its-new-endpoint)
  - <a name="the-full-sample-remainder-pays-the-detector-scale"></a>[The full sample remainder pays the detector scale](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#the-full-sample-remainder-pays-the-detector-scale)
  - <a name="project-application-the-same-actual-reserve-extends-the-clock-to-423"></a>[Project application: the same actual reserve extends the clock to 4.23](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#project-application-the-same-actual-reserve-extends-the-clock-to-423)
  - <a name="evaluate-the-global-formulas-at-the-larger-endpoint"></a>[Evaluate the global formulas at the larger endpoint](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#evaluate-the-global-formulas-at-the-larger-endpoint)
  - <a name="pay-the-same-integer-with-its-actual-reserve-and-defect"></a>[Pay the same integer with its actual reserve and defect](../Estimation/nicolas2025comparisonjointshortintervalcancellation.md#pay-the-same-integer-with-its-actual-reserve-and-defect)

- <a name="project-application-bounded-log-uniform-smoothing-reaches-72"></a>[Project application: bounded log-uniform smoothing reaches 7.2](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#project-application-bounded-log-uniform-smoothing-reaches-72)
  - <a name="1-exact-theorem-and-premises"></a>[1. Exact theorem and premises](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#1-exact-theorem-and-premises)
  - <a name="2-construct-the-entire-positive-law-and-compute-exact-moments"></a>[2. Construct the entire positive law and compute exact moments](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#2-construct-the-entire-positive-law-and-compute-exact-moments)
  - <a name="3-all-frequency-sine-bound-and-actual-complex-normalization"></a>[3. All-frequency sine bound and actual complex normalization](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#3-all-frequency-sine-bound-and-actual-complex-normalization)
  - <a name="4-consume-the-original-complete-coefficient-and-deterministic-dilations"></a>[4. Consume the original complete coefficient and deterministic dilations](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#4-consume-the-original-complete-coefficient-and-deterministic-dilations)
  - <a name="5-derive-law-centered-transport-preserving-all-atoms"></a>[5. Derive law-centered transport, preserving all atoms](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#5-derive-law-centered-transport-preserving-all-atoms)
  - <a name="6-pay-the-entire-actual-zero-spectrum-and-full-remainder"></a>[6. Pay the entire actual zero spectrum and full remainder](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#6-pay-the-entire-actual-zero-spectrum-and-full-remainder)
  - <a name="7-uniform-rational-budget-for-every-real-clock"></a>[7. Uniform rational budget for every real clock](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#7-uniform-rational-budget-for-every-real-clock)
  - <a name="8-reuse-the-same-effective-unrestricted-reserve"></a>[8. Reuse the same effective unrestricted reserve](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#8-reuse-the-same-effective-unrestricted-reserve)
  - <a name="9-keep-each-integers-actual-defect"></a>[9. Keep each integer's actual defect](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#9-keep-each-integers-actual-defect)
  - <a name="10-same-least-global-maximizer-corollary-and-remaining-boundaries"></a>[10. Same least global maximizer corollary and remaining boundaries](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#10-same-least-global-maximizer-corollary-and-remaining-boundaries)
  - <a name="11-library-reuse-and-actual-missing-formal-content"></a>[11. Library reuse and actual missing formal content](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#11-library-reuse-and-actual-missing-formal-content)
  - <a name="project-application-complete-event-cells-sample-the-own-size-clock"></a>[Project application: complete event cells sample the own-size clock](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#project-application-complete-event-cells-sample-the-own-size-clock)
  - <a name="use-every-activation-layer-in-the-size-partition"></a>[Use every activation layer in the size partition](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#use-every-activation-layer-in-the-size-partition)
  - <a name="the-complete-moving-coefficient-pays-the-mesh-error"></a>[The complete moving coefficient pays the mesh error](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#the-complete-moving-coefficient-pays-the-mesh-error)
  - <a name="the-original-fixed-exponent-consumer-and-its-remaining-signed-input"></a>[The original fixed-exponent consumer and its remaining signed input](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#the-original-fixed-exponent-consumer-and-its-remaining-signed-input)
  - <a name="project-application-actual-monotone-layers-at-a-shorter-successor"></a>[Project application: actual monotone layers at a shorter successor](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#project-application-actual-monotone-layers-at-a-shorter-successor)
  - <a name="same-actual-state-finite-support-and-endpoint-correction"></a>[Same actual state, finite support and endpoint correction](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#same-actual-state-finite-support-and-endpoint-correction)
  - <a name="actual-second-cutoff-and-the-uniform-prime-input"></a>[Actual second cutoff and the uniform prime input](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#actual-second-cutoff-and-the-uniform-prime-input)
  - <a name="whole-weighted-increment-and-retained-higher-layers"></a>[Whole weighted increment and retained higher layers](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#whole-weighted-increment-and-retained-higher-layers)
  - <a name="actual-integer-consumer-and-the-unpaid-prime-sign"></a>[Actual integer consumer and the unpaid prime sign](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#actual-integer-consumer-and-the-unpaid-prime-sign)
  - <a name="reuse-and-formalization-boundary"></a>[Reuse and formalization boundary](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#reuse-and-formalization-boundary)
  - <a name="project-application-full-signed-shorter-q-drift-and-preloaded-ga2-successors"></a>[Project application: full signed shorter Q drift and preloaded GA2 successors](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#project-application-full-signed-shorter-q-drift-and-preloaded-ga2-successors)
  - <a name="actual-and-reference-inventories-on-one-common-finite-support"></a>[Actual and reference inventories on one common finite support](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#actual-and-reference-inventories-on-one-common-finite-support)
  - <a name="exact-derivative-control-uniform-in-the-growing-layer-index"></a>[Exact derivative control uniform in the growing layer index](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#exact-derivative-control-uniform-in-the-growing-layer-index)
  - <a name="one-gm-threshold-length-enclosure-and-the-logarithmic-weight"></a>[One GM threshold, length enclosure and the logarithmic weight](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#one-gm-threshold-length-enclosure-and-the-logarithmic-weight)
  - <a name="all-higher-actual-and-reference-increments-including-endpoint-atoms"></a>[All higher actual and reference increments, including endpoint atoms](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#all-higher-actual-and-reference-increments-including-endpoint-atoms)
  - <a name="whole-second-layer-integration-and-the-reference-square-subtraction"></a>[Whole second-layer integration and the reference square subtraction](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#whole-second-layer-integration-and-the-reference-square-subtraction)
  - <a name="precise-full-signed-q-statement-and-quantified-error"></a>[Precise full signed Q statement and quantified error](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#precise-full-signed-q-statement-and-quantified-error)
  - <a name="exact-connection-at-an-arbitrary-actual-ga2-integer"></a>[Exact connection at an arbitrary actual GA2 integer](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#exact-connection-at-an-arbitrary-actual-ga2-integer)
  - <a name="own-price-defect-and-below-terminal-price-extra-layers"></a>[Own-price defect and below-terminal-price extra layers](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#own-price-defect-and-below-terminal-price-extra-layers)
  - <a name="the-additional-signed-condition-remains-unproved"></a>[The additional signed condition remains unproved](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#the-additional-signed-condition-remains-unproved)
  - <a name="selected-global-maximum-unknown-start-and-the-5040-boundary"></a>[Selected global maximum, unknown start and the 5040 boundary](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#selected-global-maximum-unknown-start-and-the-5040-boundary)
  - <a name="reuse-and-remaining-mathematical-work"></a>[Reuse and remaining mathematical work](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#reuse-and-remaining-mathematical-work)
  - <a name="project-application-a-tighter-sinc-allowance-reaches-8"></a>[Project application: a tighter sinc allowance reaches 8](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#project-application-a-tighter-sinc-allowance-reaches-8)
  - <a name="tighter-cutoff-using-the-existing-sine-tools"></a>[Tighter cutoff using the existing sine tools](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#tighter-cutoff-using-the-existing-sine-tools)
  - <a name="change-the-law-parameters-and-retain-actual-zero-real-parts"></a>[Change the law parameters and retain actual zero real parts](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#change-the-law-parameters-and-retain-actual-zero-real-parts)
  - <a name="pay-the-complete-response-on-the-enlarged-interval"></a>[Pay the complete response on the enlarged interval](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#pay-the-complete-response-on-the-enlarged-interval)
  - <a name="reuse-certificates-and-the-remaining-unbounded-gap"></a>[Reuse, certificates and the remaining unbounded gap](../Estimation/nicolas2025comparisonboundedloguniformsmoothing.md#reuse-certificates-and-the-remaining-unbounded-gap)

- <a name="project-application-terminal-values-and-all-branch-actual-source-error-budgets"></a>[Project application: terminal values and all-branch actual-source error budgets](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#project-application-terminal-values-and-all-branch-actual-source-error-budgets)
  - <a name="actual-attainment-strict-inventories-and-the-terminal-value"></a>[Actual attainment, strict inventories and the terminal value](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#actual-attainment-strict-inventories-and-the-terminal-value)
  - <a name="canonical-order-and-legal-brackets-on-every-branch"></a>[Canonical order and legal brackets on every branch](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#canonical-order-and-legal-brackets-on-every-branch)
  - <a name="convergence-before-subtraction-and-the-actual-competitor-deficiencies"></a>[Convergence before subtraction and the actual competitor deficiencies](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#convergence-before-subtraction-and-the-actual-competitor-deficiencies)
  - <a name="last-label-uniform-constants-and-the-actual-stieltjes-representation"></a>[Last label, uniform constants and the actual Stieltjes representation](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#last-label-uniform-constants-and-the-actual-stieltjes-representation)
  - <a name="weighted-nonnested-jump-width-and-its-limitation"></a>[Weighted nonnested jump width and its limitation](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#weighted-nonnested-jump-width-and-its-limitation)
  - <a name="correct-centered-coupling-with-the-original-complement"></a>[Correct centered coupling with the original complement](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#correct-centered-coupling-with-the-original-complement)
  - <a name="a-finite-actual-competitor-consumes-the-jump-budget-at-the-same-cost"></a>[A finite actual competitor consumes the jump budget at the same cost](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#a-finite-actual-competitor-consumes-the-jump-budget-at-the-same-cost)
  - <a name="full-shorter-q-quantifiers-and-the-unpaid-actual-source-sign"></a>[Full shorter-Q quantifiers and the unpaid actual-source sign](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#full-shorter-q-quantifiers-and-the-unpaid-actual-source-sign)
  - <a name="source-scope-and-the-remaining-full-target"></a>[Source scope and the remaining full target](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#source-scope-and-the-remaining-full-target)
  - <a name="project-application-forced-windows-and-exact-pairing-of-actual-maximizing-multiples"></a>[Project application: forced windows and exact pairing of actual maximizing multiples](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#project-application-forced-windows-and-exact-pairing-of-actual-maximizing-multiples)
  - <a name="fixed-ordinary-suppliers-and-the-forced-window"></a>[Fixed ordinary suppliers and the forced window](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#fixed-ordinary-suppliers-and-the-forced-window)
  - <a name="one-finite-literal-core-and-all-choices-of-window-ties"></a>[One finite literal core and all choices of window ties](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#one-finite-literal-core-and-all-choices-of-window-ties)
  - <a name="literal-replacements-and-their-arriving-scale-deficiencies"></a>[Literal replacements and their arriving-scale deficiencies](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#literal-replacements-and-their-arriving-scale-deficiencies)
  - <a name="exact-integer-rigidity-and-the-signed-compensated-contact"></a>[Exact integer rigidity and the signed compensated contact](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#exact-integer-rigidity-and-the-signed-compensated-contact)
  - <a name="cofinal-literal-forward-successors-and-real-base-transport"></a>[Cofinal literal forward successors and real-base transport](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#cofinal-literal-forward-successors-and-real-base-transport)
  - <a name="consuming-the-cofinal-extras-at-every-fixed-ratio"></a>[Consuming the cofinal extras at every fixed ratio](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#consuming-the-cofinal-extras-at-every-fixed-ratio)
  - <a name="the-remaining-full-signed-obligation"></a>[The remaining full signed obligation](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#the-remaining-full-signed-obligation)
  - <a name="project-application-cofinal-additive-edges-and-the-exact-constant-core"></a>[Project application: cofinal additive edges and the exact constant core](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#project-application-cofinal-additive-edges-and-the-exact-constant-core)
  - <a name="definitions-and-the-supplier-interface"></a>[Definitions and the supplier interface](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#definitions-and-the-supplier-interface)
  - <a name="membership-before-counting"></a>[Membership before counting](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#membership-before-counting)
  - <a name="the-fixed-alpha-cofinal-edge"></a>[The fixed-\(\alpha\) cofinal edge](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#the-fixed-alpha-cofinal-edge)
  - <a name="exact-log-2-rigidity"></a>[Exact \(\log 2\) rigidity](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#exact-log-2-rigidity)
  - <a name="the-exact-forward-successor-on-the-same-original-integer"></a>[The exact forward successor on the same original integer](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#the-exact-forward-successor-on-the-same-original-integer)
  - <a name="scope-of-the-project-deductions"></a>[Scope of the project deductions](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#scope-of-the-project-deductions)
  - <a name="integrated-weights-of-the-original-selected-family"></a>[Integrated weights of the original selected family](../Estimation/nicolas2025comparisonterminalvaluesallbranch.md#integrated-weights-of-the-original-selected-family)

- <a name="full-family-quantifiers-reference-powers-and-finite-source-maps"></a>[Full-family quantifiers, reference powers and finite source maps](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#full-family-quantifiers-reference-powers-and-finite-source-maps)
  - <a name="reference-powers-at-the-exact-first-moment-scale"></a>[Reference powers at the exact first-moment scale](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#reference-powers-at-the-exact-first-moment-scale)
  - <a name="full-centered-covariance-and-a-genuine-rough-block-application"></a>[Full centered covariance and a genuine rough-block application](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#full-centered-covariance-and-a-genuine-rough-block-application)
  - <a name="precise-remaining-analytic-input-and-other-source-boundaries"></a>[Precise remaining analytic input and other source boundaries](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#precise-remaining-analytic-input-and-other-source-boundaries)
  - <a name="project-application-density-weighted-order-nine-transport-reaches-3e47"></a>[Project application: density-weighted order-nine transport reaches 3e47](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#project-application-density-weighted-order-nine-transport-reaches-3e47)
  - <a name="retain-the-actual-real-part-layers-in-the-complete-zero-mass"></a>[Retain the actual real-part layers in the complete zero mass](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#retain-the-actual-real-part-layers-in-the-complete-zero-mass)
  - <a name="consume-the-complete-mass-with-a-lower-variance-whole-law"></a>[Consume the complete mass with a lower-variance whole law](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#consume-the-complete-mass-with-a-lower-variance-whole-law)
  - <a name="keep-the-actual-integer-defect-and-the-selected-source-distinction"></a>[Keep the actual integer defect and the selected-source distinction](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#keep-the-actual-integer-defect-and-the-selected-source-distinction)
  - <a name="complete-higher-prime-power-transport-on-an-unlimited-clock-range"></a>[Complete higher-prime-power transport on an unlimited clock range](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#complete-higher-prime-power-transport-on-an-unlimited-clock-range)
  - <a name="the-same-whole-law-and-complete-counting-function"></a>[The same whole law and complete counting function](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-same-whole-law-and-complete-counting-function)
  - <a name="uniform-full-tail-comparison"></a>[Uniform full-tail comparison](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#uniform-full-tail-comparison)
  - <a name="fixed-law-sign-and-the-original-reserve-consumer"></a>[Fixed-law sign and the original reserve consumer](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#fixed-law-sign-and-the-original-reserve-consumer)
  - <a name="a-classical-positive-xi-law-pays-the-smoothed-response-on-an-unlimited-range"></a>[A classical positive xi law pays the smoothed response on an unlimited range](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#a-classical-positive-xi-law-pays-the-smoothed-response-on-an-unlimited-range)
  - <a name="reuse-the-published-law-with-the-consumers-mean-normalization"></a>[Reuse the published law with the consumer's mean normalization](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#reuse-the-published-law-with-the-consumers-mean-normalization)
  - <a name="average-the-actual-full-response-including-scales-below-the-cutoff"></a>[Average the actual full response, including scales below the cutoff](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#average-the-actual-full-response-including-scales-below-the-cutoff)
  - <a name="pay-the-complete-higher-prime-power-transport-for-this-same-law"></a>[Pay the complete higher-prime-power transport for this same law](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#pay-the-complete-higher-prime-power-transport-for-this-same-law)
  - <a name="consume-the-bound-at-the-original-integer-and-state-the-unpaid-term"></a>[Consume the bound at the original integer and state the unpaid term](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#consume-the-bound-at-the-original-integer-and-state-the-unpaid-term)
  - <a name="a-full-response-budget-for-logarithmically-growing-signed-xi-clocks"></a>[A full-response budget for logarithmically growing signed xi clocks](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#a-full-response-budget-for-logarithmically-growing-signed-xi-clocks)
  - <a name="one-signed-family-and-a-common-degree-cap"></a>[One signed family and a common degree cap](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#one-signed-family-and-a-common-degree-cap)
  - <a name="uniform-full-smoothed-response"></a>[Uniform full smoothed response](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#uniform-full-smoothed-response)
  - <a name="the-square-term-with-every-zero-retained"></a>[The square term with every zero retained](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-square-term-with-every-zero-retained)
  - <a name="every-remaining-prime-power"></a>[Every remaining prime power](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#every-remaining-prime-power)
  - <a name="the-original-integers-account-and-the-unpaid-estimate"></a>[The original integer's account and the unpaid estimate](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-original-integers-account-and-the-unpaid-estimate)
  - <a name="exact-nonlinear-price-calibration-with-adjacent-growing-xi-clocks"></a>[Exact nonlinear price calibration with adjacent growing xi clocks](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#exact-nonlinear-price-calibration-with-adjacent-growing-xi-clocks)
  - <a name="the-same-source-and-the-actual-price-observation"></a>[The same source and the actual price observation](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-same-source-and-the-actual-price-observation)
  - <a name="the-complete-price-error-from-a-finite-laplace-interval"></a>[The complete price error from a finite Laplace interval](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-complete-price-error-from-a-finite-laplace-interval)
  - <a name="moving-order-and-the-separated-adjacent-errors"></a>[Moving order and the separated adjacent errors](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#moving-order-and-the-separated-adjacent-errors)
  - <a name="exact-calibration-and-the-source-properties-it-preserves"></a>[Exact calibration and the source properties it preserves](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#exact-calibration-and-the-source-properties-it-preserves)
  - <a name="pay-the-complete-original-response-after-the-cutoff"></a>[Pay the complete original response after the cutoff](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#pay-the-complete-original-response-after-the-cutoff)
  - <a name="original-pressure-and-the-same-integer"></a>[Original pressure and the same integer](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#original-pressure-and-the-same-integer)
  - <a name="actual-pressure-order-of-the-calibrated-growing-family"></a>[Actual pressure order of the calibrated growing family](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#actual-pressure-order-of-the-calibrated-growing-family)
  - <a name="the-complete-actual-pressure-remainder"></a>[The complete actual-pressure remainder](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-complete-actual-pressure-remainder)
  - <a name="the-other-interpolation-node-and-the-finite-laplace-calculation"></a>[The other interpolation node and the finite Laplace calculation](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-other-interpolation-node-and-the-finite-laplace-calculation)
  - <a name="moving-degree-actual-pressure-and-exact-calibration"></a>[Moving degree, actual pressure and exact calibration](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#moving-degree-actual-pressure-and-exact-calibration)
  - <a name="what-the-comparison-supplies-at-the-original-integer"></a>[What the comparison supplies at the original integer](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#what-the-comparison-supplies-at-the-original-integer)
  - <a name="an-observation-transport-with-a-root-scale-averaged-pressure-margin"></a>[An observation transport with a root-scale averaged-pressure margin](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#an-observation-transport-with-a-root-scale-averaged-pressure-margin)
  - <a name="keep-the-two-response-kernels-distinct"></a>[Keep the two response kernels distinct](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#keep-the-two-response-kernels-distinct)
  - <a name="a-slower-source-and-a-paid-inverse-moment-correction"></a>[A slower source and a paid inverse-moment correction](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#a-slower-source-and-a-paid-inverse-moment-correction)
  - <a name="a-finite-variation-observation-kernel"></a>[A finite-variation observation kernel](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#a-finite-variation-observation-kernel)
  - <a name="transport-the-same-actual-reserve-at-root-scale"></a>[Transport the same actual reserve at root scale](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#transport-the-same-actual-reserve-at-root-scale)
  - <a name="actual-pressure-and-the-same-integers-remaining-defect"></a>[Actual pressure and the same integer's remaining defect](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#actual-pressure-and-the-same-integers-remaining-defect)
  - <a name="a-joint-lower-bound-for-the-complete-distant-first-prime-sector"></a>[A joint lower bound for the complete distant first-prime sector](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#a-joint-lower-bound-for-the-complete-distant-first-prime-sector)
  - <a name="the-actual-sector-and-absolute-clock-budget"></a>[The actual sector and absolute clock budget](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-actual-sector-and-absolute-clock-budget)
  - <a name="keep-the-actual-activation-and-the-infinite-prime-tail"></a>[Keep the actual activation and the infinite prime tail](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#keep-the-actual-activation-and-the-infinite-prime-tail)
  - <a name="combine-the-whole-signed-source-before-estimating"></a>[Combine the whole signed source before estimating](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#combine-the-whole-signed-source-before-estimating)
  - <a name="the-same-integers-occupied-and-absent-first-layers"></a>[The same integer's occupied and absent first layers](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-same-integers-occupied-and-absent-first-layers)
  - <a name="growing-source-moments-move-the-paid-first-prime-boundary"></a>[Growing source moments move the paid first-prime boundary](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#growing-source-moments-move-the-paid-first-prime-boundary)
  - <a name="uniform-growing-moments-of-the-unchanged-source"></a>[Uniform growing moments of the unchanged source](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#uniform-growing-moments-of-the-unchanged-source)
  - <a name="a-logarithmic-clock-window-and-its-relative-tail-budget"></a>[A logarithmic clock window and its relative tail budget](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#a-logarithmic-clock-window-and-its-relative-tail-budget)
  - <a name="the-actual-complete-prime-tail-at-the-moving-cutoff"></a>[The actual complete prime tail at the moving cutoff](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-actual-complete-prime-tail-at-the-moving-cutoff)
  - <a name="source-cancellation-and-the-moving-gamma-comparison"></a>[Source cancellation and the moving Gamma comparison](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#source-cancellation-and-the-moving-gamma-comparison)
  - <a name="the-additional-paid-band-of-the-same-original-integer"></a>[The additional paid band of the same original integer](../Estimation/nicolas2025comparisonfullfamilyquantifiersreference.md#the-additional-paid-band-of-the-same-original-integer)

- <a name="a-root-small-debit-for-the-complete-actual-higher-layer-defect"></a>[A root-small debit for the complete actual higher-layer defect](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#a-root-small-debit-for-the-complete-actual-higher-layer-defect)
  - <a name="the-actual-higher-pressure-and-its-finite-limit"></a>[The actual higher pressure and its finite limit](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#the-actual-higher-pressure-and-its-finite-limit)
  - <a name="insert-the-owned-actual-second-cutoff-and-retain-every-higher-layer"></a>[Insert the owned actual second cutoff and retain every higher layer](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#insert-the-owned-actual-second-cutoff-and-retain-every-higher-layer)
  - <a name="use-the-same-quantitative-root-tail-transport"></a>[Use the same quantitative root-tail transport](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#use-the-same-quantitative-root-tail-transport)
  - <a name="compare-with-the-same-integers-nonnegative-own-price-defect"></a>[Compare with the same integer's nonnegative own-price defect](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#compare-with-the-same-integers-nonnegative-own-price-defect)
  - <a name="the-first-layer-consumer-and-the-remaining-full-target"></a>[The first-layer consumer and the remaining full target](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#the-first-layer-consumer-and-the-remaining-full-target)
  - <a name="root-scale-localization-of-the-remaining-first-prime-defect"></a>[Root-scale localization of the remaining first-prime defect](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#root-scale-localization-of-the-remaining-first-prime-defect)
  - <a name="use-the-same-source-with-a-larger-negative-moment-order"></a>[Use the same source with a larger negative moment order](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#use-the-same-source-with-a-larger-negative-moment-order)
  - <a name="the-actual-low-prime-pressure-is-affine-above-a-common-activation"></a>[The actual low-prime pressure is affine above a common activation](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#the-actual-low-prime-pressure-is-affine-above-a-common-activation)
  - <a name="pay-the-complete-inverse-price-weighted-low-clock-tail"></a>[Pay the complete inverse-price-weighted low-clock tail](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#pay-the-complete-inverse-price-weighted-low-clock-tail)
  - <a name="retain-the-same-integers-actual-missing-low-primes"></a>[Retain the same integer's actual missing low primes](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#retain-the-same-integers-actual-missing-low-primes)
  - <a name="a-disjoint-central-window-consumer"></a>[A disjoint central-window consumer](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#a-disjoint-central-window-consumer)
  - <a name="an-actual-integer-family-consumes-the-enlarged-far-prime-credit"></a>[An actual integer family consumes the enlarged far-prime credit](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#an-actual-integer-family-consumes-the-enlarged-far-prime-credit)
  - <a name="a-complete-pressure-balance-at-the-unchanged-observation"></a>[A complete pressure balance at the unchanged observation](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#a-complete-pressure-balance-at-the-unchanged-observation)
  - <a name="use-actual-strict-products-at-their-own-size"></a>[Use actual strict products at their own size](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#use-actual-strict-products-at-their-own-size)
  - <a name="the-complete-central-debit-and-far-credit-are-jointly-realized"></a>[The complete central debit and far credit are jointly realized](../Estimation/nicolas2025comparisonrootsmalldebitcomplete.md#the-complete-central-debit-and-far-credit-are-jointly-realized)
