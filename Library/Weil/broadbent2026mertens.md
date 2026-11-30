---
bibkey: broadbent2026mertens
authors: Samuel Broadbent, Andrew Fiori, Habiba Kadiri, Nathan Ng, Kirsten Wilk
year: 2026
title: Bounds for Mertens sums
doi: null
url: https://arxiv.org/abs/2608.01498v1
claim: Weighted Mertens estimates supply the higher-prime-power derivative budget. The entire-xi account and classical Stechkin comparison retain a positive fraction of the shifted Gamma energy in the logarithmic upper budget; the same-test primary-prime comparison remains unresolved.
strata_touched: []
license: citation-only
triage: anchor
---

# Weighted Mertens input and the Weil prime-power budget

This is a paper-level application of classical weighted Mertens asymptotics and existing effective estimates. It is not a new prime-distribution theorem, a priority claim, or a compiled Lean result. The Mertens and prime-counting statements and their indicated constants were inspected on 1 October 2026; neither preprint's complete proofs or table-generating computations were independently rerun.

[Classical RH and strict Robin for every integer above 5040](../Zeros/alpoge2026riemann.md#classical-rh-and-robins-inequality) follow from the frozen statements. The estimates below concern the specific method discussed here.

## Exact source and error moment

[Broadbent–Fiori–Kadiri–Ng–Wilk, arXiv:2608.01498v1](https://arxiv.org/pdf/2608.01498v1), printed pp.1–2, equations (2) and (6), identify

$$
\Upsilon(x)=\sum_{p\le x}\frac{\log p}{p}=\log x-M'+o(1),\qquad
M'=\gamma+\sum_p\frac{\log p}{p(p-1)}.
$$

For $v\ge0$ put

$$
A(v)=\Upsilon(e^v),\quad B=-M',\quad E(v)=A(v)-v-B,\quad
M_1=\int_0^\infty v|E(v)|\,dv.
$$

Theorem 3(ii), equation (18), printed p.4, and Table 5, printed p.42, give

$$
|E(v)|\le\frac{1.4891}{v^3}\quad(v\ge20),\qquad
\int_{20}^\infty v|E(v)|\,dv\le0.074455.
$$

Thus the required moment is supplied directly by an existing Mertens bound. For an explicit coarse finite-interval bound, $0<M'<5$: use $0<\gamma<1$, $\log n\le\sqrt n$, and $\sum_{n\ge2}n^{-3/2}<2$. Also $A(v)\le v(1+v)$ by harmonic-sum comparison, so $|E(v)|\le v^2+2v+5$. Consequently, using the external Table 5 constant,

$$
M_1\le\frac{139000}{3}+\frac{14891}{200000}<46334.
$$

Theorem 3(i)'s printed exponential rate $0.8746$ differs from the $C\approx0.84768$ used in its proof; its prefactor $9.2203$ also differs from equation (150)'s $9.2204$. Neither exponential version is used here.

An alternative explicit supplier, independent of that Table 5 value, is [Fiori–Jaskari, arXiv:2609.23222v2](https://arxiv.org/pdf/2609.23222v2). Theorem 1.1, printed p.3, applies for $x\ge x_0\ge e^3$; Table 1, printed p.4, gives $L(e^3)=0.2390$. With

$$
D=\frac52\left(\frac53\right)^{1/5}\left(\frac{2000}{161967}\right)^{3/5},
$$

its estimate implies $e^{-v}|\psi(e^v)-e^v|\le0.239e^{-D\sqrt v}$ for $v\ge3$: use $\log v\le\sqrt v$ and $1+\log\log v/(15\log v)\ge1$. For $\Delta(v)=e^{-v}\vartheta(e^v)-1$, the elementary higher-power comparison gives

$$
|\Delta(v)|\le0.239e^{-D\sqrt v}+\frac{v^2}{2\log2}e^{-v/2}\quad(v\ge3),
\qquad |\Delta(v)|\le1+v\quad(0\le v\le3).
$$

Equation (137) of the Mertens source, extended below $\log2$ by partial summation, is

$$
E(v)=\Delta(v)-\int_v^\infty\Delta(w)\,dw.
$$

Tonelli therefore yields the alternative budget

$$
M_1\le\int_0^\infty(v+v^2/2)|\Delta(v)|\,dv
\le\frac{225}{8}+\frac{239}{1000}\left(\frac{12}{D^4}+\frac{120}{D^6}\right)+\frac{240}{\log2}<500000.
$$

For the last comparison, $D>99/500$ follows by an exact rational fifth-power comparison, and $\log2>1/2$ suffices. Version 2 additionally records a conditional $7/8$ zero-free-region consequence, with a different two-term PNT error; the unconditional Theorem 1.1 estimate and the calculation above are unchanged. This alternative still uses the Fiori–Jaskari theorem and its Table 1 constant as external inputs. It does not certify either source's computations. The weaker $\vartheta(x)=x+O(x/\log^2x)$ row in the [Dusart note](dusart2010estimates.md) alone does not supply this weighted moment.

## Application to every compact smooth test

Let $g\in C_c^\infty(\mathbb R;\mathbb C)$, without an evenness, normalization or nonnegativity assumption. Set

$$
R_g(t)=\Re\int g(x)\overline{g(x-t)}\,dx,\qquad
T(g)=2\sum_{p}\sum_{k\ge2}\log p\,p^{-k/2}R_g(k\log p),
$$

$$
\kappa=-\gamma+\sum_p\frac{\log p}{\sqrt p(p-1)},\qquad
D_3=\sum_p\sum_{k\ge3}k^2(\log p)^3p^{-k/2}.
$$

The sum defining $T(g)$ has finitely many nonzero terms by compact support. The series defining $\kappa$ and $D_3$ converge absolutely. The common-test estimate is

$$
\boxed{\left|T(g)-\frac12\left|\int g\right|^2-2\kappa\|g\|_2^2\right|
\le(8M_1+D_3)\|g'\|_2^2.} \tag{1}
$$

Here is a complete paper derivation. The real autocorrelation is even, with

$$
R_g(0)=\|g\|_2^2,\quad R_g'(0)=0,\quad
\int_0^\infty R_g(t)dt=\tfrac12|\int g|^2,\quad
|R_g''(t)|\le\|g'\|_2^2.
$$

The last inequality follows by integration by parts and Cauchy–Schwarz. Thus $|R_g'(t)|\le|t|\|g'\|_2^2$ and $|R_g(t)-R_g(0)|\le t^2\|g'\|_2^2/2$.

For the square contribution, Stieltjes integration from $v=0$ gives the exact identity

$$
T_2(g)=2\int_0^\infty R_g(2v)dA(v)
=\tfrac12|\int g|^2+2B\|g\|_2^2-4\int_0^\infty E(v)R_g'(2v)dv.
$$

Since $A(0)=0$ and $E(0)=-B$, there is no omitted prime-2 endpoint correction. The last remainder term, including its factor $-4$, has absolute value at most $8M_1\|g'\|_2^2$. For $k\ge3$, the quadratic autocorrelation bound gives

$$
\left|T_{\ge3}(g)-2C_{\ge3}\|g\|_2^2\right|\le D_3\|g'\|_2^2,\qquad
C_{\ge3}=\sum_p\frac{\log p}{p^{3/2}(1-p^{-1/2})}.
$$

Primewise geometric summation shows $B+C_{\ge3}=\kappa$, proving (1). No pointwise positivity of $R_g$ is used; for complex or sign-changing tests it can be negative.

The higher-power remainder has a definite sign. Write $\tau_tg(x)=g(x-t)$. The identity $2(R_g(0)-R_g(t))=\|g-\tau_tg\|_2^2$ gives

$$
T_{\ge3}(g)-2C_{\ge3}\|g\|_2^2=-\mathcal D_{\ge3}(g),\qquad
\mathcal D_{\ge3}(g)=\sum_p\sum_{k\ge3}\log p\,p^{-k/2}\|g-\tau_{k\log p}g\|_2^2\ge0.
$$

This energy sum generally has infinitely many nonzero terms but converges absolutely, even though the correlation sum $T(g)$ is finite; its convergent constant part supplies the tail. It satisfies $\mathcal D_{\ge3}(g)\le D_3\|g'\|_2^2$. Hence the error $\epsilon(g)=T(g)-\tfrac12|\int g|^2-2\kappa\|g\|_2^2$ has the sharper asymmetric bound

$$
-(8M_1+D_3)\|g'\|_2^2\le\epsilon(g)\le8M_1\|g'\|_2^2. \tag{2}
$$

In the full form, $-\epsilon(g)=4\int_0^\infty E(v)R_g'(2v)dv+\mathcal D_{\ge3}(g)$. The energy is an independently nonnegative contribution; the remaining integral keeps its unknown sign.

For a simple explicit constant, $r=p^{-1/2}<3/4$ gives $\sum_{k\ge3}k^2r^k\le192r^3$. Comparison on each $[n-1,n]$ gives

$$
\sum_{n\ge2}\frac{(\log n)^3}{n^{3/2}}
\le\int_1^\infty\frac{(\log x+\log2)^3}{x^{3/2}}dx
=96+48\log2+12(\log2)^2+2(\log2)^3<158.
$$

Hence $D_3<30336$. With the alternative $M_1<500000$ supplier one may use $4040000$ in place of $8M_1+D_3$. This constant is deliberately coarse. The sharper Table 5 route is not needed for it.

For fixed $h\in C_c^\infty(\mathbb R;\mathbb C)$ with $\|h\|_2=1$ and $f_R(x)=R^{-1/2}h(x/R)$, (1) specializes to

$$
T(f_R)=\frac R2|\int h|^2+2\kappa+\epsilon_R,\qquad
|\epsilon_R|\le\frac{(8M_1+D_3)\|h'\|_2^2}{R^2}.
$$

Mean zero removes the linear term, not the constant. The square part alone then tends to $2B<0$. For the combined constant, primes 2 and 3 already give $\kappa>1/36$, using $\log2>2/3$, $\log3>1$, $\sqrt2<3/2$, $\sqrt3<2$ and $\gamma<2/3$.

## Reuse and remaining boundary

The project's [Mertens estimates](../../D5/S3/Weil/Mertens/Estimates.lean) already supply the correction-series summability and a bounded first-Mertens error. Its [log-zeta source](../../D5/S3/Weil/Mertens/LogZeta.lean) contains a private general logarithmic-moment summability lemma. Mathlib supplies prime-power reindexing and the $-\gamma$ finite part of $-\zeta'/\zeta$ at $s=1$, after subtracting $1/(s-1)$. These are reusable inputs, not new declarations to wrap. The inspected bounded first-Mertens statement alone does not identify $B$ or prove $M_1<\infty$; the external suppliers above fill those paper-level premises.

The [earlier triangular-kernel account](../../docs/develop/theory/QUANTUM-RH.md) already treats a prime-square correction with a different kernel and scaling. Equation (1) specifies the current smooth autocorrelation, norm and uniformity; no priority claim follows from changing that formulation.

In the full Weil form the contribution is $-T(g)$. Omitting higher prime powers on the ground that their ordinary counting mass is $o(X)$ therefore loses the displayed linear and scalar terms in this normalization. Equation (1) is uniform in support and coefficients with its **derivative-norm** weight. The complementary logarithmic budget below uses a different supplier. Neither supplies a sign bound for the remaining primary-prime/continuum discrepancy. The [actual localization residual](frankliebseiringer2006hardy.md) retains that separate obligation. No all-support positivity, Robin inequality or RH conclusion has been established here.

## An upper budget in the actual logarithmic Gamma energy

Keep every definition of the same compact smooth complex $g$ above. The following is a paper application of classical Hadamard and Gamma identities, with their specific boundary pairing made explicit. It is not a new Hadamard theorem, a priority claim, or a Lean-verified estimate. In particular the Mertens derivative estimate is reused rather than proved again.

Fix the angular Fourier convention

$$
\widehat g(\tau)=\int_{\mathbb R}g(x)e^{-i\tau x}dx,
\qquad \|g\|_2^2=\frac1{2\pi}\int_{\mathbb R}|\widehat g(\tau)|^2d\tau.
$$

Write $\Psi=\Gamma'/\Gamma$ for digamma and use the **entire** function

$$
\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),
\qquad
c_1=\frac{\xi'}{\xi}(1)=1+\frac\gamma2-\log2-\frac12\log\pi.
$$

The removable value at one is understood. This is not the meromorphic completion $\pi^{-s/2}\Gamma(s/2)\zeta(s)$ used in the project's [XiLogDeriv](../../D5/S3/Weil/ZetaExplicit/XiLogDeriv.lean). The [entire reading](../../D5/S3/Zeros/CompletedZeta.lean) has the appropriate pole removal. The existing [normalized resolvent](../../D5/S3/Zeros/Resolvent/XiNormalizedResolvent.lean), `xi_reading_normalized_resolvent_hasSum`, supplies the global multiplicity-weighted sum of $1/(s-\rho)+1/\rho$ for every actual exhaustive injective `ZeroData` and nonzero entire reading, without RH. The [first-Li normalization](../../D5/S3/Zeros/Endpoints/FirstLiCoefficientNormalization.lean), `first_li_coefficient_normalization`, fixes the derivative at one. These are source-level reuse addresses, not a current build or a claim that the unnormalized positive-real series and the pairings below have already been compiled; no replacement Hadamard or normalized-resolvent implementation is needed.

An exact external Lean source for the real unnormalized series is [Anthropic's `formal-math`, commit `fbdc36bbf17d20af3fd0447c6d1a8a02773c9844`, `zeta23/Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean`](https://github.com/anthropics/formal-math/blob/fbdc36bbf17d20af3fd0447c6d1a8a02773c9844/zeta23/Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean#L1270). In namespace `Zeta23.XiPrime.ZeroFree`, `summable_re_one_div` states absolute summability of the multiplicity-weighted real kernels, and `re_logDeriv_xi_eq_tsum` identifies their sum with $\Re(\xi'/\xi)(s)$ for every $s$ with $\xi(s)\ne0$, including nonzero points inside the strip. The carrier is the actual nontrivial zero set of $\zeta$, with multiplicity `zeroMult`; despite the file's `XiPrime` location, this series is not a sum over zeros of $\xi'$. The same file's `Zeta23.XiPrime.re_logDeriv_xi_pos` states strict positivity for $\Re s\ge1$. The [entire-function seam](https://github.com/anthropics/formal-math/blob/fbdc36bbf17d20af3fd0447c6d1a8a02773c9844/zeta23/Zeta23/XiPrime/Seam.lean#L43), `xi_eq_weilXi'` and `xi_eq_Gammaℝ_mul_zeta`, identifies the usual entire $\xi$ normalization.

This external source is Apache-2.0 licensed. Its pinned Lean version is `v4.33.0-rc2` and its Mathlib revision is `51e6992efd06126df61a496bebf8f49482a4e129`; the project pins are Lean `v4.33.0` and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. The source statements and pins have been inspected, but the external project has not been built here and is not an admitted dependency. Reuse requires compatible dependency admission or an assessed selective port and identification with the local `xiReading` and zero carrier. The real resolvent formula is therefore existing mathematics with an external implementation, not a new theorem target. Its source alone supplies neither the Fourier boundary pairing below nor the unresolved same-test primary-prime comparison.

The source for that expansion is [Lagarias, arXiv:math/0404394v4](https://arxiv.org/pdf/math/0404394v4): the paragraph before Theorem 2.1 identifies $\xi(s,\pi_{\rm triv})=2\xi(s)$; Theorem 2.1(3), (4), (6), printed p.7, supplies the strict zero strip, counting estimate and order one; Lemma 4.1's proof, printed p.14, supplies the Hadamard product and cancellation of its linear coefficient by the starred reciprocal-zero sum. The factor two leaves the logarithmic derivative unchanged. The inspected PDF has SHA-256 `86f3d3c49f5a889f121bb1f04f67694cb9066dc8360f6988165788679594a4a7`. These classical results are cited, not reproved or independently certified here.

The direct positive-logarithmic-derivative supplier is [Matiyasevich–Saidak–Zvengrowski, *Horizontal Monotonicity of the Modulus of the Riemann Zeta Function and Related Functions*, arXiv:1205.2773v1](https://arxiv.org/pdf/1205.2773v1), §2, the proof of Theorem 1.1, printed p.4. It displays the conjugate-paired Hadamard logarithmic-derivative series and its positive real summands to the right of all zeros. Its definition on printed p.2 is $(s-1)\Gamma(1+s/2)\pi^{-s/2}\zeta(s)$, equal to the entire $\xi$ above by Gamma recurrence. Its $\xi$ calculation has no height restriction; the height restrictions for its later $\zeta$ and $\eta$ comparisons are not used. This known positivity is reused, not claimed as a new result.

Taking real parts of that expansion gives, for $1\le\sigma\le2$,

$$
\Re\frac{\xi'}{\xi}(\sigma+2i\tau)
=\sum_{\rho=\beta+i\gamma_\rho}
\frac{\sigma-\beta}{(\sigma-\beta)^2+(2\tau-\gamma_\rho)^2}. \tag{3}
$$

Every zero is counted with its actual multiplicity. The real series is absolutely convergent; the strict strip $0<\beta<1$ makes each term positive. This uses no RH. The zero-counting estimate also gives $\sum_\rho(1+\gamma_\rho^2)^{-1}<\infty$.

### The actual even-power boundary pairing

Let $h(\tau)=|\widehat g(\tau)|^2$, a nonnegative Schwartz function, and put

$$
F(s)=-\frac{\zeta'}{\zeta}(s)-\frac1{s-1},\qquad F(1)=-\gamma.
$$

For $0<\delta\le1$, absolute convergence in $\Re s>1$ and Parseval give

$$
2\sum_p\sum_{j\ge1}\log p\,p^{-j(1+\delta)}R_g(2j\log p)
=\frac1{2\pi}\int_{\mathbb R}
2\Re\left(-\frac{\zeta'}{\zeta}(1+\delta+2i\tau)\right)h(\tau)d\tau. \tag{4}
$$

The left side has finitely many nonzero correlations, so its limit is the actual sum of every even prime power. No ordinarily convergent undamped Dirichlet series on $\Re s=1$ is asserted.

The regular-part pairing on the right also converges to its stated boundary value. Here is the needed uniform justification, which does not require a quantitative zero-free region. For $0<a\le2$ and a real ordinate $u$,

$$
\int_{\mathbb R}\frac{a}{a^2+(2\tau-u)^2}h(\tau)d\tau
\le\frac{C_h}{1+u^2}, \tag{5}
$$

where $C_h$ depends only on $h$. For $|u|\ge2$, split at $|2\tau|=|u|/2$. On the first region the kernel is at most $8/u^2$; on the second, $h\le16\sup_\tau(1+\tau^2)h(\tau)/(1+u^2)$ and the full kernel integral is $\pi/2$. For $|u|<2$ the same full integral and $\|h\|_\infty$ give a uniform bound. For each fixed zero, its width $a=1+\delta-\beta$ tends to the positive width $1-\beta$. Equation (5) and reciprocal-square zero summability therefore allow the limit through the paired sum in (3).

The identity

$$
2\Re F(s)=-2\Re\frac{\xi'}{\xi}(s)
+2\Re\frac1s-\log\pi+\Re\Psi(s/2)
$$

reduces the remaining pairing to a bounded rational term and digamma. The classical [digamma asymptotic, DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2), gives logarithmic growth uniformly in $1/2\le\Re(s/2)\le1$, so Schwartz decay dominates these terms. Thus

$$
\lim_{\delta\downarrow0}\frac1{2\pi}\int 2\Re F(1+\delta+2i\tau)h(\tau)d\tau
=\frac1{2\pi}\int 2\Re F(1+2i\tau)h(\tau)d\tau. \tag{6}
$$

The pole is accounted for separately:

$$
\Re\frac1{\delta+2i\tau}=\frac{\delta}{\delta^2+4\tau^2}
\longrightarrow\frac\pi2\delta_0.
$$

Its factor two in (4), followed by $1/(2\pi)$, contributes exactly $\tfrac12|\widehat g(0)|^2$. In particular the pole is not absorbed into the regular multiplier or silently discarded.

### Positive residual accounting

The remaining odd powers have an absolutely and uniformly convergent series

$$
O(\tau)=\sum_p\sum_{\substack{k\ge3\\k\text{ odd}}}\log p\,p^{-k/2}e^{-ik\tau\log p},
\qquad C_{\rm odd}=\sum_p\frac{\log p}{\sqrt p(p-1)},
\qquad \kappa=-\gamma+C_{\rm odd}.
$$

Combining (4)–(6) with these odd powers identifies the actual residual as

$$
\epsilon(g)=\frac1{2\pi}\int m_\epsilon(\tau)h(\tau)d\tau,
\qquad
m_\epsilon=2\Re F(1+2i\tau)+2\Re O(\tau)-2\kappa. \tag{7}
$$

Use the shifted energy appearing in the full-form account,

$$
E_*(g)=\int_0^\infty\frac{e^{-5t/2}}{1-e^{-2t}}
\|g-\tau_tg\|_2^2dt,
\qquad
a_*(\tau)=\Re\Psi(5/4+i\tau/2)-\Psi(5/4).
$$

The existing [Gamma energy decomposition](../../D5/S3/Weil/ZetaGamma/ArchimedeanJumpDecomposition.lean) supplies the unshifted representation for its bundled even tests. Here its paper-level Fourier calculation is used for a general compact smooth complex $g$; Parseval and Tonelli apply to the nonnegative translation energy without an evenness restriction. The kernel difference $e^{-t/2}$ and the digamma recurrence give $a_*=a_\Gamma-16\tau^2/(1+4\tau^2)$, where $a_\Gamma=\Re\Psi(1/4+i\tau/2)-\Psi(1/4)$. The classical [duplication](https://dlmf.nist.gov/5.5.E8) and [reflection](https://dlmf.nist.gov/5.5.E4) formulas give

$$
\Re\Psi(1/2+i\tau)-\Psi(1/2)
=a_\Gamma(\tau)+\frac\pi2\left(\frac1{\cosh(\pi\tau)}-1\right).
$$

Consequently, with $S(\tau)=\Re(\xi'/\xi)(1+2i\tau)$ and

$$
d_\xi=2-\frac\pi2+2c_1
=4+\gamma-\log(4\pi)-\frac\pi2,
\qquad
j(\tau)=\frac2{1+4\tau^2}-\frac\pi{2\cosh(\pi\tau)},
$$

the exact multiplier identity is

$$
m_\epsilon=a_*+d_\xi-2S-2(C_{\rm odd}-\Re O)-j.
$$

Pairing with the same $h$ yields the paper-level decomposition

$$
\boxed{E_*(g)-\epsilon(g)+d_\xi\|g\|_2^2
=\mathcal Z(g)+\mathcal D_{\rm odd}(g)+\mathcal J(g),} \tag{8}
$$

$$
\mathcal Z(g)=\frac1{2\pi}\int 2S(\tau)h(\tau)d\tau,\qquad
\mathcal D_{\rm odd}(g)=\sum_p\sum_{\substack{k\ge3\\k\text{ odd}}}\log p\,p^{-k/2}\|g-\tau_{k\log p}g\|_2^2,
\qquad
\mathcal J(g)=\frac1{2\pi}\int j(\tau)h(\tau)d\tau.
$$

All three contributions are nonnegative and finite. For $\mathcal Z$, use (3) and (5). For the odd energy, $\mathcal D_{\rm odd}\le4C_{\rm odd}\|g\|_2^2$. For $\mathcal J$, its multiplier is bounded and nonnegative because

$$
\cosh(\pi\tau)\ge1+\frac{\pi^2\tau^2}{2}
\ge\frac\pi4+\pi\tau^2,
\qquad 2<\pi<4.
$$

Thus (8) supplies the upper budget

$$
\boxed{\epsilon(g)\le E_*(g)+d_\xi\|g\|_2^2.} \tag{9}
$$

It is uniform over all compact supports and complex coefficients. The logarithmic energy replaces the derivative expense on the upper side needed by the full form. The original two-sided derivative estimate remains useful on slow dilations and is not superseded by a two-sided logarithmic claim.

This pairing argument and its all-test application have not been compiled in Lean. The original-source Hadamard expansion and classical Gamma identities are reused inputs; the displayed accounting is a repository synthesis with no claim of worldwide novelty. No extension beyond the stated compact smooth core is asserted without an additional domain argument.

## Retaining a Gamma fraction by the classical Stechkin comparison

[Kadiri, *Explicit zero-free regions for Dedekind zeta functions*, arXiv:1106.1868v1](https://arxiv.org/pdf/1106.1868v1), printed p.4, equation (2.2), fixes

$$
\kappa_S=\frac1{\sqrt5},\qquad
\sigma_1(\sigma)=\frac{1+\sqrt{1+4\sigma^2}}2.
$$

The constant $\kappa_S$ is distinct from the Mertens constant $\kappa=-\gamma+C_{\rm odd}$. The definition on printed p.5 and Lemma 2.1, equation (2.15), printed p.8, give

$$
F_K(s,z)=\Re\left(\frac1{s-z}+\frac1{s-1+\overline z}\right),\qquad
F_K(\sigma+it,z)\ge\kappa_S F_K(\sigma_1(\sigma)+it,z)
\quad(0<\Re z<1). \tag{10}
$$

The source's standing range $1<\sigma<1.15$ suffices for the limit used here. Equation (2.15) has no requirement $\Im z=t$; that condition belongs to the separate equation (2.16), which is not used. Kadiri attributes the lemma to Stechkin, *Zeros of the Riemann zeta-function*, Mat. Zametki 8 (1970), 419–429, English translation Math. Notes 8, 706–711. The inspected Kadiri PDF has SHA-256 `8c20f3fc7b27d080e97b1304bcf95f54cbf5905fba59fbf1a3f0dc4d3e78d368`. This is a source application of a published inequality, not a new zero-comparison theorem or a certification of either source's proof.

Write $Q_\sigma(t)=\Re(\xi'/\xi)(\sigma+it)$ and $\varphi=(1+\sqrt5)/2$. The reflected zero $1-\overline\rho$ has the same real ordinate $\Im\rho$. Reflection preserves actual multiplicities, so half of the full reflected sum gives $Q_\sigma(t)$ by (3), including zeros on the critical line. Sum (10) using the already supplied absolute convergence. Continuity of the entire-$\xi$ logarithmic derivative on the zero-free line $\Re s=1$, including its removable value at one, then yields

$$
Q_\sigma(t)\ge\kappa_S Q_{\sigma_1(\sigma)}(t),\qquad
Q_1(t)\ge\kappa_S Q_\varphi(t). \tag{11}
$$

The auxiliary golden line is a parameter in the classical Stechkin comparison. Its appearance is not a proved FIB ATOM-to-prime intertwiner. No fixed-width zero-count estimate or new boundary-pairing argument is needed for (11).

To match the actual shifted energy, put $c=\varphi/2<5/4$. The classical [digamma series, DLMF 5.7.6](https://dlmf.nist.gov/5.7.E6), gives, for $c>0$,

$$
G_c(v)=\Re\Psi(c+iv)-\Psi(c)
=\sum_{n\ge0}\frac{v^2}{(n+c)((n+c)^2+v^2)}.
$$

Each summand increases with $v^2$ and decreases with $n+c>0$. Thus

$$
G_{\varphi/2}(\tau)\ge G_{5/4}(\tau/2)=a_*(\tau). \tag{12}
$$

On the auxiliary line, define

$$
R(t)=\Re\left(\frac1{\varphi+it}+\frac1{\varphi-1+it}\right),\qquad
L(t)=\Re\frac{\zeta'}{\zeta}(\varphi+it).
$$

Here $R(t)\ge0$ and $R(0)=\sqrt5$. The absolutely convergent logarithmic derivative of the Euler product, entirely in $\Re s=\varphi>1$, gives

$$
L(t)-L(0)=\sum_{n\ge2}\Lambda(n)n^{-\varphi}(1-\cos(t\log n))\ge0.
$$

Subtract the entire-$\xi$ logarithmic-derivative identity at $t=0$ from the one at $t=2\tau$. This keeps both the rational terms and the Gamma frequency:

$$
\begin{aligned}
2Q_\varphi(2\tau)
&=2Q_\varphi(0)+G_{\varphi/2}(\tau)
+2(R(2\tau)-R(0))+2(L(2\tau)-L(0))\\
&\ge a_*(\tau)+2Q_\varphi(0)-2\sqrt5.
\end{aligned}
$$

Since (3) gives $Q_\varphi(0)\ge0$, equations (11)–(12) and $S(\tau)=Q_1(2\tau)$ imply the pointwise bound

$$
2S(\tau)\ge\kappa_S a_*(\tau)-2. \tag{13}
$$

Pair (13) with the same nonnegative $h=|\widehat g|^2$ and angular measure $d\tau/(2\pi)$. The previously identified energy multiplier and Parseval give

$$
\boxed{\mathcal Z(g)\ge\frac1{\sqrt5}E_*(g)-2\|g\|_2^2.} \tag{14}
$$

Consequently (8), retaining the independent odd and rational energies, gives

$$
\boxed{\epsilon(g)\le\left(1-\frac1{\sqrt5}\right)E_*(g)
+(d_\xi+2)\|g\|_2^2
-\mathcal D_{\rm odd}(g)-\mathcal J(g).} \tag{15}
$$

Dropping the last two terms preserves an upper bound. Equations (14)–(15) hold at paper level for every $g\in C_c^\infty(\mathbb R;\mathbb C)$, with no fixed support, parity, mean or frequency restriction. They strengthen only the upper budget; the two-sided derivative estimate is still available independently. They do not supply the remaining signed primary-prime/pole comparison, an all-test positivity result, Robin's inequality or RH. The parameter application has not been compiled in Lean and is not presented as a new formal declaration.

## Squarefree prime-shift geometry: two printed obstruction gaps

Luca Eliseo Pavesi's sixth-revision preprint, *Prime-shift operators on
Björner's complex of squarefree integers: an exact decomposition of the
Mertens invariant, exact kernel asymptotics, rigorous recovery bounds for
the Guinand–Weil pipeline, and a structural obstruction to the spectral
modification*, is identified by [Zenodo record 22831623](https://doi.org/10.5281/zenodo.22831623),
published 18 September 2026. The inspected PDF has 22 pages, SHA-256
`d08f8f9855ebe3c2a2b1995bc2ff0d6b74a79c42b976d52f54e987dbb8ed5f9c`,
and MD5 matching the publisher record. The locators below use printed
pages. The inspected interfaces are the unsigned shifts in §2.1, p.4;
Proposition 3.4 and Remark 3.5, p.6; the kernel representation in §5.1,
pp.9–10; and the two advertised spectral obstructions in §7, pp.13–14.
No whole-paper proof audit, reproduction of rank or zero computations,
peer-review claim, or Lean verification is supplied.

### The uniform norm premise has a smaller valid range

The source's carrier has orthonormal basis $e_m$ indexed by squarefree
$m\le n$, including $e_1$. Its actual unsigned operations are

$$
T_pe_m=\begin{cases}e_{pm},&p\nmid m,\ pm\le n,\\0,&\text{otherwise},\end{cases}
\qquad
T_p^*e_m=\begin{cases}e_{m/p},&p\mid m,\\0,&\text{otherwise}.\end{cases}
$$

Write $H_n^{\rm sf}=\sum_{p\le n}p^{-s}(T_p+T_p^*)$ for $s>0$.
Proposition 7.1, printed p.13, claims for **$s>1/2$** that

$$
\|H_n^{\rm sf}\|_{\rm op}\le2P(s),\qquad P(s)=\sum_p p^{-s}<\infty.
\tag{S1}
$$

The prime series is finite only for $s>1$. The source's own
Proposition 3.4 uses that correct range; Remark 3.5 explicitly states
$P(s)=\infty$ when $s\le1$. Thus the compact-support argument cannot
use (S1) as a finite uniform budget throughout its printed range.

There is also an actual operator lower bound, rather than merely a
vacuous upper bound. Let $Q_k=\prod_{j=1}^k p_j$ and, for every
$n\ge Q_k$, take the unit vector

$$
u_k=2^{-k/2}\sum_{d\mid Q_k}e_d.
$$

For each $p\mid Q_k$, the operator $T_p+T_p^*$ pairs the divisors
containing $p$ with those not containing it, wholly inside the cutoff.
Its compression to this divisor span fixes $u_k$. For $p\nmid Q_k$,
all nonzero images leave that span and have zero inner product with
$u_k$. Consequently

$$
\langle u_k,H_n^{\rm sf}u_k\rangle
=\sum_{j=1}^k p_j^{-s},\qquad
\|H_n^{\rm sf}\|_{\rm op}\ge\sum_{j=1}^k p_j^{-s}
\quad(n\ge Q_k).
\tag{S2}
$$

Classical divergence of $\sum_p1/p$, and $p^{-s}\ge p^{-1}$ for
$0<s\le1$, show that, for every fixed $0<s\le1$, these norms tend to infinity
as $n\to\infty$. In particular, the claimed uniform norm budget fails
for $1/2<s\le1$. This calculation does not simultaneously diagonalize
the truncated prime shifts; it uses only one supported vector and a
Rayleigh quotient.

For $s>1$, the source's already supplied finite bound remains applicable.
Divergence of the norms for $s\le1$ does **not** decide the support of
a weak limiting empirical measure: a small mass of escaping eigenvalues
can coexist with a compactly supported weak limit. Neither spectral
convergence to zeta zeros nor its general impossibility follows from
(S2).

The projection in the source's (30) is specifically onto
$\ker H_n^{\rm sf}$. Self-adjointness gives $H_n^{\rm sf}P_n=P_nH_n^{\rm sf}=0$,
so $(I-P_n)H_n^{\rm sf}(I-P_n)=H_n^{\rm sf}$. Removing the zero
subspace changes the carrier or the normalization of a spectral measure,
but this displayed compression leaves every nonzero eigenvalue unchanged.
That is different from constructing a new spectral operator.

### The displayed Gaussian prime term vanishes at small width

Proposition 7.4, printed p.13, asserts that the displayed contribution

$$
S(\sigma)=\frac1{8\sigma^5\sqrt\pi}
\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}(\log m)^2
\exp\!\left[-\frac{(\log m)^2}{4\sigma^2}\right]
\tag{S3}
$$

is asymptotic to $1/(8\sigma^3)$ as $\sigma\to0$. This claimed
divergence is incompatible with (S3), including all its prime powers.

For $0<\sigma\le1/4$, split the Gaussian into two equal exponent factors.
The first is at most $\exp[-(\log2)^2/(8\sigma^2)]$; the second is
at most $\exp[-2(\log m)^2]$. The constant

$$
K=\frac1{8\sqrt\pi}\sum_{m\ge2}
\frac{\Lambda(m)}{\sqrt m}(\log m)^2e^{-2(\log m)^2}
$$

is finite. Indeed $\Lambda(m)\le\log m$, and for $m\ge3$,
$\log m>1$ implies $e^{-2(\log m)^2}\le m^{-2}$; the resulting
$(\log m)^3m^{-5/2}$ series converges. Hence the entire positive sum obeys

$$
0\le S(\sigma)\le K\sigma^{-5}
\exp\!\left[-\frac{(\log2)^2}{8\sigma^2}\right]
\longrightarrow0.
\tag{S4}
$$

No numerical prime truncation or PNT estimate is needed for this bound.
The statement that the sum is dominated by $\log m\lesssim\sigma$
does not provide an asymptotic density near zero: once
$\sigma<\log2$, there is no integer $m\ge2$ in that interval.
Other terms of the explicit formula are separate contributions and
cannot supply the claimed divergence of the particular prime sum (S3).
Thus the printed second-moment obstruction cannot be imported through
its asserted small-width asymptotic. This assessment does not certify
or reject every other possible spectral comparison for these operators.

### What remains to connect this geometry to the Robin source

The source's $M(n)=\sum_{m\le n}\mu(m)$ and its squarefree-chain
residual are different arithmetic quantities from
$\psi(x)=\sum_{m\le x}\Lambda(m)$ and the
[same-source Robin integral](../Analytic/polak2026finiterobinca.md).
Its Proposition 5.1 labels its zero expansion formal and displays both
the critical-line parametrization $\rho=1/2+i\gamma$ and weights
$1/\zeta'(\rho)$. Those passages supply no replacement for the already
available actual all-strip, multiplicity-preserving logarithmic-derivative
formula. A uniform extension to all actual zeros, treatment of possible
multiple zeros, and a quantitative transport to the Robin kernel would
be additional obligations.

The first-175-zero exponent fits in the source are reported observations,
not a uniform $n^{-1/2}$ bound over all heights and all zeros. None of
the two corrected obstruction interfaces above supplies a lower bound
for $\sqrt A\log A\,I_\psi(A)$ at the selected integer. The original
signed estimate remains unproved. This is a paper-level source
scope assessment and elementary counterestimate, not an originality
claim or a new Hilbert–Pólya criterion.

## Fixed-table upper allowances at the actual CA inventory

The source's inverse-product theorem, equations `bnd:prod3`–`bnd:prod4`
in [arXiv:2608.01498v1](https://arxiv.org/src/2608.01498v1), supplies

$$
\mathcal M(P):=\prod_{p\le P}(1-p^{-1})^{-1}
\le e^\gamma\log P\left(1+\frac{c}{(\log P)^\ell}\right),
\qquad P\ge x_0\ge2,
$$

where $\ell\in\{1,2,3,4,5\}$ and
$c=\mathcal D'_\ell(x_0)>0$ are fixed after choosing the source row.
The [existing Nicolas comparison](../ArithSums/nicolas2025comparison.md#explicit-comparison-at-the-same-candidate)
already explains why fixed inverse-logarithmic allowances do not reach
the square-root Euler compensation scale. The calculation below applies
that existing obstruction to the particular certificate in
[the complete-inventory continuation, §459](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION_ROBIN_FULL_STOCK.md).
It is an application of existing Euler-factor and PNT estimates, not a new
prime-distribution result, a literature novelty claim, or Lean verification.

Use the actual strict inventory at price $\varepsilon(t)=1/(t\log t)$:

$$
G_p(a)=\sum_{j=0}^ap^{-j},\qquad
r_{p,k}=\frac{\log(G_p(k)/G_p(k-1))}{\log p},\qquad
a_p(t)=\#\{k\ge1:r_{p,k}>\varepsilon(t)\}.
$$

For $t\ge4$, let $P=P(t)$ be its largest support prime and
$N^-(t)=\prod_pp^{a_p(t)}$. The first-layer marginal is decreasing in $p$,
so support consists of all primes through $P$. Put

$$
T(t)=-\sum_{p\le P}\log(1-p^{-a_p(t)-1}).
$$

The standard finite Euler identity is
$\log Z(N^-(t))=\log\mathcal M(P)-T(t)$; this is also the correction
in the [existing full-support core](../Analytic/polak2026finiterobinca.md#directly-reusable-effective-core).
Consequently the continuation's continuous-price attenuation and floor
loss satisfy $\mathcal A_P+\mathcal L_P=T$ on a stable cell. Changing
price inside that cell changes their allocation but leaves their sum
fixed. No improvement of a lower bound for one part can exceed $T$.

Here is a uniform upper estimate at the same actual inventory. For an
active $p$, take $k=a_p(t)+1$. The rejected next layer has
$r_{p,k}\le\varepsilon(t)$, including equality at an event. Since

$$
\log\left(1+\frac1{p+\cdots+p^k}\right)
>\frac1{p+\cdots+p^k+1}\ge\frac1{3p^k},
$$

we obtain

$$
p^{-a_p(t)-1}<\frac{3\log p}{t\log t}.
$$

Every active exponent is at least one, so $u=p^{-a_p-1}\le1/4$ and
$-\log(1-u)\le4u/3$. For $p\le\sqrt t$, each summand is at most $2/t$;
there are at most $\sqrt t$ such primes. For $p>\sqrt t$, bound it by
$4/(3p^2)$ and use the ordinary decreasing integer tail. Thus

$$
0\le T(t)\le\frac2{\sqrt t}
 +\frac43\left(\frac1{\sqrt t}+\frac1t\right)
\le\frac4{\sqrt t}\qquad(t\ge4).
$$

This repeats no CA asymptotic or finite scan: it uses the actual rejected
layer and the same elementary tail comparison as the
[existing Euler inventory estimates, §§93 and 98](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md).
The coarse constant suffices for the method comparison.

The support gap also cannot pay a fixed inverse-logarithmic allowance.
The inequalities

$$
\frac{\log(1+1/p)}{\log p}
>\frac1{(p+1)\log p}>\frac1{t\log t}
\quad(p\le t-1),
$$

and $r_{p,1}<1/(p\log p)\le1/(t\log t)$ for $p\ge t$ show that every
prime at most $t-1$ is active and $P<t$. The unconditional quantitative
PNT supplier already given above implies, for every fixed $J>0$,
$\vartheta(x)=x+O_J(x/(\log x)^J)$. For any fixed $A>0$, apply this
at $t-1$ and $t-1-t/(\log t)^A$, using $J>A$. Their theta difference is
positive for all sufficiently large $t$, so that interval contains an
active prime. It follows that

$$
P=t+O_A\left(\frac{t}{(\log t)^A}\right),\qquad
G(t):=\log\frac{\log t}{\log P}
=O_A((\log t)^{-A-1}).
$$

Each assertion has a threshold depending on its fixed order; no uniform
bound for a growing $A$ or a numeric threshold is asserted. In particular,
for the fixed $\ell$ above, $G(t)=o((\log P)^{-\ell})$.

At a strict stable self-match $t=\log N^-(t)$, the certificate threshold is

$$
\Theta_+(t)=\max\left\{0,
\log\left(1+\frac{c}{(\log P)^\ell}\right)-G(t)\right\}.
$$

Hence

$$
\Theta_+(t)\sim\frac{c}{(\log P)^\ell}>0,\qquad
\frac{T(t)}{\Theta_+(t)}\longrightarrow0.
$$

The proposed $T>\Theta_+$ certificate therefore fails at every sufficiently
large self-match, even with the full exact correction. The smaller floor
certificate cannot pass there either. This tests the sufficient condition
produced by one fixed positive source allowance, not the sign of the
actual Mertens error or Robin margin. It does not exclude finite-scale
applications, a scale-dependent choice of $x_0$, or a correlated signed
Mertens–size estimate. Those alternatives require their own bounds at the
same actual source; the scalar split by itself provides none.
