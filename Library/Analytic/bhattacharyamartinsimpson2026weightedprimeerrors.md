---
bibkey: bhattacharyamartinsimpson2026weightedprimeerrors
authors: Shubhrajit Bhattacharya; Greg Martin; Reginald M. Simpson
year: 2026
title: Correlations of error terms for weighted prime counting functions
doi: 10.4064/aa250716-6-5
url: https://doi.org/10.4064/aa250716-6-5
claim: Theorem 1.4(b) bounds the difference of reciprocal and standard normalized prime-counting errors using the critical-line property supplied by the frozen riemannHypothesis theorem. The Chebyshev pair identifies the project's positive-time primitive.
strata_touched: []
license: citation-only
triage: anchor
---

# Published weighted-error bound and the actual phase primitive

The inspected primary is the publisher's [72-page Online First PDF](https://www.impan.pl/shop/en/publication/transaction/download/product/116536?download.pdf) of *Acta Arithmetica*, DOI [10.4064/aa250716-6-5](https://doi.org/10.4064/aa250716-6-5). Crossref records online publication on 10 September 2026; the [publisher landing page](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/online/116536/correlations-of-error-terms-for-weighted-prime-counting-functions) gives the authors, title, journal, DOI and pp.1–72. No volume or final paginated issue is asserted. The numbering below was checked in the publisher PDF.

[Classical RH and strict Robin for every integer above 5040](../Zeros/alpoge2026riemann.md#classical-rh-and-robins-inequality) follow from the frozen statements. The estimates below concern the specific method discussed here.

## Unconditional transform suppliers

Lemma 3.10, printed p.20, and Lemma 3.14, printed p.23, give respectively, for $\Re z>1$,

$$
\int_2^\infty\psi(x)x^{-z-1}dx
=-\frac{\zeta'(z)}{z\zeta(z)},\qquad
\int_2^\infty\psi_r(x)x^{-z}dx
=\frac{\zeta'(z)}{(1-z)\zeta(z)}.
$$

Here $\psi_r(x)=\sum_{n\le x}\Lambda(n)/n$. Both counting functions vanish for $1<x<2$, so the lower endpoint can be changed to $1$. These are existing Mellin identities, reused without reproducing their proofs. They do not supply a bound on the signed error.

## Exact conditional quantitative match

Definitions 1.2–1.3 use

$$
E^\psi(x)=\frac{\psi(x)-x}{\sqrt x},\qquad
E^{\psi_r}(x)=\sqrt x\,[\psi_r(x)-\log x+\gamma],
\qquad\beta_\psi=\beta_{\psi_r}=0.
$$

Theorem 1.4(b), printed p.5, applies with [`riemannHypothesis`](../../D5/S3/Zeros/GRH.lean) to give lower and upper asymptotic bounds for the difference of a reciprocal and a standard error, centered at the bias difference, with allowance

$$
w=2+\gamma-\log(4\pi)=0.0461914\ldots.
$$

LI is not needed for these bounds. Remark 1.5 invokes LI additionally for equality of the limiting extrema; that stronger statement is not used here. The theorem's proof on printed p.15 also displays the $\psi,\psi_r$ comparison directly.

The [classical primitive identity](lay2015mertenssignchanges.md) and the [FIB source correspondence](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md), §415, give exactly

$$
\sqrt x\,h(\log x)=E^\psi(x)-E^{\psi_r}(x).
$$

Consequently, direct application of the existing theorem supplies

$$
\limsup_{u\to\infty}e^{u/2}|h(u)|\le w.
$$

The reversal of the source's reciprocal-minus-standard order changes the sign, and the two-sided allowance remains $w$. This is an exact match for the actual primitive, not a new decay theorem. It is asymptotic, with no explicit finite threshold asserted. This paper-level application uses the frozen theorem, so it gives no independent proof of RH.

## The signed Robin tail is an already-published cross-family race

Definition 1.1, printed pp.3–4, distinguishes the prime-power cutoff
$\Pi_r(x)=\sum_{p^k\le x}1/(kp^k)$ from the logarithm of the Euler product
$\pi_\ell(x)=\sum_{p\le x}\sum_{k\ge1}1/(kp^k)$. For the
[project's original signed tail](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md), §87.3,
use $P=\Pi_r$, not $\pi_\ell$. Definition 1.2 then gives directly

$$
E^{\Pi_r}(x)=\sqrt x\log x\,[P(x)-\log\log x-\gamma],
\qquad
\sqrt x\log x\,I_\psi(x)=E^\psi(x)-E^{\Pi_r}(x).
$$

These are parameter substitutions into the existing finite tail identity,
not a new integral or a new RH criterion. Lemma 3.1, printed p.16, supplies
unconditionally

$$
A(x):=E^\psi(x)-E^\theta(x)
=1+O(e^{-c\sqrt{\log x}}),\qquad c>0.
$$

Let $D(x)=E^{\Pi_r}(x)-E^\theta(x)$. Thus the same source data obey

$$
\sqrt x\log x\,I_\psi(x)=A(x)-D(x).
$$

Definition 1.3 gives $\beta_\theta=-1<\beta_{\Pi_r}=0$.
The pair $(\theta,\Pi_r)$ is outside all five excluded pairs in (1.2).
Consequently Theorem 1.6(b), printed p.6, already makes RH equivalent to
an eventual upper bound, or an eventual lower bound, for this $D$.
Since $A\to1$ unconditionally, an eventual finite lower bound for the
normalized original $I_\psi$ is precisely the upper-bound direction of
that published criterion. The project's §92.3 one-sided criterion is
therefore reused; its Landau argument is not reproduced as new work.
The unconditional within-family comparisons in Theorem 1.6(a) and
Lemmas 3.1–3.3 do not provide this cross-family upper bound.

The actual same-price reserve in §87.3 also transports without changing
its meaning. Put $r(x)=\sqrt x\log x\,R(x)$. For the unconstrained
pressure and its original $\lambda_x=1/(x\log x)$, the existing identity
$\Delta(\lambda_x)=I_\psi(x)+R(x)$ says exactly

$$
\Delta(\lambda_x)\ge0
\quad\Longleftrightarrow\quad
D(x)\le A(x)+r(x).
$$

All terms refer to the same real cutoff and actual optimal pressure;
no independently chosen prime or reciprocal extremum is combined here.
The project's §93.2 supplies $r(x)\to2(\sqrt2-1)$ unconditionally.
Theorem 1.4(b) uses the critical-line statement supplied by [`riemannHypothesis`](../../D5/S3/Zeros/GRH.lean) to give $\limsup D(x)\le1+w$.
This is the comparison of §94.5, with
no effective starting threshold. The source's eventual ordering
$E^\theta<E^{\Pi_r}$ is a lower bound on $D$; it must not be used as a
lower bound on $I_\psi=A-D$.

The missing supplier is an unconditional upper comparison for this same
realized $D$ against $A+r$ at all required scales. The transform formulas,
prime-power biases and coordinate correspondence identify that obligation
but do not pay it. No new general criterion, finite verification range,
Lean theorem or proof of Robin/RH is asserted by this source application.

## Suzuki's growing-modulus and fixed-cutoff signs

Suzuki's *On variants of Chebyshev's conjecture* studies half-weighted
Mangoldt sums. The equation numbers below follow arXiv v3 and the
progression-sum form of (29) in the journal correction.
[Suzuki, arXiv:2411.07436v3](https://arxiv.org/pdf/2411.07436v3) ·
[Journal correction](https://doi.org/10.1007/s11139-025-01289-y)

Put

$$
S_\zeta(x)=\sum_{n\le x}\frac{\Lambda(n)}{\sqrt n}\log\frac xn-4\sqrt x.
$$

Theorem 1 makes RH equivalent to eventual $S_\zeta(x)\le0$ for
**every** real $x\ge x_0$, and also to
$S_\zeta(x)/\log x\to-\zeta'(1/2)/\zeta(1/2)$.
Applying [`riemannHypothesis`](../../D5/S3/Zeros/GRH.lean) to these equivalences gives both the eventual sign and the limit for the classical zeta function.

For

$$
S_q(x)=\sum_{\substack{n\le x\\n\equiv1\pmod q}}
 \frac{\Lambda(n)}{\sqrt n}\log\frac xn-
 \frac{4\sqrt x}{\varphi(q)},
$$

write $A_Q(x)=\sum_{q=3}^Q\varphi(q)S_q(x)$ for integer $Q\ge3$ and
real $x>1$. Theorem 7, equation (29), gives, with $Q\ge x$,

$$
A_Q(x)=4\sqrt x\left[\frac{x}{9}(1+o(1))-Q\right]\qquad(x\to\infty).
$$

The paragraph following Theorem 7 asks for negativity of the left-hand
side of (29) or (30) for a large constant $Q\ge3$. For (29), **$Q=138$
gives $A_{138}(x)<0$ for all sufficiently large real $x$**. The next
cutoff gives $A_{139}(x)>0$ for all sufficiently large real $x$, so
eventual negativity cannot hold for every fixed cutoff. The argument
below gives an existential starting threshold for (29).
[Suzuki v3, printed p. 8](https://arxiv.org/pdf/2411.07436v3#page=8)

### The coefficient at fixed cutoff

Use the forward direction of Theorem 6(2) with $\beta=1/2$.
The frozen `LFunction_ne_zero_of_half_lt_re` supplies nonvanishing to
the right of the critical line at the regular points, with the
principal pole at $s=1$ excluded. The frozen
`LFunction_eq_zero_re_of_isPrimitive` puts the nontrivial zeros of the
primitive inducers on the line, and `riemannHypothesis : RiemannHypothesis`
supplies the same property for the conductor-one zeta factor.
[Suzuki v3, printed pp. 6 and 19–20](https://arxiv.org/pdf/2411.07436v3#page=6) ·
[Frozen declarations](../../D5/S3/Zeros/GRH.lean) ·
[Statement definitions](../../D5/S3/Zeros/GRH/Statements.lean) ·
[Freeze record](../../Golden/Frozen/state/D5/S3/Zeros/GRH.lean.json)

For $q\le139$, every nonprincipal character $\chi\bmod q$ is induced by
a primitive character $\chi^*$ of conductor $f\mid q$. Platt's Theorem
7.2 verifies $L(1/2,\chi^*)\ne0$ for primitive characters of modulus at
most $2{,}000{,}000$. Each finite factor in

$$
L(s,\chi)=L(s,\chi^*)\prod_{\substack{p\mid q\\p\nmid f}}
 (1-\chi^*(p)p^{-s})
$$

is nonzero at $s=1/2$ since $|\chi^*(p)|/\sqrt p=1/\sqrt p<1$.
For the principal character, the conductor-one factor is $\zeta$.
The positive alternating sum $\eta(1/2)$ gives
$\zeta(1/2)=\eta(1/2)/(1-\sqrt2)\ne0$, and the same bound applies to
the omitted factors. This supplies the central nonvanishing premise
for all characters in the finite sum.
[Platt, arXiv:1305.3087v1, Theorem 7.2](https://arxiv.org/pdf/1305.3087v1) ·
[Suzuki v3, (45) and Theorem 6(2)](https://arxiv.org/pdf/2411.07436v3)

Multiplying (23) by $\varphi(q)$ and summing over $3\le q\le Q$ gives,
for each fixed $Q\le139$,

$$
\lim_{x\to\infty}\frac{A_Q(x)}{\log x}=b(Q),\qquad
b(Q)=-\sum_{q=3}^Q C(q),\qquad
C(q)=\sum_{\chi\bmod q}\frac{L'}{L}(1/2,\chi).
$$

Equation (79) gives $A_Q(x)=b(Q)\log x+O_Q(1)$. For every primitive
inducer the oscillatory zero sum there is bounded by
$\sum_\rho|\rho-1/2|^{-2}$ because $|x^{\rho-1/2}|=1$.
This series converges by (42) away from the center and discreteness
and central nonvanishing near it.
[Suzuki v3, (23), (42), (73), and (79)](https://arxiv.org/pdf/2411.07436v3)

Conjugation pairs the terms in $C(q)$, so it suffices to sum real parts.
For $f>1$, let $\kappa=(1-\chi^*(-1))/2$ be the parity. The functional
equation for the completion with factor
$(f/\pi)^{(s+\kappa)/2}\Gamma((s+\kappa)/2)$ and conjugation make its
logarithmic derivative at $1/2$ purely imaginary. The digamma values at
$1/4$ and $3/4$ then give

$$
\Re\frac{L'}{L}(1/2,\chi^*)
 =\frac12\left(\log\pi+\gamma+3\log2-\log f
       +\frac\pi2\chi^*(-1)\right).
$$

The same formula at $f=1$ follows from the zeta completion, where
$s(s-1)$ has zero logarithmic derivative at the center. Parity is
preserved by induction, and $\sum_{\chi\bmod q}\chi(-1)=0$ for $q\ge3$
by orthogonality at the nonidentity unit $-1$.
[Suzuki v3, (47), (65), and (66)](https://arxiv.org/pdf/2411.07436v3)

For $p^e\parallel q$, the characters with $v_p(f)\le e-j$ are the
$\varphi(q/p^j)$ lifts from modulus $q/p^j$. Thus the total conductor
deficit at $p$ is $\sum_{j=1}^e\varphi(q/p^j)=\varphi(q)/(p-1)$.
Put $m=q/p^e$ and $d=\operatorname{ord}_m(p)$, with $d=1$ at $m=1$.
The characters omitting the $p$ factor are precisely the lifts from
modulus $m$. The logarithmic derivative of that factor contributes
$\log p\sum_{k\ge1}\psi(p)^k p^{-k/2}$ for each character $\psi\bmod m$.
Orthogonality retains the positive multiples of $d$, so summing the
geometric series gives $\varphi(m)\log p/(p^{d/2}-1)$. Combining these
contributions gives

$$
C(q)=\frac{\varphi(q)}2
\left(\log\pi+\gamma+3\log2-\log q+\sum_{p\mid q}\frac{\log p}{p-1}\right)
+\sum_{p^e\parallel q}\frac{\varphi(q/p^e)\log p}
  {p^{\operatorname{ord}_{q/p^e}(p)/2}-1}.
$$

### Exact finite sign evaluation

The following interval recipe uses rational operations and integer
square roots. Factor each $q=3,\ldots,139$ by trial division. Compute
totients by counting units and each order by successive multiplication
of $p$ starting at $1\bmod m$ until the residue returns to $1\bmod m$.
For the numerical operations, write
$R([a,b])=[\lfloor Ma\rfloor/M,\lceil Mb\rceil/M]$ with $M=10^{30}$.
Use endpoint addition, and round scalar products and positive quotients
with $R$. Reverse endpoints for a negative scalar. For a nonnegative
numerator interval $[a,b]$ and positive denominator interval $[c,d]$,
use $R([a/d,b/c])$.

- For rational $1\le y\le2$, put $t=(y-1)/(y+1)$ and
  $P=2\sum_{k=0}^{31}t^{2k+1}/(2k+1)$. Enclose $\log y$ by
  $R([P,P+2t^{65}/(65(1-t^2))])$ using the geometric tail bound.
  For any argument $z\ge1$, reduce to this interval by writing
  $z=2^j y$ and add $j$ times the enclosure for $\log 2$.
- For $r=5,239$, put $V_r=\sum_{k=0}^{24}(-1)^k/(r^{2k+1}(2k+1))$.
  Enclose $\arctan(1/r)$ by $R([V_r-1/(51r^{51}),V_r])$.
  Use $\pi=16\arctan(1/5)-4\arctan(1/239)$ and apply the logarithm
  bounds at its lower and upper endpoints.
- With $n=256$ and $H_n=\sum_{k=1}^n1/k$, put
  $G=H_n-1/(2n)+1/(12n^2)-1/(120n^4)+1/(252n^6)-1/(240n^8)$.
  Enclose $\gamma$ by $R([G,G+1/(132n^{10})])$ minus the enclosure for
  $\log n$. The digamma remainder on the positive real axis has the
  sign of the first omitted term and is bounded by its magnitude,
  applied here through $\psi(n+1)=\psi(n)+1/n$ and
  $\psi(n+1)=H_n-\gamma$.
  [NIST DLMF, (5.11.2) and §5.11(ii)](https://dlmf.nist.gov/5.11#ii)
- For $N=p^d$ take $h=\lfloor\sqrt{NM^2}\rfloor$ by integer square
  root. Bound $\sqrt N-1$ by $[h/M-1,h/M-1]$ if $h^2=NM^2$ and by
  $[h/M-1,(h+1)/M-1]$ otherwise.

For each $q$ evaluate the displayed formula for $C(q)$ by multiplying
the first bracket by $\varphi(q)/2$ after all its terms are added. For
each term in the second sum divide the $\log p$ interval by the
$\sqrt{p^d}-1$ interval before multiplying by $\varphi(m)$. Start
$B_2=[0,0]$ and accumulate $B_q=B_{q-1}-[C(q)]$, where $[C(q)]$ denotes
the resulting interval. The endpoints below are integers in units of
$10^{-30}$, with $\max_{3\le q\le138}\sup B_q=\sup B_3$.

| $q$ | Lower endpoint of $B_q$ | Upper endpoint of $B_q$ |
| ---: | ---: | ---: |
| 3 | $-4752813243327114928781217464641$ | $-4752813243327114928781217458344$ |
| 138 | $-45452236587626327695792705909706$ | $-45452236587626327695792687609254$ |
| 139 | $29806191906197167060728695005420$ | $29806191906197167060728713740366$ |

In particular every $3\le Q\le138$ has $b(Q)<0$ (the largest upper
endpoint is below $-4.752813243327$), and $b(139)>0$. In each case
$\log x>0$ and the limit has strict sign, giving the stated eventual
signs. This paper-level derivation uses the frozen zero-location
results and Platt's separate central-value theorem. Lean verification
of the forward fixed-modulus limit, the finite central nonvanishing
input, the coefficient identity and the interval calculation remains
open. Equation (30) and the weaker growing-cutoff ranges are outside
this result.

At the existing selected Robin source, the real-cutoff comparison would
use $x=A=\log N$, not $x=N$. Even there the prefix kernel
$n^{-1/2}\log(A/n)$ differs from the original $I_\psi$ tail and its
complete zero coefficient. The inspected interfaces have not supplied
a signed transport to that complete functional with its remainder paid.
The modulus averages do not pay the individual
cross-family bound above or the
complete same-source head-plus-cost requirement in
[the existing heat transport](../Estimation/nicolas2025comparisonsmallermovingcutjoint.md#the-same-source-price-minimum-gives-a-nonnegative-heat-cost).
The original signed Robin estimate remains unproved; no new
criterion, original theorem or Lean verification is claimed.
