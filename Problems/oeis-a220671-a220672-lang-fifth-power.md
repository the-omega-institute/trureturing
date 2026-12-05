---
slug: oeis-a220671-a220672-lang-fifth-power
bibkey: lang2013a220671
doi: null
url: https://oeis.org/history/view?seq=A220671&v=26
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/CassiniFricke.cassini_fricke
---

# Lang's fifth-power Chebyshev conjectures

## Problem

Wolfdieter Lang states the fifth-power conjectures in OEIS A220671 (11 January 2013, revision 26) and its companion A220672 (14 January 2013, revision 13). A220671 says, “The conjecture is that H(2,n,x^2) is an integer polynomial of degree 3*n”. A220672 says, “The conjecture is that h is an integer polynomial of degree 3n in x^2.” Its defining comments also conjecture that the value at \(x^2=-1\) is \(-14\) for all \(n\ge1\). The two clauses form the joint event in preregistration #40213. [A220671](https://oeis.org/history/view?seq=A220671&v=26) · [A220672](https://oeis.org/history/view?seq=A220672&v=13) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40213)

Let \(S_{-1}=0\), \(S_0=1\), and \(S_{j+1}=xS_j-S_{j-1}\) for \(j\ge0\). Write \(y=x^2\), \(C_n(y)=(-1)^nS_{2n}(x)\), and \(P_n(y)=(1-C_n(y))/y\). For each integer \(n\ge1\), the defining expressions in the fraction field of \(\mathbb Z[x]\) are

$$
H_n(y)=\frac{(y-3)(y^2-5y+5)}{P_n(y)^2}
       \sum_{k=0}^n(-1)^k\big(S_{2k-1}(x)/x\big)^5,
\qquad
h_n(y)=H_n(y)+3C_n(y)-8C_n(y)^2-4C_n(y)^3.
$$

1. A220671 asks whether \(H_n\in\mathbb Z[y]\) has degree \(3n\) for every \(n\ge1\). Its product of \(2T_{2j+1}(x/2)/x\) for \(j=0,1,2\) has factors \(1,y-3,y^2-5y+5\).
2. A220672 asks whether \(h_n\in\mathbb Z[y]\) has degree \(3n\) and \(h_n(-1)=-14\) for every \(n\ge1\). The evaluation applies to the resulting polynomial in \(y\).

The \(k=0\) summand is zero. At \(n=0\) the normalized divisor vanishes and the entries assign \(a(0,0)=-14\) separately. The scope is \(m=2\), so the exponent is exactly five. [A220671](https://oeis.org/history/view?seq=A220671&v=26) · [A220672](https://oeis.org/history/view?seq=A220672&v=13)

## Motivation

The fifth-power sum tests whether a recurrence invariant forces two copies of the normalized endpoint factor, with enough control of leading terms to identify the resulting degrees. The frozen Cassini–Fricke identity is a related recurrence invariant for Fibonacci-type Binet sequences. [CassiniFricke.lean](../D5/S1/Recurrence/CassiniFricke.lean)

## Gap

Tier 1. The 2013 OEIS entries label the uniform coefficient claims as conjectural and exhibit five initial rows. The preregistration checked the OEIS histories and normalization links, Is It Solved by both IDs and Chebyshev/Melham terms, Crossref by ID and alternate terms, MathOverflow for A220672, and repository source, issue and PR searches. That search found no prior exact resolution. Ozeki and Prodinger treat Fibonacci-number sums. Wang and Zhang's Theorem 2(D) gives a related expression for odd powers of even-indexed Fibonacci polynomials, and Corollary 2 gives one endpoint-minus-one factor. The joint target requires the signed Chebyshev normalization, the squared divisor, both exact degrees and the evaluation. [Preregistration and search scope](https://github.com/the-omega-institute/trureturing/issues/40213) · [Ozeki](https://www.fq.math.ca/Papers1/46_47-2/Ozeki.pdf) · [Prodinger](https://www.fq.math.ca/Papers1/46_47-3/Prodinger.pdf) · [Wang and Zhang](https://rms.unibuc.ro/bulletin/pdf/55-1/Nlw.pdf)

## Route

Set \(W_k(y)=(-1)^{k+1}S_{2k-1}(x)/x\). Its recurrence is \(W_{k+2}=(2-y)W_{k+1}-W_k\) with \(W_0=0\), \(W_1=1\). Write \(C_k=W_{k+1}-W_k\). The recurrence and its determinant identity give

$$
C_{k+1}-C_k=-yW_{k+1},\qquad
C_{k+1}C_k=1-yW_{k+1}^2 .
$$

For \(Q(z)=(y-3)z^5-5(y-2)z^3+(10y-15)z\), the consecutive difference is \(-y^3(y-3)(y^2-5y+5)W_{k+1}^5\). Summing from \(C_0=1\) gives \(Q(C_n)-Q(1)\). The factorization

$$
Q(z)-Q(1)=(z-1)^2\big[y(z^3+2z^2-2z-6)-(z-1)(3z^2+9z+8)\big]
$$

and \(C_n-1=-yP_n\) give the squared-divisor identity after cancellation of \(y^3\) in \(\mathbb Z[y]\). In particular,

$$
\begin{aligned}
H_n&=C_n^3+2C_n^2-2C_n-6+P_n(3C_n^2+9C_n+8),\\
h_n&=-14+(y+1)P_n(3C_n^2+9C_n+8).
\end{aligned}
$$

The recurrence gives \(C_n(0)=1\) and \(\deg C_n=n\), so \(\deg P_n=n-1\) and \(P_n\ne0\) for \(n\ge1\). The leading cubic has no cancellation in \(H_n\). The product in \(h_n\) has degree \(1+(n-1)+2n=3n\).

## Falsifier

An exact positive index with a zero normalized divisor in the fraction field, a quotient outside \(\mathbb Z[y]\), a degree different from \(3n\) in either clause, or \(h_n(-1)\ne-14\) would defeat the joint assertion. A disagreement with the separately printed Fibonacci denominator concerns that formula.

## Evidence

The compiled theorem `D5/S3/Arith/Recurrence/ChebyshevLang.lang_fifth_power` proves the simultaneous existence of \(H,h\in\mathbb Z[y]\), both exact degrees, the value \(h(-1)=-14\), the two defining identities after composition with \(x^2\), and \(P_n\ne0\) in the fraction field. The formal proof uses the pinned Mathlib Chebyshev \(S\) recurrence and polynomial APIs. The source-specific Reg registration binds the signed endpoint with the positive-index telescope. [Lean theorem](../D5/S3/Arith/Recurrence/ChebyshevLang.lean) · [Scribe](../Blueprint/D5/S3/Arith/Recurrence/ChebyshevLang.scribe.cs) · [Reg](../Reg/D5/S3/Arith/Recurrence/ChebyshevLang.lean)

## Triage

### What the settlement shows

- **Proved in Lean.** The quintic endpoint difference supplies the squared factor, and \(y+1\) in the correction forces \(h_n(-1)=-14\). Both degrees are sharp across the full positive-index range. [`lang_fifth_power`](../D5/S3/Arith/Recurrence/ChebyshevLang.lean)
- **Derived from the polynomial result.** The recurrence at \(x=i\) gives \(i^{-j}S_j(i)=F_{j+1}\), so \(C_n(-1)=F_{2n+1}\), \(P_n(-1)=F_{2n+1}-1\), and
  \(H_n(-1)=4F_{2n+1}^3+8F_{2n+1}^2-3F_{2n+1}-14\). This gives the companion Fibonacci value from the defining quotient. [Proof and sources](https://github.com/the-omega-institute/trureturing/issues/40213#issuecomment-7433217878)
- **Exact first-row check.** A220671 separately prints \(44\sum_{k=0}^nF_{2k}^5/(1+F_{2n+1})^2\). The defining expression has \((1-F_{2n+1})^2\). At \(n=1\), \(C_1=1-y\), \(P_1=1\) and \(F_3=2\). The defining polynomial yields \(44\) at \(y=-1\), and the printed expression yields \(44/9\). [A220671 note](../Library/RecurrenceAlgebraic/lang2013a220671.md) · [Scribe](../Blueprint/D5/S3/Arith/Recurrence/ChebyshevLang.scribe.cs)
- **Outside the fifth-power settlement.** A220670 poses the broader odd-power problem and displays a different normalization for the general product. [A220670](https://oeis.org/A220670/internal)

### First-freeze binding

The resolution claim belongs to Scribe's `lang-fifth-power` Describe. With the first frozen selector produced by `make deposit GID=D5/S3/Arith/Recurrence/ChebyshevLang.lang_fifth_power`, attach `OpenProblemResolutionClaim(ProblemSlugRef.Create("oeis-a220671-a220672-lang-fifth-power"), ResolutionKind.Proved)` as its `openProblemResolutionClaim`. Re-emit the Blueprint Markdown against that current frozen state and run the scoped Scribe content check. The writer projects one marker for the joint event, with the theorem as its sole member. The claim validator requires that exact current frozen selector.

## ASSUMED-UNVERIFIED

Global literature completeness and priority remain unverified. The general odd-power question is outside the fixed-exponent proof.
