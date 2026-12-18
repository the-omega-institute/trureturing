---
slug: choudhury-panigrahy-2026-gcd-tensor-lower-bound
bibkey: choudhury2026positivity
doi: 10.1016/j.laa.2025.11.007
url: https://arxiv.org/abs/2506.24053v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result
---

# Choudhury–Panigrahy's GCD tensor determinant lower bound

## Problem

For every $m,n\ge2$ and every ordered set $S=(s_1,\ldots,s_n)$ of
distinct positive integers, Conjecture 1 asserts
$$
\det T_{[S]}\ge\prod_{i=1}^{n}\Phi(s_i)^{(m-1)^{n-1}},
$$
with equality if and only if the set is factor-closed. Definition 1.1
supplies the gcd entries and ordinary Euler totient. Definition 1.7 uses the
resultant of the ordered degree-$(m-1)$ homogeneous contractions.
[Definition 1.1](https://arxiv.org/pdf/2506.24053v2#page=2) ·
[Definition 1.7](https://arxiv.org/pdf/2506.24053v2#page=3) ·
[Conjecture 1](https://arxiv.org/pdf/2506.24053v2#page=10)

## Motivation

At $m=5,n=2$, the ordered pair $(5,7)$ gives the quartics
$F=(x+y)^4+4x^4$ and $G=(x+y)^4+6y^4$. Each mixed gcd is $1$, and the
full diagonal entries are $5$ and $7$. The resultant is $91408$ and
the totient product is $4^4\cdot6^4=331776$. Dimension two is the smallest
dimension in the conjecture.

## Gap

Theorem 1.9 gives equality on factor-closed sets. Conjecture 1 extends
the lower bound to every ordered set of distinct positive integers.
The binary claim fixes $m=5,n=2$. Injectivity of
$s\colon\mathrm{Fin}\,2\to\mathbb N$ expresses distinctness, and every
coordinate is positive. For each positive input $s_i$, the source interval
$1,\ldots,s_i$ and Mathlib's $0,\ldots,s_i-1$ count the same coprime inputs
because the two differing endpoints have the same gcd with $s_i$.
[Theorem 1.9](https://arxiv.org/pdf/2506.24053v2#page=3)

## Route

Grouping the ordered index sums gives the coefficient lists $(1,4,6,4,5)$
and $(7,4,6,4,1)$ for $x^r y^{4-r}$ in increasing $r$. Substitution of
$(X,1)$ yields the polynomials for the fixed-degree Sylvester matrix.
Integer block elimination gives the determinant $91408$. Its real value
follows by coefficient base change, and $91408<331776$ contradicts the bound.

Let $P$ be the literature's normalized universal homogeneous resultant of
two quartics over $\mathbb C$, and let $D$ be the universal fixed-degree
Sylvester determinant in the same ten coefficients. Each nonzero determinant
term takes four coefficients from each block, giving bidegree $(4,4)$.
The projective common-root criterion for $D$ includes the finite chart and
the point $(1,0)$. Hence $D$ vanishes on the zero locus of $P$.
Irreducibility of $P$ and the Nullstellensatz give $P\mid D$. Their equal
bidegrees make the quotient constant, and the common value $1$ on
$(x^4,y^4)$ fixes that constant. Specializing along
$\mathbb R\hookrightarrow\mathbb C$ identifies the real binary value of
Definition 1.7. [Hu et al., Proposition 2.1 and preceding paragraph](https://arxiv.org/pdf/1109.0348v3#page=5)

## Falsifier

Each of the $2^4$ trailing terms must occur in each ordered contraction.
The coefficient ordering, fixed degrees $4,4$ under affine substitution,
and pure-power normalization determine the resultant. The witness must be
injective and positive, and its determinant must be strictly below the
ordinary totient product.

## Evidence

The Lean declaration `D5/S3/Arith/GCDTensor/ChoudhuryPanigrahyGCDTensorRefutation.result`
is the literal negation of the order-five binary lower bound. The certified
instance uses the ordered contractions and carries the integer determinant
to the reals before comparison. Its axiom closure consists of
`propext`, `Classical.choice`, and `Quot.sound`.

## Triage

The order-five binary counterexample refutes the lower-bound clause of
Conjecture 1 and hence the conjecture as stated.
[Registration #45449](https://github.com/the-omega-institute/trureturing/issues/45449)

### What the settlement shows

- **Exact computation.** In Lemma 3.7, the divisor incidence columns for
  $1,5,7$ on $(5,7)$ are $(1,1),(1,0),(0,1)$, with totient weights
  $1,4,6$. The missing divisor $1$ supplies the same positive term
  $(x+y)^4$ to both contractions. The diagonal forms $4x^4$ and $6y^4$
  alone give the product $4^4\cdot6^4=331776$. With the shared term, a
  determinant-one column operation on the fixed-degree Sylvester matrix
  cancels its lower-left $4\times4$ block. The resulting diagonal blocks
  have determinants $91408$ and $1$, so the shared contribution lowers the
  resultant by $240368$ at this witness.
  [Lemma 3.7 and determinant factorization](https://arxiv.org/html/2506.24053v2#S3)
- **Published formulas and equality.** Theorem 1.9 gives equality on every
  factor-closed set. Its square divisor incidence matrix is unit triangular
  when the entries are sorted, which preserves the diagonal totient
  formula. Theorem 3.9 also gives an exact formula on GCD-closed sets with
  the generalized totients of that set. The pair $(5,7)$ satisfies
  neither closure condition since $1$ is absent. The example has strict
  inequality, so the converse equality implication on non-factor-closed
  sets remains undecided by this result. The manuscript introduces
  Conjecture 1 as an extension of Theorem 1.9. Its subsequent formulas
  in Sections 3 and 4 use their own closure hypotheses.
  [Theorem 1.9](https://arxiv.org/html/2506.24053v2#S1.Thmtheorem9) ·
  [Theorem 3.9](https://arxiv.org/html/2506.24053v2#S3.Thmtheorem9) ·
  [Section 4](https://arxiv.org/html/2506.24053v2#S4)
- **Open bounds.** This calculation leaves open which other fixed higher
  orders $m\ge3$ or dimensions $n\ge3$ admit the original ordinary-totient
  lower bound on unrestricted sets. It also leaves open sharp replacement
  lower bounds for sets without closure, including at order five in
  dimension two.
  [Conjecture 1](https://arxiv.org/html/2506.24053v2#Thmconjecture1)

## ASSUMED-UNVERIFIED

The comparison to the literature's resultant uses the external
projective-root and normalization argument in Route. The Lean statement
covers the fixed-degree computation and the strict inequality. Journal
wording, pagination, and publication priority remain unverified.
