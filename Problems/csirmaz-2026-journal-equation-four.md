---
slug: csirmaz-2026-journal-equation-four
bibkey: csirmaz2026ingletonstability
doi: 10.3390/math14163015
url: https://doi.org/10.3390/math14163015
triage: theorem
motivation_gids:
  - D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_almostEntropic_base
  - D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_discrete
---

# Csirmaz's journal equation (4)

## Problem

In §6, p. 11 of *Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach*, Laszlo Csirmaz asks for “the formal inductive proof of (4)” and specifies the uniform range $k\ge 1$. [Journal PDF](https://mdpi-res.com/d_attachment/mathematics/mathematics-14-03015/article_deploy/mathematics-14-03015.pdf#page=11)

Use six labels $x,y,a,b,c,d$ and set $H(\varnothing)=0$. Write $I(p;q\mid W)=H(pW)+H(qW)-H(W)-H(pqW)$, with $I(p;q)=I(p;q\mid\varnothing)$ and concatenation denoting a joint block. Set
$$
\begin{aligned}
G(p,q)&=-I(x;y)+I(x;y\mid p)+I(x;y\mid q)+I(p;q),\\
D(z)&=I(x;z\mid y)+I(y;z\mid x),\\
T&=G(a,b)+G(c,d),\qquad A=D(a),\qquad B=D(b),\\
U&=I(x;y\mid a),\qquad S=T+B,\qquad q_k=2^k-1 .
\end{aligned}
$$
For every natural $k\ge 1$, the printed row is
$$
q_k S+\big((k+1)2^k-1\big)A+(k-1)q_k B+U\ge0 .
$$

The almost-entropic domain is the Euclidean closure of the finite-alphabet entropy vectors on the 63 nonempty subsets at any fixed logarithm base $\beta>1$, with the empty coordinate restored as zero. The discrete domain uses one joint probability mass function $p$ on a sample type $\Omega$ and a readout $f:\Omega\to\prod_\ell F_\ell$, where the alphabet $F_\ell$ may depend on the label. Every marginal has a summable family of real Shannon entropy atoms. The discrete profile uses the positive scale $(\log\beta)^{-1}$ on the natural-log entropies.

## Motivation

This uniform family controls the sum of two Ingleton expressions in terms of the conditional information defects of the auxiliary variables. The paper reports numerical verification at depths $0$ through $9$ and uses the uniform row to motivate a sharper stability estimate. [Journal §6](https://doi.org/10.3390/math14163015)

## Gap

The finite-depth numerical checks leave the induction over unbounded depth. The literature search in the preregistration found no proof of the uniform six-variable journal row within its checked scope. [Preregistration #40669](https://github.com/the-omega-institute/trureturing/issues/40669)

## Route

1. **Finite products.** Construct one product law over the $(x,y)$ marginal. Preserve the $xyab$ and $xycd$ marginals and obtain the necessary conditional independences on active fibers, with null fibers included in the law. In the conditioning block indexed by $(i,j)$, use $i+1$ copies of $a$ and $j$ copies of $b$. Conditional factorization and defect subadditivity bound its cost by $(i+1)A+jB$.
2. **Recurrence.** Apply the two-child minimum inequality and sum with Pascal weights. The intermediate coefficient of $B$ is $(k-1)2^k+1$. Adding $(2^k-k-1)B\ge0$ gives the printed row, whose expanded coefficient of $B$ is $kq_k$.
3. **Closure and discrete laws.** The row is a continuous linear functional at each fixed depth, so its nonnegative halfspace contains the closure of the finite-alphabet profiles. For a single discrete PMF, simultaneous finite coarsenings preserve prescribed marginal atoms. The summable tails bound the lost entropy and give convergence on all 63 nonempty coordinates. Positive scaling gives the result in every fixed base $\beta>1$.

## Falsifier

A coefficient or version mismatch changes the target. At $k=1$ the journal row is $T+3A+B+U\ge0$. At $k=0$ the printed expression reduces to $U$, and the two resolution theorems quantify over $k\ge1$. In arXiv v1, $S=T+A-B$. After expansion the journal left side exceeds the v1 left side by $kA+(q_k-k)B$. The stronger arXiv v1 row and the journal's separate adaptation of the original Theorem 2 proof using $a\leftrightarrow b$ remain open. [arXiv v1 §VI](https://arxiv.org/pdf/2607.16773v1#page=6)

## Evidence

The resolution binds the two public endpoints journal_four_almostEntropic_base and journal_four_discrete. Both use the standard axioms Classical.choice, Quot.sound, and propext. The 16 escape registrations remain open under the linked §3.9 exception. [Lean source](../D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.lean) · [Blueprint](../Blueprint/D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.md) · [Registration issue #40696](https://github.com/the-omega-institute/trureturing/issues/40696)

## Triage

Tier 1 theorem. The published question is the positive-depth journal equation (4) in §6. The resolution uses the external open-problem basis of CLAUDE.md §3.2. [Preregistration #40669](https://github.com/the-omega-institute/trureturing/issues/40669)

- **Proved (uniform row).** The common conditional product supplies the root and both child transports in one law. The two-child minimum cancels intermediate diagonals when summed with Pascal weights. The intermediate row has coefficient $(k-1)2^k+1$ on $B$, and the proved slack $(2^k-k-1)B\ge0$ gives the printed coefficient. The closure and discrete endpoints in Evidence carry this conclusion over arbitrary finite alphabet sizes and to summable discrete marginal entropies.
- **Proved application (scoped Lean check).** For $M=I(x;y)>0$, $0<\epsilon\le1/2$ and the single shared budget $A+B\le\epsilon M$, the uniform row implies
  $$
  T\ge-\big(\lceil\log_2(1/\epsilon)\rceil+5\big)\epsilon M.
  $$
  Indeed, Shannon nonnegativity gives $A,B\ge0$ and $U=M+A-I(xy;a)\le M+A$. Dividing the expanded row by $q_k$ for $k\ge1$ gives
  $$
  T\ge-(k+1)A-kB-\frac{kA+U}{q_k}.
  $$
  Take $k=\lceil\log_2(1/\epsilon)\rceil$. Then $q_k\ge 1/(2\epsilon)$ and $q_k\ge k$. Hence $(k+1)A+kB\le(k+1)\epsilon M$, $kA/q_k\le A\le\epsilon M$, and $U/q_k\le2\epsilon(M+A)\le3\epsilon M$. The total is at most $(k+5)\epsilon M$.

  The Stage A job-local Lean application `stability_application` checks this inequality for an `AlmostEntropic` profile at each fixed base $\beta>1$, with zero empty entropy and Euclidean closure in the 63 nonempty coordinates. Its discrete example applies the same result to $(\log\beta)^{-1}\cdot\mathrm{discreteProfile}(p,f)$ via `discreteProfile_almostEntropic`, for one PMF $p$, a readout into the six label-dependent alphabets and summable real Shannon atoms in every marginal. The exact application compiled with standard axioms Classical.choice, Quot.sound and propext. The application is transient scoped evidence associated with #40669. The published theorem members are the two uniform row endpoints. [Preregistered application and endpoint hypotheses](https://github.com/the-omega-institute/trureturing/issues/40669)

- **Proved consequence and literature scope.** In the common-budget regime this bound has scale $\epsilon\log(1/\epsilon)$, compared with the square-root scale obtained from Theorem 2 by taking $n=\lfloor\epsilon^{-1/2}\rfloor$ for sufficiently small $\epsilon$. Theorem 2's separate hypotheses $A\le M/n^2$ and $B\le M/n$ permit a larger $B$ and give the paper's bound $5M/n$ in that regime. Tightness of the new bound is unresolved. [Journal Theorem 2 and §6](https://doi.org/10.3390/math14163015)
- **Open.** The stronger arXiv v1 row and the separate swapped Theorem 2 adaptation remain open. All 16 escape registration gaps remain open under the linked exception. [Registration issue #40696](https://github.com/the-omega-institute/trureturing/issues/40696)

## ASSUMED-UNVERIFIED

The literature search in the preregistration was bounded. Historical priority remains unverified.
