---
slug: bosma-dekking-steiner-conjecture-20
bibkey: fokkinkjoshi2025hiccup
doi: 10.1007/s11139-025-01305-1
url: https://arxiv.org/abs/2507.16956v4
triage: theorem
motivation_gids:
  - D5/S0/Asymptotics/MetallicFamily.metallicValue
  - D5/S1/Recurrence/ContinuedFractionTailBeattyRefutation.IsTail
---

# Bosma–Dekking–Steiner Conjecture 20

## Problem

Fokkink and Joshi, *On Cloitre’s hiccup sequences*, arXiv:2507.16956v4, Section 4, pp. 17–18, reproduce the conjecture of Bosma, Dekking, and Steiner. For each positive integer $u$, let $a=(u+\sqrt{u^2+4})/2$. Conjecture 20 specifies the unique positive initial value $s_1$ for which the forward orbit

$$
s_{n+1}=\frac{n^2}{s_n-un+1}
$$

is positive at all $n\ge1$. It asserts

$$
\lfloor s_n\rfloor=\left\lfloor an-\frac{1+a}{2a-u}\right\rfloor
\qquad(n\ge1).
$$

Equation (11) gives the continued fraction starting at $s_1$ and Equation (13) gives the tail recurrence $s_n=un-1+n^2/s_{n+1}$. The paper uses $k$ for the positive integer parameter. Here $u$ denotes that parameter and $k$ denotes truncation depth. [Pinned arXiv v4](https://arxiv.org/pdf/2507.16956v4) · [Library note](../Library/Asymptotics/fokkinkjoshi2025hiccup.md)

### Statement echo

- The existence and uniqueness clause is $\exists!\,x\in\mathbb R$ with a sequence satisfying $s_1=x$, the forward equality and positivity at every natural index $n\ge1$. The sequence value at zero is unrestricted.
- The backward-tail predicate is the existing `IsTail u (-1)`. The proof converts both ways between this predicate and the positive forward recurrence.
- With `base u n` equal to $un-1$, `ordinaryTruncation u n k` starts at $u(n+k)-1$ and takes $k$ backward steps with numerators $j^2$ at index $j$. At $u=n=1$, depth zero gives $0$ and the depth-one fraction is $1$. The terminal values used as divisors have indices at least two.
- For every positive tail $t$ and fixed $n\ge1$, the theorem proves the integer floor identity and convergence `Tendsto (ordinaryTruncation u n) atTop (𝓝 (t n))`. It also proves that the same floor holds for all sufficiently large $k$ at each fixed $u,n$. This depth threshold is quantified after $u,n$.

## Motivation

An asymptotic bound of order $1/n$ on the difference from the metallic-mean line does not by itself control the floor. The distance to the next integer matters at each index. The preregistration requires uniform rounding for all positive parameters and indices, along with identification of the positive solution with the limits of ordinary truncations. The separate two-parameter counterexample uses $u=2$, $v=1$ in Equation (14), while Equation (11) uses $v=-1$. [Preregistration #44219](https://github.com/the-omega-institute/trureturing/issues/44219) · [Two-parameter issue #18586](https://github.com/the-omega-institute/trureturing/issues/18586)

## Gap

The positive tail must be identified with the ordinary truncation limit, and its error must stay below the gap to the next integer at every positive parameter and index. The targeted repository search recorded in the preregistration found the two-parameter issue and no issue for the exact one-parameter theorem. [Preregistration #44219](https://github.com/the-omega-institute/trureturing/issues/44219)

## Route

Write $D=2a-u$, $c=(a-1)/D$, $x_n=an-(1+a)/D$ and $B_n=c^2/[a(n+c)]$. The backward map at index $n$ takes $[x_{n+1},x_{n+1}+B_{n+1}]$ into $(x_n,x_n+B_n]$. A comparison with a tail seeded by the line contracts at every step by at most $q=1/(ua)<1$. Line-seeded truncations converge by a geometric Cauchy bound. Terminal differences against ordinary truncations and positive solutions grow at most linearly with the terminal index, so $q^k$ sends both differences to zero for fixed $n$. Continuity at the positive limit gives the recurrence. This identifies the limits of all ordinary truncations and every positive solution at all positive indices.

For $m=\lfloor x_n\rfloor+1$, set $\ell=m-(un-1)$. Then $1\le\ell\le n$. The quantity $R=a(m-x_n)=a\ell-n+c$ has conjugate $-\ell/a-n+1-c$, which is negative. Their product is the integer $n(n-1)-\ell(\ell-1)-u\ell n$ plus $u/D^2$. The integer is at most $-1$. Writing $b=1/a$, the magnitude of the conjugate is less than $n(1+b)$, and $c^2(1+b)<1-u/D^2$ follows from $D^2-u-(a-1)^2(1+b)=3+b^2$. Consequently $m-x_n>c^2/(an)\ge B_n$. The positive tail lies strictly between $x_n$ and $m$, giving the predicted floor. Convergence gives eventual membership in the open interval $(\lfloor x_n\rfloor,m)$ and thus eventual equality of the finite floors.

## Falsifier

Two distinct positive initial values for one $u\ge1$, a positive orbit whose value differs from the ordinary truncation limit at a positive index, or a positive tail with a different floor at such an index would contradict the theorem. Arbitrarily deep truncations with a different floor at a fixed positive pair $(u,n)$ would contradict its eventual floor clause.

## Evidence

The settling declaration is `D5.S1.Recurrence.Asymptotic.BosmaConjecture20.conjecture20`. The Scribe source points its uniqueness, floor and convergence claims to this declaration. [Lean source](../D5/S1/Recurrence/Asymptotic/BosmaConjecture20.lean) · [Scribe](../Blueprint/D5/S1/Recurrence/Asymptotic/BosmaConjecture20.scribe.cs)

## Triage

Theorem tier for Conjecture 20 across all positive integers $u,n$ in the one-parameter family $v=-1$. Ordinary truncation convergence and eventual floor agreement hold at each fixed positive pair $(u,n)$.

## ASSUMED-UNVERIFIED

The literature locator is arXiv v4. Agreement with the full journal text and completeness of the priority search remain unverified.
