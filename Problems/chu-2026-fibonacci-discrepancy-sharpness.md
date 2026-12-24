---
slug: chu-2026-fibonacci-discrepancy-sharpness
bibkey: chu2026mstd
doi: 10.48550/arXiv.2612.25432
url: https://arxiv.org/abs/2612.25432v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.result
---

# Sharpness of Chu's Fibonacci discrepancy bound

## Problem

Question 3.3 asks “Is $\beta(F)=1-\alpha_0$?” Here $F=\{0,1,2,3,5,8,\ldots\}$ and
$$
\beta(F)=\inf_{(A_n)}\liminf_{n\to\infty}\frac{|A_n\setminus F|}{|A_n|}.
$$
The infimum ranges over all sequences of nonempty finite integer sets with $|A_n+A_n|>|A_n-A_n|$ for every $n$ and $|A_n|\to\infty$. The number $\alpha_0$ is the unique root in $(0,1)$ of $\alpha_0^2(2-\alpha_0)=1/2$. [Question 3.3, p. 23](https://arxiv.org/pdf/2612.25432v1#page=23) · [Root, p. 22](https://arxiv.org/pdf/2612.25432v1#page=22)

## Motivation

Theorem 1.4 gives $\beta(F)\ge1-\alpha_0$. The resolution proves that this lower bound is strict over the full sequence domain. [Theorem 1.4](https://arxiv.org/pdf/2612.25432v1#page=4) · [Preregistration #45055](https://github.com/the-omega-institute/trureturing/issues/45055)

## Gap

The sharpness clause is a yes/no question within Question 3.3. The exact value of $\beta(F)$, whether the improved bound is sharp, and the fixed-wildcard extremum and growth in Question 3.4 remain outside this resolution. [Questions 3.3 and 3.4](https://arxiv.org/pdf/2612.25432v1#page=23)

## Route

For each set $A$, put $B=A\cap(F\setminus\{0\})$, $W=A\setminus B$, $m=|B|$, $r=|W|$, and $k=m+r$. For $x\in W$, let $T_x=(x-B)\setminus(B-B)$. The sum of $|T_x|$ is at least $rm-56r-25m$. The ordered off-diagonal overlap sum is at most $r(r-1)+\sqrt{8r^3}$. Swapping the two entries shows that the unordered sum is half the ordered one. Second-order inclusion–exclusion and $|B-B|\ge m^2-3m$ give
$$
|A-A|\ge m^2+rm-\frac{r(r-1)}2-28m-56r-\frac{\sqrt{8r^3}}2.
$$
For nonempty MSTD sets, comparison with $|A+A|\le k(k+1)/2$ gives $2<(1+r/k)^2+113/k+4/\sqrt{k}$. The difference between $r/k$ and $|A\setminus F|/k$ is $1/k$ when $0\in A$ and zero otherwise. The errors vanish along every admissible sequence, giving $\beta(F)\ge\sqrt 2-1$.

Chu's eight-element example yields an admissible sequence by base-29 digit products, with $8^{n+1}$ elements, $26^{n+1}$ sums and $25^{n+1}$ differences. Thus the real infimum is over an inhabited, bounded set of limit inferiors. On $[0,1]$, the function $t^2(2-t)$ is strictly increasing. Its value at $2-\sqrt2$ is $6\sqrt2-8<1/2$, so $1-\alpha_0<\sqrt2-1$. [Example 1.1](https://arxiv.org/pdf/2612.25432v1#page=2) · [Appendix B](https://arxiv.org/pdf/2612.25432v1#page=31)

## Falsifier

The proof requires the uniform first-moment and off-diagonal overlap bounds on signed integer inputs, the factor of two from reversing distinct ordered pairs, the exact zero correction, and an inhabited sequence domain. The proposed equality would require the infimum to be strictly below $\sqrt2-1$, contradicting the bound for every sequence.

## Evidence

The Lean declaration `D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciSharpness.result` proves the negation of the published equality. Its proof establishes the strict comparison by the stronger lower bound. The formal sequence condition includes nonemptiness and strict sum dominance at every index and divergence of cardinalities. [Pinned Library source](https://arxiv.org/abs/2612.25432v1)

## Triage

- **Proved.** $\beta(F)\ge\sqrt2-1>1-\alpha_0$. The unordered pair estimate preserves the singleton total in the union bound.
- **Proved.** Chu’s lower bound from Theorem 1.4 holds and is strictly improvable for the same Fibonacci set and sequence class.
- **Unresolved here.** The exact infimum, a sequence approaching the improved bound, and the questions about $M(r)$ remain undetermined by this argument. [Scope of the two questions](https://arxiv.org/pdf/2612.25432v1#page=23)

## ASSUMED-UNVERIFIED

Publication priority and literature completeness remain unverified. The bounded arXiv topic and title searches and the repository searches recorded in the preregistration found no prior settlement of the equality. The related earlier paper excludes MSTD sets consisting entirely of Fibonacci numbers. [Standing evidence](https://github.com/the-omega-institute/trureturing/issues/45055) · [Earlier result](https://arxiv.org/abs/1608.03256v3)
