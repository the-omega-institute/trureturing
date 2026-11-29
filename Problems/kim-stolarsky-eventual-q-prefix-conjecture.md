---
slug: kim-stolarsky-eventual-q-prefix-conjecture
bibkey: kimstolarsky2026nicomachus
doi: 10.5281/zenodo.21678529
url: https://math.colgate.edu/~integers/aa98/aa98.pdf
triage: theorem
motivation_gids:
  - D5/S1/Depth/ContinuedFractions/KimStolarskyEventualPrefixRefutation.qOdd
  - D5/S1/Depth/ContinuedFractions/KimStolarskyEventualPrefixRefutation.HasPrefix
---

# Kim–Stolarsky's eventual Q-prefix conjecture

## Problem

Seon-Hong Kim and Kenneth B. Stolarsky, *A Balanced Three or More-term Generalization of Nicomachus' Identity*, Integers 26 (2026), A98, Theorem 1 and Remark 3, give the same Q clause as Theorem 1 and Remark 4 (`cfrac5`) of arXiv:2511.15133v1. Its standalone formulation asks whether there exist a sequence $q\colon\mathbb N\to\mathbb R$ and a natural threshold $N\ge1$ with $q_n\to-4$ such that for every $n\ge N$ and $m=10^{2(2n+1)}=10^{4n+2}$, one has $Q_m(q_n)=0$ and $-q_n$ has the printed prefix

$$
\left[4;75\cdot10^{4n},3,\left\lceil\frac{6m+100}{35}\right\rceil,\ldots\right],
\qquad
Q_m(x)=x\sum_{j=0}^{m}(4j+1+jx)((j+1)(j-2)+j^2x)-x^2+x^3.
$$

The successive complete quotients start at $-q_n$ and iterate the inverse fractional part. The four displayed integers are their floors. Each of the first three fractional parts must be nonzero, and the tail after the fourth digit is unrestricted.

## Motivation

The original conjecture requires three simultaneous prefixes. The frozen three-prefix result uses the $R$ clause and leaves the standalone $Q$ clause unresolved. The existing `qOdd`, `parameter`, `qDigits` and `HasPrefix` supply the exact third expression, subsequence, literal digits and floor-and-inverse semantics for this question.

## Gap

Both primary versions give the same printed Q prefix. The literature and repository checks in [issue #35816](https://github.com/the-omega-institute/trureturing/issues/35816) found the earlier conjunction refutation and no standalone Q settlement within the inspected scope.

## Route

Expanding the inclusive sum gives $4Q_m(-y)=-yF_m(y)$, with
$$
F_m(y)=Ay^2-By+C,\quad
A=m^2(m+1)^2+4,\quad B=m(m+1)(5m^2+5m-4)-4,\quad
C=4(m+1)(m+2)(m^2-2m-1).
$$
For $v\ge u\ge4$, the difference is
$(v-u)(A(u+v)-B)$. Here $A>0$ and
$8A-B=3m^4+6m^3+7m^2+4m+36>0$ for $m>0$.

For $n=3t+2$ with $t\ge0$, $m=10^{12t+10}\ge10^{10}$ and $m\equiv25\pmod{35}$. Writing $m=35s+25$ gives $k=(6m+95)/35=6s+7$ and the printed fourth digit $\lceil k+1/7\rceil=k+1$. A candidate with the printed prefix has $y=-q_n>4$ and fourth complete quotient $w\ge k+1$. Reversing the first three steps, with $75\cdot10^{4n}=3m/4$, gives
$$
y=Y_m(w)=4+\frac{12w+4}{D_m(w)},\qquad D_m(w)=(9m+4)w+3m.
$$
The denominator is positive for $w>0$. Cross multiplication gives $Y_m(w)\le Y_m(k+1)$. At $e=k+1$, exact substitution yields
$$
1225D_m(e)^2F_m(Y_m(e))
=-8(226m^4-652409m^3-16489397m^2-22423270m-7856600).
$$
For $m\ge10^6$, the polynomial in parentheses is at least
$m^3(226m-47421676)>0$. Thus $F_m(y)\le F_m(Y_m(e))<0$, contradicting the required root equation.

## Falsifier

For every proposed threshold $N\ge1$, the index $3N+2\ge N$ excludes every real $Q_m$ root with the printed prefix. The argument also excludes the eventual prefix requirement on its own when convergence is dropped.

## Evidence

The source identity and hashes are in the [Library note](../Library/Certificates/kimstolarsky2026nicomachus.md). The designated declaration is
`D5/S1/Depth/ContinuedFractions/KimStolarskyQPrefixRefutation.result`
with literal type `Not claim` for the standalone quantified clause. The scoped Lean report verifies the closed negation and lists `Classical.choice`, `Quot.sound` and `propext` as its axiom closure.

## Triage

`theorem`. The proposed admission basis is external open-problem resolution under [issue #35816](https://github.com/the-omega-institute/trureturing/issues/35816).

- **Proved.** The printed Q prefix fails on the entire $n=3t+2$ progression, independently of the earlier $R$ obstruction.
- **Open here.** A two-endpoint proof for the actual fourth digit would also establish the lower-endpoint sign and root existence. Corrected formulas on the other residue classes, the individual $L$ claim, the even case and the source's later digit comparisons lie outside this result.

## ASSUMED-UNVERIFIED

Worldwide nonduplication and priority remain ASSUMED-UNVERIFIED. The citation and repository screen is bounded as recorded in the preregistration.
