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

`theorem`. The proposed admission basis is external open-problem resolution. [Issue #35816](https://github.com/the-omega-institute/trureturing/issues/35816)

- **Proved — obstruction.** At every $n=3t+2$ with $t\in\mathbb N$, the residue $m\equiv25\pmod{35}$ makes the printed fourth digit $k+1$, where $k=(6m+95)/35$. If $y$ has the first three printed digits and a fourth complete quotient $w\ge k+1$, the decreasing inverse-quotient map gives $y\le Y_m(k+1)$. Then $F_m(y)\le F_m(Y_m(k+1))<0$, since $F_m$ increases for $y\ge4$. Thus $-y$ cannot be a Q root. The excluded indices defeat every eventual threshold even without the convergence condition.
- **Proved — consequences for the printed formulas.** Immediately after the displays, the paper calls the later large $R$ digit the largest, puts $L$ above $Q$, and gives $35/8$ for the large-$n$ ratio of Q's second digit to its next large digit. In the displays, the later entries for $L$, $R$ and $Q$ grow with coefficients $9/404$, $1/7$ and $6/35$ of $m$, respectively. The displayed $Q$ entry therefore eventually exceeds both others. Dividing the displayed second Q digit $3m/4$ by the printed fourth gives a limit of $35/8$ for those expressions. The exact Q digit formula fails on a cofinal set, so it cannot justify either comparison involving actual Q-root digits or the ratio for an actual branch on the full subsequence. [Journal, Remark 3, p. 6](https://math.colgate.edu/~integers/aa98/aa98.pdf#page=6) · [Preprint v1, Remark 4](https://arxiv.org/src/2511.15133v1)
- **Open here — actual digits and roots.** The comparisons involving actual Q-root digits and the $35/8$ ratio for an actual Q branch remain unresolved here. On $n=3t+2$, the proof leaves open the corrected fourth digit and the existence and uniqueness of a root carrying a corrected prefix. A strict bracket for the candidate digit $k$ would require the other sign $F_m(Y_m(k))>0$. The result also leaves open any corrected eventual Q prefix across the other residue classes, the standalone $L$ prefix and the even-case analogue mentioned in the paper. [Journal, Remark 3, p. 6](https://math.colgate.edu/~integers/aa98/aa98.pdf#page=6)
- **Proved independently — polynomial identity and R refutation.** The paper proves $L_{m+1,o}(x)-R_{m+1,o}(x)=Q_m(x)$ in Theorem 1, equation (7). The leading coefficient of $Q_m(x)$ as a polynomial in $m$ is $x(x+1)(x+4)/4$. Its simple zero at $-4$ accounts for the paper's separate observation of a root near $-4$ for large $m$. The earlier frozen `KimStolarskyEventualPrefixRefutation.result` independently defeats the three-prefix conjunction through the shifted $R$ square. [Journal, pp. 5–7](https://math.colgate.edu/~integers/aa98/aa98.pdf#page=5) · [Earlier three-prefix dossier](kim-stolarsky-eventual-three-prefix-conjecture.md)

## ASSUMED-UNVERIFIED

Worldwide nonduplication and priority remain ASSUMED-UNVERIFIED. The citation and repository screen is bounded as recorded in the preregistration.
