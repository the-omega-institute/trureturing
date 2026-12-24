---
bibkey: fokkinkjoshi2025hiccup
authors: Robbert Fokkink, Gandhar Joshi
year: 2025
title: On Cloitre's hiccup sequences
doi: 10.1007/s11139-025-01305-1
url: https://arxiv.org/abs/2507.16956v4
claim: Section 4 states the Bosma–Dekking–Steiner conjecture for metallic-mean continued-fraction tails, then proposes a two-parameter generalization. Theorem 24 proves one case of that generalization.
strata_touched:
  - D5/S1/Recurrence/Asymptotic/BosmaConjecture20
  - D5/S1/Recurrence/ContinuedFractionTailBeattyRefutation
license: citation-only
triage: anchor
---

# On Cloitre's hiccup sequences

## Verified locator

DOI: 10.1007/s11139-025-01305-1

Source: https://arxiv.org/abs/2507.16956v4

The journal version is The Ramanujan Journal 69, article 40 (2026).

## Source statements

Section 4, pp. 17–18, Equations (11) and (13) and Conjecture 20. For each
positive integer parameter $u$ (the source's $k$), the ordinary continued
fraction starts with $u-1$ and has successive numerators $j^2$ and
denominators $(j+1)u-1$. Its tails satisfy $s_n=un-1+n^2/s_{n+1}$.
The conjecture specifies the unique positive initial value whose forward
recurrence $s_{n+1}=n^2/(s_n-un+1)$ stays positive, and asserts
$\lfloor s_n\rfloor=\lfloor an-(1+a)/(2a-u)\rfloor$ for every $n\ge1$,
where $a=(u+\sqrt{u^2+4})/2$. [Pinned arXiv v4](https://arxiv.org/pdf/2507.16956v4)

Section 4, page 19, after Equation (14):

> We extend the one-parameter family in Equation 11 to the two-parameter family
> $u+v+\mathop{\mathrm K}_{j=1}^{\infty}\frac{j^2}{(j+1)u+v}$, (14)
> for constants u and v. Its tails satisfy $s_n=nu+v+\frac{n^2}{s_{n+1}}$.

> If we assume that $s_n$ converges to $\alpha n+\beta$ with order $O(1/n)$,
> and if we take u to be a natural number, then $\alpha$ is the u-th metallic mean and
> $\beta=\frac{v\alpha^2-\alpha}{\alpha^2+1}$.

> The generalization of Conjecture 20 then says that the rounded down tails of the continued
> fraction give the Beatty sequence with slope $\alpha$ and offset $\beta$.

## Encoding and mathematical boundary

The slope is $(u+\sqrt{u^2+4})/2$, already defined by
`D5.S0.Asymptotics.MetallicFamily.metallicValue`. The offset is real-valued.
Positive tails satisfy the recurrence at every natural index at least one;
the value at zero is unrestricted. The two-parameter rounding assertion
assumes a uniform error bound by one real constant divided by the index.
Floors are integer-valued.

For the one-parameter conjecture, the public theorem
`D5.S1.Recurrence.Asymptotic.BosmaConjecture20.conjecture20` concerns the unique
positive initial value, ordinary finite-truncation limits at all positive
indices, and the Beatty identity for the tails. It also gives eventual
finite-truncation floor equality at each fixed positive index. The ordinary
truncation at depth $k$ from index $n$ ends at $u(n+k)-1$. [Conjecture 20 dossier](../../Problems/bosma-dekking-steiner-conjecture-20.md)

The two-parameter refutation uses $u=2$, $v=1$ and index one. A contraction constructs a
positive tail sequence with strictly positive error of order $1/n$.
The index-one counterexample is the formal scope of that refutation.
Theorem 24 gives the lower Wythoff sequence for partial denominators
$n+1/\varphi$, corresponding to $u=1$ and $v=1/\varphi=\varphi-1$ in (14).

## Literature boundary

The arXiv v4 statement is the target. Completeness of the prior-resolution
screen and the full journal text remain ASSUMED-UNVERIFIED.
