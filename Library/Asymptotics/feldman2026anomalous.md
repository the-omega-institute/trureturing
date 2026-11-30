---
bibkey: feldman2026anomalous
authors: David Victor Feldman
year: 2026
title: "Anomalous Partial Quotients in the Continued Fraction of √(ζ(3) − S_N)"
doi: 10.48550/arXiv.2607.04077
url: https://arxiv.org/html/2607.04077v1#S6.I2.i1
claim: "Conjecture 4.1 predicts the first three positive-index partial quotients of the half-tail square root by formal expansion. Section 6.3(1) singles out the actual first two at the Pell indices, starting at k=1."
strata_touched:
  - D5/S1/Depth/ContinuedFractions/GaussInverseStep
  - D5/S1/Recurrence/PellCompanionGcd
license: CC-BY-4.0
triage: anchor
---

# Feldman’s continued fraction of the half-tail square root

## Verified locator

DOI: 10.48550/arXiv.2607.04077

URL: https://arxiv.org/html/2607.04077v1#S6.I2.i1

The arXiv record lists v1. In that version §4.2, Conjecture 4.1 gives equations
(11) and (12), Remark 4.2 specifies the gap in the formal argument, and
§6.3(1) asks about the actual floors. [arXiv record](https://arxiv.org/abs/2607.04077v1)
· [Conjecture 4.1 and Remark 4.2](https://arxiv.org/html/2607.04077v1#S4.Thmtheorem1)

## Source statement and indices

Feldman defines $S_N=\sum_{j=1}^N j^{-3}$ and $R_N=\zeta(3)-S_N$.
Conjecture 4.1 reads as follows, with the equation numbers of v1.

> The formal continued fraction of $g(N)=\sqrt{R_N/2}$ is
>
> $$ g(N)=\Bigl[0;\;2N+1,\;4N+2,\;\Bigl\lfloor\frac{12N+6}{19}\Bigr\rfloor,\;\ldots\Bigr] \tag{11} $$
>
> with quasi-polynomial partial quotients of periods $1,1,19,\ldots$
> In particular, at $N=N_k$:
>
> $$ \operatorname{PQ}_1(g)\big|_{N_k}=2N_k+1=Q_{2k+1},\qquad
>    \operatorname{PQ}_2(g)\big|_{N_k}=4N_k+2=2Q_{2k+1}. \tag{12} $$

[Conjecture 4.1](https://arxiv.org/html/2607.04077v1#S4.Thmtheorem1)

Section 1.1 uses $P_0=0$, $P_1=1$, $P_{j+2}=2P_{j+1}+P_j$ and
“The companion Pell numbers $Q_k=P_k+P_{k-1}$,” listing
$1,1,3,7,17,41,99,239,\ldots$. Thus $Q_0=Q_1=1$ with the same recurrence
and the displayed sum applies at $k\ge1$. The paper sets
$N_k=(Q_{2k+1}-1)/2$ and $M_k=P_{2k+1}$. For the Pell-index claim the
smallest index is $k=1$ ($N_1=3$, $M_1=5$), as Remark 4.2 and §6.3(1)
specify. The next two indices are $N_2=20$ and $N_3=119$.
[§1.1](https://arxiv.org/html/2607.04077v1#S1.SS1)
· [§6.3(1)](https://arxiv.org/html/2607.04077v1#S6.I2.i1)

Section 6.3(1) says that “the uniform Euler–Maclaurin remainder of
Lemma 2.1 does not pin the leading floors at the smallest index
$k=1$ ($M_k=5$), so even the first two quotients
$\operatorname{PQ}_1(g)|_{N_k}=Q_{2k+1}$,
$\operatorname{PQ}_2(g)|_{N_k}=2Q_{2k+1}$ are not proved there. This is the
sole statement of the paper left unproved in the accompanying Lean
formalization (the single `sorry`, declaration `prop_gcf`).”
Equation (11) explicitly concerns a formal continued fraction. Its
interpretation as an actual prefix at **every** positive $N$ fails at
$N=1$, where the actual prefix is $[0;3,6,1]$ and the proposed third floor
is $\lfloor18/19\rfloor=0$. The rational proof in the dossier establishes
the prefix for $N\ge2$ and both identities in (12) for all $k\ge1$.
[§6.3(1)](https://arxiv.org/html/2607.04077v1#S6.I2.i1)
· [Proof and preregistered target](../../Problems/feldman-2026-zeta-tail-partial-quotients.md)

## Public formalization and search scope

The v1 arXiv source archive contains `00README.json` and `q2.tex`, with
no ancillary Lean file. Feldman’s public `zeta3-pell-cf` repository has a
v1.1 archive on Zenodo whose `RequestProject/Main.lean` matches the GitHub
file at commit `bbfb6e1505509624c93bbfccfe687f55e08f973a`. The paper at
that commit recasts Conjecture 4.1 as a proposition about the formal
series, reports the actual first two quotients for $k\ge3$ in its
formalization summary, and omits the v1 item from its open-problems list.
[arXiv source archive](https://arxiv.org/src/2607.04077v1)
· [Zenodo v1.1](https://doi.org/10.5281/zenodo.21970026)
· [Author’s paper source](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/paper/paper.tex)

At the pinned commit the active theorem `ZetaPell.prop_gcf` requires
`3 ≤ k` and invokes `prop_gcf3` for the first two floors of
$\sqrt{R_{N_k}/2}$. The `1 ≤ k` declaration and its `sorry` are in
a block comment. The active theorem leaves $k=1,2$ and the third floor
outside its statement. Inspection covered the five Lean files at that
commit for the target and the matching archived main file. This is a
source reading, with no Lean build or axiom replay.
[Active and commented declarations](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L2009-L2035)

The literature screen for #36631 covered arXiv, DataCite, zbMATH and
Crossref. The author release establishes a restricted result. The
screened sources yielded no later proof of the full three-floor
statement with the small cases. OpenAlex and Semantic Scholar were
rate-limited in the preregistration search. Publication priority and
coverage beyond those sources are unverified.
[#36631](https://github.com/the-omega-institute/trureturing/issues/36631)
