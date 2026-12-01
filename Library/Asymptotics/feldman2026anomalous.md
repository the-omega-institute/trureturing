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
  - D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion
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
The Gosper calculation concerns $1/\sqrt{R_{N_k}}$ and uses
$g(N_k)=\sqrt{R_{N_k}/2}$ as input. Conjecture 4.1 reads as follows,
with the equation numbers of arXiv v1.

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
· [Lean statements and proof](../../Blueprint/D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.md)

## Public formalization and search scope

The arXiv v1 source archive contains `00README.json` and `q2.tex`.
Feldman distributes the Lean development in the separate Zenodo archive
v1.1. The ZIP has Zenodo MD5 `b412fcc500e6e6067d628fdb8c954455`.
Its `RequestProject/Main.lean` matches commit
`bbfb6e1505509624c93bbfccfe687f55e08f973a` byte for byte and has SHA-256
`d53d9286d064bf51b0d0f4262c7b5cc640d4cc5138b231461320c05ccb73ce81`.
[arXiv source archive](https://arxiv.org/src/2607.04077v1)
· [Zenodo v1.1](https://doi.org/10.5281/zenodo.21970026)

The companion paper in the archive labels the Laurent-series pattern a
proposition and reports verification of the first two real floors for
$k\ge3$ in its formal verification section.
[Archived formal verification section](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/paper/paper.tex#L162-L179)
· [Archived formal-series proposition](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/paper/paper.tex#L424-L451)

The live declaration `ZetaPell.prop_gcf` is proved by `prop_gcf3 k hk`.

```lean
theorem prop_gcf (k : ℕ) (hk : 3 ≤ k) :
    let g := Real.sqrt (Rtail (Nidx k).toNat / 2)
    cfPQ g 1 = compPell (2 * k + 1) ∧
    cfPQ g 2 = 2 * compPell (2 * k + 1)
```

Here `Nidx k` is the integer index $(Q_{2k+1}-1)/2$, nonnegative on
the theorem’s range, and `compPell` is the $Q$ recurrence above.
`cfTail` starts at $g(N_k)$ and repeatedly takes the reciprocal of its
fractional part. `cfPQ` takes the integer floor at each step. The
author’s published CI at the pinned commit passed the build with an
axiom audit that includes `ZetaPell.prop_gcf`. The earlier `1 ≤ k`
declaration with `sorry` is in a block comment. The v1.1 proof covers
$k\ge3$ ($N_k\ge119$) and the first two positive-index floors in the
named theorem. The archive's separate tail bounds already suffice for
the two smaller Pell indices by the rational comparisons below.
[Active and commented declarations](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L2014-L2035)
· [Continued-fraction definitions](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L918-L926)
· [Audit source](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/AxiomCheck.lean#L19-L25)
· [Published CI](https://github.com/DavidVFeldman/zeta3-pell-cf/actions/runs/31970503489)

The normalization is where the convergent series enters the real-floor
argument. The archive defines `zeta3` by the real reciprocal-cube series,
defines `Rtail N` as `zeta3 - Ssum N`, and uses `Rtail_eq_tsum` to identify
that difference with the series starting at $N+1$. The half-tail in the
dossier is this shifted series divided by $2$, so its positive square
root is the argument of `cfPQ` in `prop_gcf`. With $t=2N+1$, the same
factor gives the one-step difference $4/(t+1)^3$ in the dossier’s
telescoping proof.
[Archived tail definitions and identity](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L332-L367)
· [Dossier](../../Problems/feldman-2026-zeta-tail-partial-quotients.md)

For $m\ge\max(1,N)$, let $\phi$ be the archive's `phiEM` and put

$$
L_{N,m}=\tfrac12\left(\sum_{j=N+1}^m j^{-3}+\phi(m+1)\right),
\qquad U_{N,m}=L_{N,m}+\frac{6929000}{m^{20}}.
$$

Splitting the tail at $m$ and applying `phiEM_lt_Rtail` and `Rtail_upper`
at $m$ gives $L_{N,m}<g(N)^2\le U_{N,m}$. With $G_t$ the decreasing
squared fractional-linear map in the dossier, exact rational arithmetic gives

| $(N,m)$ | Comparison | Actual prefix |
| --- | --- | --- |
| $(3,5)$ | $G_7(3)<L_{3,5}<U_{3,5}<G_7(2)$ | $[0;7,14,2]$ |
| $(20,20)$ | $G_{41}(13)<L_{20,20}<U_{20,20}<G_{41}(12)$ | $[0;41,82,12]$ |
| $(1,4)$ | $G_3(2)<L_{1,4}<U_{1,4}<G_3(1)$ | $[0;3,6,1]$ |

At $m=N$ the finite sum is empty. For each row, the inequalities put the
third complete quotient strictly between the two integer arguments of $G_t$.
The reciprocal identities for $G_t$ then give the displayed floors. In
particular, Feldman's bounds and the two Pell comparisons, combined with
`prop_gcf` for $k\ge3$, imply both floors for every $k\ge1$. The repository
gives a separate elementary proof with a uniform rational enclosure and floor
window for all $N\ge2$, the $N=1$ case, and a Lean formalization in Mathlib's
continued-fraction stream.
[Definition of $\phi$](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L389-L391)
· [Strict lower bound](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L506-L526)
· [Upper bound](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L669-L688)
· [Floor calculation](../../Problems/feldman-2026-zeta-tail-partial-quotients.md#floor-window)

The bounded literature screen for #36631 found no proof of the full
three-floor statement with the small cases in the arXiv, DataCite and
Crossref results inspected. A targeted zbMATH request timed out.
Publication priority and coverage beyond the inspected sources are
unverified.
[#36631](https://github.com/the-omega-institute/trureturing/issues/36631)
