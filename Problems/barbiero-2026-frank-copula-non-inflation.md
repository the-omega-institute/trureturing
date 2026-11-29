---
slug: barbiero-2026-frank-copula-non-inflation
bibkey: barbiero2026frank
doi: 10.1007/s11634-026-00709-1
url: https://doi.org/10.1007/s11634-026-00709-1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/GreathouseLogTwoFloorRefutation
  - D5/S3/Analytic/Probability/UniformCDFConvergence
---

# Barbiero’s Frank copula non-inflation conjecture

## Problem

For uniform latent coordinates `U,V` of a bivariate Frank copula, take
finite, nonempty, strictly increasing interior thresholds on each margin.
Score the categories by consecutive integers starting at one. The conjectured
inequality is `|Corr(Q(U),R(V))| ≤ |Corr(U,V)|`, with population Pearson
correlation on both sides. The right side equals the magnitude of latent
Spearman rho. A threshold tie has probability zero under either uniform margin.
The journal clause appears in §2.2 and in the conclusion.
[Version of Record](https://doi.org/10.1007/s11634-026-00709-1)

## Motivation

The proposed bound would compare the raw population Pearson correlation of
fixed integer-coded ordinal scores with a single latent dependence parameter.
The source proves sign preservation and presents numerical magnitude
comparisons for 2 through 11 categories and latent rho from 0.1 through 0.9
in steps of 0.1.

## Gap

Prior-art coverage is bounded. Genest supplies the latent formula. Beare
studies maximal correlation and mixing. De Baets and De Meyer address
transitivity of winning probabilities. Loginov treats error from assuming
independence and gives a finite covariance identity. The title, DOI and
counterexample searches found no prior settlement in the checked surfaces.
[Preregistration and search scope](https://github.com/the-omega-institute/trureturing/issues/35897)

## Route

For positive `T`, the mixed density is
`T(1−q)ab/(a+b−ab−q)^2`, with `a=exp(−Tu)`, `b=exp(−Tv)` and
`q=exp(−T)`. Its rectangle integrals give the source CDF. The CDF’s upper
edges imply uniform margins. The indicator covariance is `C_T(s,t)−st`.
The latent Pearson correlation is `12∬C_T−3`. The two Debye moments evaluate
this integral, and thirty-two integrated exponential modes bound their
difference. Twelve terms of the logarithm series and an explicit tail bound
enclose the CDF entries.

## Falsifier

Use `T=20 log 2` and the same thresholds in both margins. The fifteen
numerators over 20 are
`2,4,5,6,7,8,9,10,11,12,13,14,15,16,18`. Consecutive scores 1 through 16
have variance `537/20`. Their correlation exceeds `9194/10000`, and the
latent correlation lies strictly between zero and `919/1000`. Hence the
registered signed gap against the absolute latent correlation exceeds
`1/2500`.

## Evidence

The exact-fraction check covers the 225 grid CDF terms, the common marginal
moments, and both strict bounds. A scoped Lean build with pinned Mathlib checks
the density model, covariance identities, Debye comparison and
`result : Not claim`. The result uses `propext`, `Classical.choice` and
`Quot.sound`. The inspector confirms the literal closed negation. The three
public support theorems have validated source registrations. The designated
refutation theorem is exempt from that registration.

| Declaration | Proof content | Consumer |
| --- | --- | --- |
| `H_eq` | A licensed port of the scaled Frank double-integral identity, using the parameter derivative and Fubini | Identifies the latent Pearson correlation with the two Debye moments |
| `finite_debye` | A finite geometric decomposition and integrated exponential remainders | Gives the latent upper bound at the registered parameter |
| `positive_debye` | An integral comparison giving positivity for parameters greater than twelve | Removes the absolute value at the witness |
| `result` | An explicit positive-density law, indicator moments and an exact strict-gap certificate | Resolves the journal’s magnitude clause |

## Triage

**Kernel checked.** The universal magnitude bound is refuted by the registered
16-category witness. The common mass vector is
`(2,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2)/20`.
The covariance sums retain the values of `C_T(s,t)-st` at all threshold pairs
while the variances depend only on the single-coordinate margins. That
weighting can exceed the uniform-integral ratio for the latent coordinates.
The source’s sign theorem and its reported finite experiments concern their
stated scopes.

**Open in this dossier.** Minimal category count, the range of parameters and
thresholds that yield inflation, and the optimal gap remain undetermined.

## ASSUMED-UNVERIFIED

Literature coverage is incomplete. The OpenAlex citation request returned HTTP
429. The search supports the open-problem intake of the journal clause and
leaves priority unestablished.
