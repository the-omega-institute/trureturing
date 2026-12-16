---
slug: ghosh-schwarzentruber-2026-conjecture-43
bibkey: ghoshschwarzentruber2026counting
doi: 10.48550/arXiv.2610.26187
url: https://arxiv.org/abs/2610.26187v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.result
---

# Full Boolean bias and the majority zero–one law

## Problem

Conjecture 43 of the pinned paper, Appendix B.1, p. 21, asserts that under full Boolean bias the probability sequence of every majority-logic formula converges to zero or one. Majority logic allows atoms and Boolean connectives and restricts counting inequalities to comparisons of two successor counts. Definition 40 says that two Boolean formulas with equal probability must be logically equivalent. [Pinned conjecture](https://arxiv.org/html/2610.26187v1#Thmtheorem43) · [Appendix B, p. 21](https://arxiv.org/pdf/2610.26187v1#page=21)

## Motivation

The Conjecture 38 formalization encodes the paper's counting-modal grammar and truth conditions. For Conjecture 43, the same semantics evaluates formulas on pointed directed graphs with a fixed distinguished vertex. [Sections 3.2–3.3](https://arxiv.org/html/2610.26187v1#S3.SS2) · [Section 4.1](https://arxiv.org/html/2610.26187v1#S4.SS1)

## Gap

Appendix B.1 makes atom truth values independent when defining the Boolean bias condition. The paper leaves the biased graph measure implicit. The product graph law uses Example 42's two atom marginals independently at each vertex, independently of the uniform directed adjacency relation with loops allowed. Section 4.1 also defines a literal uniform count ratio over pointed graphs, which gives uniform valuations. [Issue #44965](https://github.com/the-omega-institute/trureturing/issues/44965)

## Route

Take independent atoms with $\mathbb{P}(p)=1/3$ and $\mathbb{P}(q)=1/5$. Use one independent uniform draw from three choices and one from five choices at each vertex, with truth corresponding to the first choice in each coordinate. The valuation weights in the order $(p,q)$, $(p,\neg q)$, $(\neg p,q)$, $(\neg p,\neg q)$ are $1/15,4/15,2/15,8/15$. The complement of $1/5$ is $4/5$. Example 42 prints $3/5$ for that complement. Every Boolean event is a subset of the four valuations. Its numerator is the binary sum of the selected weights, so all sixteen values $k/15$ for $0\le k\le15$ are distinct. [Definition 40](https://arxiv.org/html/2610.26187v1#Thmtheorem40) · [Example 42](https://arxiv.org/html/2610.26187v1#Thmtheorem42)

Conjoin $p$ with the comparison that the successor count of $q$ is at least the successor count of $q\land\neg q$. The right count is zero and the left count is nonnegative. Thus the formula holds exactly when the distinguished vertex satisfies $p$. At graph order $n\ge1$ in the independent product model, each draw at that vertex has $15^{n-1}$ extensions to the remaining draws and $2^{n^2}$ extensions to the adjacency matrix. Five draws satisfy $p$, giving probability $1/3$. Both atoms occur in the witness, so the literal Section 4.1 count uses four valuations per vertex. Two satisfy $p$, and the same cancellation gives probability $1/2$.

## Falsifier

A restriction forbidding root atoms or fixing the root valuation would alter the scope of this counterexample. The published grammar allows atoms, and Section 4.1 fixes the distinguished vertex while ranging over valuations. In the stated product graph law the witness has limit $1/3$, so uniqueness rules out zero and one.

## Evidence

Lean uses the existing Conjecture 38 grammar, evaluator and finite proportion. The definition `claim` quantifies over every formula in the two-atom majority fragment. In the selected independent product model, its premise is injectivity of the single-vertex event mass and its conclusion requires convergence to an endpoint. The proof of `result : ¬ claim` establishes injectivity by binary expansion, then uses the exact probability at the witness in every positive order.

## Triage

### What the settlement shows

- In the independent product model, the refutation uses a majority comparison whose truth is independent of the directed edges. The root atom retains its marginal at every graph order and all inequivalent Boolean events have distinct probabilities. [Lean result](../D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.lean)
- The literal uniform ratio gives this witness probability $1/2$. Uniform valuations give the distinct events $p$ and $q$ equal masses, so the literal ratio fails the full Boolean bias premise. [Section 4.1](https://arxiv.org/html/2610.26187v1#S4.SS1) · [Definition 40](https://arxiv.org/html/2610.26187v1#Thmtheorem40)
- **Open here.** A zero–one law for a language that excludes unguarded root atoms, or for a model that conditions on the root valuation, would need its own hypotheses and proof. The witness directly concerns Conjecture 43 and leaves Section 4.1's counting definition and the paper's tree probability results applicable in their original scopes.

## ASSUMED-UNVERIFIED

The graph-law correspondence uses the independent product interpretation of the implicit biased measure in Appendix B.1. The formal refutation applies to that law. The preregistration records the bounded literature search and its coverage limits. [Issue #44965](https://github.com/the-omega-institute/trureturing/issues/44965)
