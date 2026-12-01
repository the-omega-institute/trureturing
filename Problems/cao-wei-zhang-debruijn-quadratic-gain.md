---
slug: cao-wei-zhang-debruijn-quadratic-gain
bibkey: caoweizhang2026debruijn
doi: null
url: https://arxiv.org/pdf/2611.32249v1
triage: theorem
motivation_gids:
  - D5/S1/Words/DeBruijn/PathUnique
---

# A quadratic lower-bound improvement for path-unique de Bruijn subgraphs

## Problem

Let \(\gamma(q,d)\) be the largest edge count of a path-unique subgraph of the directed de Bruijn graph on \(q\) letters and words of length \(d\). Path uniqueness requires at most one walk for every fixed positive length and ordered pair of vertices. For every natural \(d\geq 3\), the preregistered target is
\[
\liminf_{q\to\infty}\frac{\gamma(q,d)}{q^{d+1}}
  \geq \frac{d-1}{d+1}+\frac{1}{4d^2}.
\]

The same bound holds for every \(d\geq 2\).

## Motivation

Section IV-A of Cao, Wei and Zhang, printed p. 7 after Lemma IV.1, asks, “A more interesting question is whether one can obtain an improvement of order \(\Theta(d^{-2})\).” Section V asks specifically for an \(\Omega(d^{-2})\) improvement to the lower bound for general \(d\). Lemma III.2 identifies the normalized limit with \(M(d)\). The quantitative lower-bound target is stated in [issue #36614](https://github.com/the-omega-institute/trureturing/issues/36614).

## Gap

The paper gives the baseline \((d-1)/(d+1)\) and describes an exponentially small improvement. The literature and repository search recorded in issue #36614 supplies the bounded search for a prior quadratic improvement.

## Route

Give each vertex the color determined by its unique maximum. Promote words with an initial maximum below the threshold to a separate highest color. A walk along increasing edges has length at most \(d\), and every coordinate of the walk is determined by a coordinate of its initial or terminal word.

The edges with an interior unique maximum and the edges whose first letter crosses the threshold contribute disjoint power sums. The threshold \(a=q-\lfloor q/(2d)\rfloor\), a bound from telescoping consecutive powers, and Bernoulli's inequality give the baseline plus \(1/(4d^2)\) with error at most \(d/q+1/(2dq)\) for positive \(q\). The finite count is valid for every natural threshold. Above \(q\), the same edges are selected as at threshold \(q\), and the extra term vanishes by natural subtraction.

## Falsifier

A dimension \(d\geq 2\) whose true normalized extremal lower limit lies below the displayed bound would refute the strengthened conclusion. For the construction, two distinct retained walks of equal positive length with matching endpoints would refute path uniqueness.

## Evidence

The graph definitions appear in Definitions I.1 and I.2, p. 2, of the versioned PDF. The source PDF has SHA-256 `378712d7368c456a24409d71b54ee90b8cfd55a9dc7df01746b0e71d86fde190`. The module `D5.S1.Words.DeBruijn.PathUnique` formalizes all-length walk uniqueness, the all-threshold finite edge count, the finite density bound and the lower limit. The edge-word correspondence follows from Mathlib tuple identities for prefix, suffix and appending the last letter.

## Triage

The estimate gives an improvement of order at least \(d^{-2}\) to the lower bound. The size of the actual improvement from the baseline and the exact value of \(M(d)\) remain open here.

## ASSUMED-UNVERIFIED

The literature search has bounded coverage. The identification of \(M(d)\) with the normalized limit is cited from Lemma III.2 of the source. The Lean result proves the lower-limit estimate directly.
