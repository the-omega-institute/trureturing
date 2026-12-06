---
slug: brinkley-fickus-jasper-mixon-2026-suntf-problem-43
bibkey: brinkley2026incoherent
doi: 10.48550/arXiv.2610.05302
url: https://arxiv.org/abs/2610.05302v1
triage: theorem
motivation_gids:
  - D5/S3/QuantumBounds/Designs/StratifiedTightFrameTwoFiveThree.result
---

# Eventual existence of stratified unit norm tight frames

## Problem

Brinkley, Fickus, Jasper and Mixon pose Problem 4.3 on printed page 24 of *Incoherent filter banks* (arXiv:2610.05302v1). The mathematical symbols in the question are transcribed in TeX. [Versioned paper](https://arxiv.org/pdf/2610.05302v1#page=24)

> Given $\mathbb F$ to be either $\mathbb R$ or $\mathbb C$ and integers $N\ge D>1$, does there exist a positive integer $R_{\mathbb F}(D,N)$ such that a $\operatorname{SUNTF}_{\mathbb F}(D,N,R)$ exists for any integer $R\ge R_{\mathbb F}(D,N)$?

Definition 3.2 (printed p. 9) gives the same set of $N$ vector labels to each of the $R$ layers. Each layer is a unit norm tight frame in a $D$-dimensional Euclidean space over the chosen field. The mean over layers of the squared absolute inner product is a single nonnegative constant for all distinct pairs of labels. Theorem 4.1(a) (printed p. 21) identifies this constant as the Welch value $(N-D)/(D(N-1))$. [Definitions and Welch identity](https://arxiv.org/pdf/2610.05302v1)

## Motivation

Theorem 4.1(e) constructs a stack of $N!$ layers by relabeling a frame, and Theorem 4.1(d) allows stacks to be concatenated. Problem 4.3 asks for every layer count at or above a threshold. The frozen real $(D,N,R)=(2,5,3)$ construction addresses the separate question in Example 4.4. [Source](https://arxiv.org/pdf/2610.05302v1#page=24)

## Gap

Exhausting a permutation orbit controls its mean at a particular number of layers. The missing step is to realize the same mean with equal weights at every sufficiently large integer count, in each admissible dimension and for both fields. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40737)

## Route

For $N=D$ or $N=D+1$, repeat an orthonormal basis or a normalized regular simplex, respectively. In the half range $D\le N-D$, Givens rotations produce a real unit norm tight frame with $N-D$ labels. Adjoining a basis and connecting the resulting frame to fixed points of generating cross-transpositions gives a compact path-connected family invariant under every relabeling. The centered squared Gram entries sum to zero over each permutation orbit, counted with multiplicity. A finite collection of orbits spans the space of these centered moments. Continuous rounding and the boundary zero theorem yield equal-weight zero sums of exactly $R$ points at every sufficiently large $R$.

In the remaining range after the boundary cases, put $d=N-D$. Then $1<d$ and $2d\le N$. Apply the half-range result in dimension $d$ and take real Naimark complements at the same $R$. Both the off-diagonal squared Gram entries and the Welch value scale by $(d/D)^2$. Entrywise inclusion into $\mathbb C$ preserves the unit norm tight synthesis equations and squared Gram entries. Taking columns gives the vector families in both fields. [Formal proof](../Blueprint/D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.md)

## Falsifier

A negative answer requires a fixed admissible pair and a field with arbitrarily large missing layer counts. A proposed formal resolution must preserve the two dimension inequalities, the position and positivity of the threshold, the exact number of layers and labels, positive tightness against every test vector in every layer, and the shared pair average for all distinct labels.

## Evidence

`D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.result` proves that for every pair of natural numbers $N\ge D>1$ there is one natural number $R_0>0$ such that every $R\ge R_0$ admits both a real and a complex witness. Each witness is indexed by $\mathrm{Fin}\,R\times\mathrm{Fin}\,N$ in the $D$-dimensional coordinate space of its field. Each layer has unit norms and a positive tightness constant for all test vectors. Every distinct label pair has mean squared absolute inner product $(N-D)/(D(N-1))$. Bijections give arbitrary finite label sets of the same sizes, and the positivity conditions put the paper’s integers in the natural-number range. [Exact statement](../Blueprint/D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.md)

## Triage

### What the settlement shows

- **Proved.** `D5/S3/Topology/EqualWeightDesign/Existence.eventual_zero_sum` turns a finite zero-sum spanning list in a bounded path-connected set into zero sums at all sufficiently large sizes. The general result works in the real span of the set, and permits repeated points. In `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.eventual_suntf_of_compact_invariant`, centered permutation orbits supply exactly such a list for the compact invariant frame family, so every required layer count can be realized. [Design theorem](../Blueprint/D5/S3/Topology/EqualWeightDesign/Existence.md) · [Frame application](../Blueprint/D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly.md)
- **Proved.** `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Boundary.exists_suntf_square` and `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Boundary.exists_suntf_real_simplex` give threshold one in the square and simplex cases, with complexification supplying the complex simplex. `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realSUNTF_iff_complement` also gives a fixed-layer equivalence for real complementary positive dimensions. [Boundary constructions](../Blueprint/D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Boundary.md) · [Complement theorem](../Blueprint/D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.md)
- **Proved.** `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.result` supplies eventual existence throughout the question’s range, including the cases outside the prime-power and real parity regimes of Corollary 4.11. That corollary still gives its own explicit prime-power bound. Example 4.4’s specific three-layer question is resolved by the separate frozen construction cited above. [Problem 4.3 and Corollary 4.11](https://arxiv.org/pdf/2610.05302v1#page=31)
- **Literature derivation.** The connectivity of the ordered real frame space and Kane’s equal-weight design theorem give the sufficient bound $\max\{1,(\binom{N}{2}-N-1)N!+1\}$ in the nonboundary range. The $N$ independent row-sum relations give centered moment dimension $M\le\binom{N}{2}-N$. The orbit identity bounds Kane’s asymmetry parameter by $K\le N!-1$. For $M\ge2$, the strict inequality $R>(M-1)(K+1)$ yields the displayed integer bound. Dimension zero gives a constant moment and dimension one gives a zero on a path between opposite signs, so either case permits repetition at every positive count. The Lean result gives an existential threshold in the general case. [Connectivity Theorems 1.1–1.2](https://doi.org/10.1137/16M1068773) · [Kane, Theorem 4](https://doi.org/10.1090/tran/6250) · [Derivation](https://github.com/the-omega-institute/trureturing/issues/40737)
- **Open here.** The least threshold in general and sharper uniform bounds are outside the checked conclusion.

## ASSUMED-UNVERIFIED

The comparison to the printed statement is a clause-by-clause reading of the source. The explicit sufficient bound is a literature derivation without a Lean certificate here. Historical priority outside the sources screened for preregistration remains unverified. [Literature screen](https://github.com/the-omega-institute/trureturing/issues/40737)
