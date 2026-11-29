---
slug: linusson-ozdemir-2025-complement-symmetry
bibkey: linussonozdemir2025kplancherel
doi: 10.48550/arXiv.2512.24346
url: https://arxiv.org/abs/2512.24346v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/KPlancherelComplement
---

# Complement symmetry of the finite k-Plancherel chain

## Problem

Svante Linusson, Alperen Özdemir, *The k-Plancherel Measure and a Finite Markov Chain*, arXiv:2512.24346v1, §3.5, p. 14, Conjecture 1 (Symmetry of complements).

> For all λ ∈ ℛₖ, π(λ) = π(λᶜᵒᵐᵖ).

Here k≥2 and ℛₖ consists of the k-bounded shapes with fewer than k+1−i rows of length i. Complementation takes the multiplicity of length i to k−i minus its original value. The distribution π belongs to the projected chain of §3.3. [Source](https://arxiv.org/pdf/2512.24346v1#page=14)

## Motivation

The conjecture asks how a symmetry of the bounded multiplicities acts on the actual transition-weighted stationary law. The source proves a separate symmetry under k-conjugation.

## Gap

The preregistration records a bounded citation, project and publication search that found no direct proof. It identifies rectangle creation rates as adjacent work. Global literature priority remains unverified. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/35523)

## Route

Let H(λ) be the squarefree coefficient of the k-Schur polynomial divided by |λ|!. The finite-alphabet proof uses an alphabet of sufficient size for each extraction. The signed raising sum computes H by reciprocal factorials and assigns zero to negative factorial indices. The factorial ratio in the raw growth rule cancels by the degree increase of one. Summing over every raw cover in a reduced target fibre gives the projected probability.

Abacus ranks identify projected weak covers with labelled exchanges on cyclic permutations. Removing a rectangle gives its coefficient as the corresponding edge weight. Distinct columns in the same target fibre contribute separately. Complementing the multiplicities reverses the cycle. For each move from λ to μ, reversal gives a move from the complement of μ to the complement of λ and preserves the ordered pair (i,j), with i<j, and its weight.

The one-box Pieri identity gives QH=H for the weighted matrix Q. Rectangle multiplication yields P(λ,μ)=Q(λ,μ)H(μ)/H(λ). Scalar straightening proves H>0 for each bounded shape by induction on its size, with H=1 for the empty shape. The labelled reversal gives Q(λ,μ)=Q(μᶜᵒᵐᵖ,λᶜᵒᵐᵖ). The weight H(λ)H(λᶜᵒᵐᵖ) is stationary. Directed paths propagate equality in the finite maximum argument and give uniqueness after normalization.

## Falsifier

A mismatch of the raw weak-cover fibres, a changed factorial ratio, an omitted parallel edge, a failure of weighted reversal, or a nonpositive coefficient would invalidate the route. The carrier includes every reduced shape at every positive k. At k=1 the carrier is a singleton.

## Evidence

The Lean declaration KPlancherelComplement.real_stationary_law constructs the normalized law, proves it is the unique stationary probability, and proves complement invariance. Its projection uses sourceTransition with every raw cover in the target fibre. Its weight uses sourceCoefficient through liftReduced.

The stationary theorem has a validated source-equivalence binding. The four-slot escape audit for 155 supporting theorems remains unfinished under the repository’s §3.9 exception. [Audit inventory](https://github.com/the-omega-institute/trureturing/issues/35523#issuecomment-7251539773)

## Triage

### What the settlement shows

**Proved.** The normalized complementary coefficient product gives the unique stationary distribution for every positive k. More generally, let Q be a nonnegative kernel on a nonempty finite state space with a positive harmonic function h. If an involution c satisfies the weighted reversal Q(x,y)=Q(c(y),c(x)) and the positive edges of P(x,y)=Q(x,y)h(y)/h(x) connect every ordered pair by directed paths, then the normalized weights h(x)h(c(x)) give the unique stationary probability for P and are invariant under c.

**Proved.** Complementary states have equal individual probabilities and their masses can be read from the same coefficient product. This accounts for the paired values exhibited after Conjecture 1 in the source.

**Open.** The conjectures about individual rectangle creation rates and the proposed common denominators of stationary probabilities are separate.

## ASSUMED-UNVERIFIED

Literature priority beyond the search recorded in the preregistration remains unverified.
