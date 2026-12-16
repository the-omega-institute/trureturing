---
slug: gupta-ferguson-2026-sharp-power-two-labelings
bibkey: guptaferguson2026additiveenergy
doi: 10.48550/arXiv.2610.31807
url: https://arxiv.org/abs/2610.31807v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeComplexityWeakProductRefutation.result
---

# Sharp cyclic labelings at powers of two

## Problem

Gupta, Ferguson, A. Iosevich, J. Iosevich, Tian and Song ask in Question 12.1 of *Additive energy and Fourier complexity of graphs*:

> Can the Boolean constraints in the normal form of Section 4 be replaced by a structural description of all sharp graphs? In particular, what is the classification at powers of two and at orders with several distinct prime divisors?

The power-of-two branch concerns every fixed cyclic labeling of a simple graph of order $2^r$ for $r\ge 1$ with at least one edge. The distinct odd semiprime branch takes every pair of distinct odd primes $p,q$, every simple graph with an edge and every fixed bijection from $\mathbb Z/pq\mathbb Z$ to its vertices. [Question 12.1](https://arxiv.org/html/2610.31807v1#S12.Thmtheorem1)

## Motivation

The Fourier-ratio equality in Definition 3.12 and the directed-edge energy equality in Theorem 3.15 describe the same fixed labelings. The power-of-two restriction permits an explicit description in terms of step sets on each vertex parity and a test at each half-frequency. At distinct odd semiprime orders the Chinese remainder coordinates index four unit orbits. A uniform classification must decide when the signs on different orbits can occur in the Fourier transform of the same Boolean adjacency.

## Gap

The source treats odd prime powers and gives constraints on the Fourier involution. The preregistered literature screen checked the source, its precursor and the multipartite follow-up for the power-of-two classification. Theorem 4.1 and Proposition 4.5 give the sparse, unit-equivariant Fourier support involution. Proposition 4.7 gives the sufficient twisted-difference construction, and Example 4.8 exhibits it at order 15. The distinct odd semiprime branch establishes necessity uniformly in the two primes. [Theorem 4.1](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem1) · [Proposition 4.5](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem5) · [Theorem 4.6](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem6) · [Proposition 4.7](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem7) · [Example 4.8](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem8) · [Preregistration #43491](https://github.com/the-omega-institute/trureturing/issues/43491) · [Preregistration #44990](https://github.com/the-omega-institute/trureturing/issues/44990)

## Route

Unit equivariance gives the two possible signs after reduction modulo half the order. When the reduction changes, each diagonal-frequency fiber contains two points. The zero diagonal cancels their same-parity contribution. In the cross block the difference and sum coordinates run through all pairs of equal parity. On each such parity the Boolean condition makes one kernel sufficient. The two full frequencies above each half-frequency yield the stated scalar tests.

At order $pq$, an active orbit carries a sign on each nonzero CRT coordinate. The zero diagonal forces the sum of coefficients in each fiber of $j\mapsto\tau(j)-j$ to vanish. Singleton active fibers exclude a doubly negative mixed orbit and incompatible negative signs on the axes. With mixed signs $(+,-)$, the remaining possible conflict is a positive second-axis orbit alongside support aligned with $(1,-1)$. The real normalized inverse transform is then $F(d,s)+H(t)$, with $d$ the first-coordinate difference and $s,t$ the second-coordinate sum and difference. For each $d$ the coordinates $s,t$ vary independently because $2$ is invertible modulo $q$. If both functions vary, two ordered values from each give three strictly ordered sums. Boolean adjacency therefore forces $H$ to be constant whenever some slice $F(d,\cdot)$ varies. If every slice is constant, only ordinary differences matter. Swapping the primes handles mixed signs $(-,+)$. This separates the incompatible active signs and yields a single multiplier for the adjacency.

## Falsifier

A sharp cyclic labeling outside the step-set family, a member of the family passing the scalar tests with strictly smaller additive energy than the spectral bound, or a discrepancy in the directed-edge energy normalization would contradict the corresponding equivalence. At order $pq$, a sharp labeling whose adjacency has no single involutive twisted difference, or a labeling of that form with a nonsparse Fourier column, would contradict the semiprime equivalence.

## Evidence

The Lean result takes $r : \mathbb{N}$, a simple graph $G$ with an edge, and a fixed bijection from $\mathbb{Z}/2^{r+1}\mathbb{Z}$ to its vertex type. Write $N=2^{r+1}$ and $H$ for the graph pulled back along this bijection. The result gives two equivalences with the same `PowerOfTwoClassification` of the rational labeled adjacency. One has `Sharp H` on the left, using the literal Fourier ratio of Definition 3.12. The other has `edgeEnergy H = N ^ 2 * ((H.adjMatrix ℕ) ^ 4).trace` on the left. Here `edgeEnergy` counts ordered quadruples of directed edges with equal pair sums.

The proof applies `sharp_iff_spectralEquality` and `edgeEnergy_eq_trace_fourth_iff_columnSparse` from the common Fourier module. The literal normalized Fourier adjacency $FAF^*$ equals the mixed-sign Fourier matrix of the rational labeled adjacency because the two factors of $\sqrt{N}$ multiply to $N$. At $N=2$ the graph is $K_2$. Higher orders allow either same-parity step set to be empty and permit zero Fourier columns. [Classification Scribe](../Blueprint/D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.md) · [Source correspondence Scribe](../Blueprint/D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.md)

At order $N=pq$, write $\pi$ for the fixed bijection and $A$ for the rational adjacency in those labels. The theorem `sharp_iff_twisted_difference` says that $\operatorname{Sharp}(G.\operatorname{comap}\pi)$ holds exactly when there are an involutive unit $a$ and a nonempty set $S\subseteq\mathbb Z/N\mathbb Z$ with
$$
a^2=1,\qquad S=-aS,\qquad S\cap (1-a)(\mathbb Z/N\mathbb Z)=\varnothing,\qquad
G.\operatorname{Adj}(\pi x,\pi y)\ \Longleftrightarrow\ y-ax\in S\quad\text{for all }x,y.
$$
In the forward direction $S=\{z:A(0,z)=1\}$. Symmetry gives $S=-aS$ and the zero diagonal gives the disjointness condition. The condition excludes $a=-1$, since multiplication by $2$ is surjective. In the reverse direction $A(x,y)=A(0,y-ax)$. Changing variables to $y-ax$ in the Fourier sum leaves the character sum over $(aj-i)x$, which vanishes for $i\ne aj$. Column sparsity then gives sharpness. The proof includes disconnected graphs, singular adjacency matrices and zero Fourier columns. [Odd semiprime Scribe](../Blueprint/D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime.md)

## Triage

The fixed-label classification is established at powers of two and at products of two distinct odd primes. The preprint also classifies odd prime powers in Theorem 4.6. [Theorem 4.6](https://arxiv.org/html/2610.31807v1#S4.Thmtheorem6)

## ASSUMED-UNVERIFIED

Question 12.1 still has remaining composite orders, including even orders with an odd prime divisor, odd orders with two distinct prime divisors and a repeated factor, and odd orders with at least three distinct prime divisors. The cited literature screens are bounded to the respective classifications. Forward-citation coverage for the odd semiprime branch was incomplete. [Preregistration #44990](https://github.com/the-omega-institute/trureturing/issues/44990)
