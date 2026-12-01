---
slug: manna-mandal-tura-2026-cgraph-ordinary-distance
bibkey: mannamandaltura2026cographdqdeterminant
doi: null
url: https://arxiv.org/html/2611.06981v1#S14.Thmtheorem6
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SpectralGraph/MandalMannaDQDilworthRefutation.cGraph
  - D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.continuant
---

# The ordinary distance polynomial and integrality of C-graphs

## Problem

Open Problem 14.6 asks to “develop the 𝒞-graph theory of D through the
quotient matrix, including integrality.” Here D uses shortest-path distance
on the native recursive graph. The theorem covers every positive creation
sequence of length at least two, including both length parities, and
the connected one-block case.
[Published question](https://arxiv.org/html/2611.06981v1#S14.Thmtheorem6)

## Motivation

The quotient acts on block-constant vectors and has dimension equal to the
number of creation blocks. The full distance matrix has dimension equal
to the sum of the block sizes. All other factors come from vectors whose
coordinate sum vanishes within each block.

## Gap

The threshold-graph distance polynomial and the complete-split integrality
criterion cover particular families. The C-graph construction also allows
an induced four-cycle from two joined independent blocks. The ordinary
distance question asks for the creation-block quotient across the full
family. [Threshold polynomial](https://doi.org/10.1007/s40314-023-02350-6) ·
[Complete-split criterion](https://arxiv.org/html/2610.22838v1#S13.Thmtheorem7)

## Route

In the recursive C-graph, every new block is independent and joined to all
older vertices upon insertion. Each subsequent complement reverses its
within-block adjacency and its adjacency to all preceding blocks. Thus the
distances on distinct vertices in block i are cᵢ, with cᵢ = 2 if m−i is even
and cᵢ = 1 otherwise. Distances across two blocks equal rⱼ = 3−cⱼ at the
later index j. Every nonempty final block supplies a two-edge path between
any two nonadjacent earlier vertices.

Write αᵢ for the positive block sizes. The quotient of the ordinary
distance matrix on block-constant vectors has diagonal (αᵢ−1)cᵢ and
off-diagonal αⱼ rₘₐₓ₍ᵢ,ⱼ₎. Within block i, vectors with coordinate sum zero
have eigenvalue −cᵢ. Each block contributes αᵢ−1 such local coordinates.
Choosing a representative and using the remaining coordinates as
differences gives a block upper triangular representation. Its determinant
includes both factors when a quotient root equals a local eigenvalue.

The quotient determinant follows by positive column scaling and adjacent
row and column differences. Set bᵢ = (x+cᵢ)/αᵢ−cᵢ,
dᵢ = bᵢ+bᵢ₊₁+2rᵢ₊₁ for i<m, dₘ = bₘ and sᵢ = −bᵢ₊₁−rᵢ₊₁.
The tridiagonal determinant follows K₀ = 1, K₁ = d₁,
Kᵢ = dᵢKᵢ₋₁−sᵢ₋₁²Kᵢ₋₂. Its scaling yields the monic quotient
polynomial P = (∏ᵢαᵢ)Kₘ. The characteristic polynomial of the full
distance matrix is P∏ᵢ(x+cᵢ)^(αᵢ−1).

The distance matrix is real symmetric. A maximum-modulus coordinate
of any eigenvector bounds its eigenvalue in absolute value by the maximum
distance row sum, which is at most B = 2(∑ᵢαᵢ−1). All local roots are
integers. The quotient polynomial is monic of degree m, so its real roots
are integers exactly when it divides ∏ₖ₌₋ᴮᴮ(x−k)^m over the rationals.

Let N = ∑ᵢαᵢ and let Q denote the m×m quotient matrix above. Its entries
are integers of absolute value at most 2N, so P = charpoly(Q) is monic with
integer coefficients. The coefficient of x^(m−k) is a signed sum of
binom(m,k) principal minors of order k, each of absolute value at most
k!(2N)^k. Thus P has polynomial bit length in the binary encoding of the
block sizes. Compute the traces of Q, Q², …, Q^m by successive matrix
multiplication. The entries of Q^k are bounded in absolute value by
(2mN)^k. Newton's identities then recover the coefficients by exact
integer arithmetic, so the total running time is polynomial in that encoding.

Deterministic rational polynomial factorization by Lenstra, Lenstra and
Lovász decides in polynomial time whether every irreducible factor of P
is linear. Every rational root of a monic integer polynomial is an integer,
and the verified local factors already have integer roots. Hence the full
distance spectrum is integral exactly when P factors entirely into linear
factors over the rationals.
[Lenstra–Lenstra–Lovász, *Factoring polynomials with rational coefficients*](https://doi.org/10.1007/BF01457454)

## Falsifier

A positive creation sequence for which the native characteristic polynomial
differs from the proposed product, or for which the integral spectrum
condition disagrees with the bounded rational divisibility test, would
falsify the corresponding clause.

## Evidence

The Lean declaration
`D5/S3/Combinatorics/SpectralGraph/MandalMannaCGraphDistance.registered_result`
joins the native distances, quotient entries, continuant, local factors
and integrality criterion, along with the polynomial and integral spectrum
of every connected one-block graph. The polynomial of C(2,1) is
(x−2)(x+1)², with one quotient and one local contribution to the root −1.
The polynomial of C(2,1,2) is (x³−4x²−10x+4)(x+2)² and has the noninteger
root 3−√7. The connected one-vertex graph has polynomial x.
[Registered statement and checked instances](https://github.com/the-omega-institute/trureturing/issues/37186)

## Triage

- **Proved.** The creation-block quotient continuant and local product give
  the native characteristic polynomial for positive sizes of either parity.
- **Proved.** The quotient divides the bounded integer-root polynomial exactly
  when the full distance spectrum is integral. The connected one-block
  graph has polynomial x and integral spectrum.
- **Corollary.** Standard exact characteristic polynomial computation and
  rational factorization give a deterministic integrality test whose running
  time is polynomial in the binary input length of the block sizes.
- **Further work.** A structural classification of the integral creation
  sequences and a more efficient family-specific algorithm remain possible
  directions.

## ASSUMED-UNVERIFIED

Forward citation coverage of the recent source papers is incomplete.
Publication priority beyond the checked literature remains unverified.
