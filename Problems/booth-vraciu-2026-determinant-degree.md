---
slug: booth-vraciu-2026-determinant-degree
bibkey: boothvraciu2026lefschetzmatrices
doi: 10.48550/arXiv.2612.00554
url: https://arxiv.org/abs/2612.00554v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result
---

# Booth–Vraciu Conjecture 3.7 on determinant degree

## Problem

Booth and Vraciu, arXiv:2612.00554v1, Conjecture 3.7, state:

> Let (K, L, a₃) be a triple of integers satisfying the conditions in (12),
> and set δ = L − K. Then the degree of det A⁽ᵋ⁾(t) is
> L² − a₃δ + max{0, δ − K + 2a₃ − 3}.

Equation (12) requires K,a₃≥1 and K+a₃≤L≤2K. In equations (10) and (11),
ε lies in {0, 1} and is fixed independently of the polynomial variable t.
The coefficient field has characteristic zero. Write B(x,k) for the
polynomial x(x−1)⋯(x−k+1)/k! for k≥0 and set B(x,k)=0 for k<0. The
matrix has 2L rows and columns numbered from 1.

| Column | Row | Entry |
| --- | --- | --- |
| j≤2L−a₃ | i≤L | B(t,i−j+K) |
| j≤2L−a₃ | i>L | B(t,j−i+L−K) |
| j=2L−a₃+1+ℓ | i≤L | (−1)^(L−K+i−ℓ) B(t+L−i+ℓ,a₃−1) |
| j=2L−a₃+1+ℓ | i>L | (−1)^(i−K−ℓ+ε) B(2L−i+ℓ,a₃−1) |

Here 0≤ℓ≤a₃−1. [Versioned conjecture](https://arxiv.org/html/2612.00554v1#S3.Thmthrm7.2)

## Motivation

The proposed degree would bound the number of roots of each polynomial
from the fixed-parity construction. The paper's use of the matrix for
the weak Lefschetz property concerns integers t≥L with t congruent to
ε modulo 2. The degree problem concerns the polynomial itself, so its
evaluation points can include smaller integers and both parities of t.

## Gap

The Tier 1 issue records a bounded search of arXiv, Crossref and
MathOverflow for a prior resolution. The search found none in that
scope. [Preregistration #38553](https://github.com/the-omega-institute/trureturing/issues/38553)

## Route

Lean uses rational coefficients, enough to refute the characteristic-zero
claim, and translates each Fin index to the corresponding one-based
coordinate. The inequalities allow the integer parameters to be encoded
as naturals. Matrix entry offsets and the degree formula are formed with
signed arithmetic. Since a₃≤δ≤K<L, the predicted integer degree is
positive. Its conversion to a natural therefore preserves the formula.
The degree equality uses the natural degree over ℚ.

At (K,L,a₃,ε)=(5,10,5,0) the predicted degree is 100−25+7=82. A polynomial
of degree at most 82 has zero 83rd unit forward difference at zero. At every
natural t, Lean identifies the rational evaluation with an integer
determinant and transports the integer determinant to ZMod 1000003.
For each t=0,…,83, the kernel checks the row swaps, triangular product,
unit lower diagonal and signed upper diagonal product. It then checks the
signed binomial sum of the determinant residues and uses the rational
evaluation bridge to derive the contradiction.

## Falsifier

The chosen triple satisfies K+a₃=L=2K and has δ=5. Fixing ε=0, the integer
sum for the 83rd unit forward difference at zero has residue 375536
modulo 1000003. The residue implies that the rational polynomial has
degree at least 83.

## Evidence

The settling declaration
`D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result`
has the literal type `Not claim`. An independent fraction-free integer
evaluation gives the same residue. The Lean proof checks the modular
witness through exact polynomial and integer determinant identities.

## Triage

- **Proved.** The proposed degree is too small at the admissible boundary
  K+a₃=L=2K for ε=0. Any general degree formula must account for a degree
  of at least 83 there.
- **Computed.** The separate integer calculation gives residues 375536
  and 624467 for ε=0 and ε=1, respectively. For each parity the row degree
  bounds i+4 (1≤i≤10) and 20−i (11≤i≤20) sum to 140. The 84th difference
  has degree at most 56 and vanishes at the 57 integers 0 through 56 in
  that calculation, giving degree 83 for both parities. Lean certifies
  only the ε=0 obstruction to degree at most 82.
- **Source results.** Theorem 3.1's nonvanishing statement and Corollary
  4.5's degree formula for a₃=1 concern separate conclusions. The proof
  of Corollary 3.8 uses Theorem 3.1 to obtain eventual WLP. The
  conjectural root bound obtained from the proposed degree cannot be
  inferred from the degree formula on its full stated domain.
- **Open here.** A Lean verification of a corrected general formula and of the range
  where the proposed formula remains valid beyond the known cases.

## ASSUMED-UNVERIFIED

The bounded literature search leaves priority unresolved. The exact-degree
calculation for both parities is supported by the independent integer
verifier. Its degree upper bound and ε=1 case have no Lean verification
in this result.
