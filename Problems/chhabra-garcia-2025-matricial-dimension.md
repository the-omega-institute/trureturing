---
slug: chhabra-garcia-2025-matricial-dimension
bibkey: chhabragarcia2025matricialdimensiontwo
doi: 10.48550/arXiv.2506.11554
url: https://arxiv.org/abs/2506.11554v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/ChhabraGarciaMatricialDimensionThree.matricial_dimension_eq_three
---

# The matricial dimension of ⟨5, 7, 16, 18⟩

## Problem

Chhabra and Garcia ask in Problem 8.2, “Find dimₘₐₜ ⟨5, 7, 16, 18⟩.” The minimum ranges over positive dimensions and rational square matrices. The exponent set includes exactly the nonnegative exponents whose powers have integer entries. Lean represents these sets as additive submonoids of the natural numbers and uses `IsLeast` on the set of positive realizing dimensions. [Part III, v1, pp. 2 and 14](https://arxiv.org/pdf/2506.11554v1#page=14) · [Part IV, Problem 20](https://arxiv.org/pdf/2510.15209v1#page=13)

## Motivation

The published lower bound is three by example (7.1) and Theorems 7.2–7.3. The published upper bound is five by the multiplicity bound. [Part III, v1, p. 14](https://arxiv.org/pdf/2506.11554v1#page=14) · [Research issue #36911](https://github.com/the-omega-institute/trureturing/issues/36911)

## Gap

A rational three-dimensional realization must include every allowed exponent and exclude every gap. A formal minimum also requires excluding realizations of dimensions one and two.

## Route

The cubic is $T^3-9166978601T^2+100836764611T-1331$. In the basis $1,T,T^2$, the basis columns for the lattice of permitted powers are represented by $B=\operatorname{diag}(1,34522712143931,161051)$. For the column companion matrix $C$ of the cubic, the rational witness is $A=B^{-1}CB$.

$$
A=\begin{pmatrix}
0&0&214358881\\
1/34522712143931&0&-833361691/1771561\\
0&214358881&9166978601
\end{pmatrix}.
$$

The Lean proof checks the powers of the literal matrix by sparse rational row multiplication. Through exponent 18 the integral ones are exactly 0, 5, 7, 10, 12, 14, 15, 16, 17 and 18. The allowed exponents contain the four generators. The window 14 through 18 meets every residue modulo 5, so repeated addition of 5 places every exponent at least 14 in the generated submonoid. [Construction on #36911](https://github.com/the-omega-institute/trureturing/issues/36911#issuecomment-7296336934)

For dimension two write $t=\operatorname{tr}M$ and $d=\det M$. When $M^5$ is integral, $d^5$ is an integer, so the rational number $d$ is an integer. The monic equation
$t^5-5dt^3+5d^2t-\operatorname{tr}(M^5)=0$ makes $t$ an integer by the rational root theorem. Reducing the three powers by $M^2=tM-dI$ gives
$$
\begin{aligned}
M^{13}&=uM^5+vM^7+wI,\\
u&=-2t^8+6t^6d+7t^4d^2-18t^2d^3+d^4,\\
v&=3t^6-8t^4d,\\
w&=2t^3d^5+4td^6.
\end{aligned}
$$
Thus integral fifth and seventh powers force an integral thirteenth power. For dimension one the denominator of the fifth power is the fifth power of the original denominator, so integrality of the fifth power already implies integrality of every power.

## Falsifier

Any integral power of the displayed matrix at 1, 2, 3, 4, 6, 8, 9, 11 or 13, or any nonintegral power at a generator, would refute the claimed realization. A smaller realization would have both the fifth and seventh powers integral and the thirteenth power nonintegral.

## Evidence

- `D5/S3/Arith/NumericalSemigroups/ChhabraGarciaMatricialDimensionThree.exponent_semigroup_eq` proves the equality of additive submonoids.
- `D5/S3/Arith/NumericalSemigroups/ChhabraGarciaMatricialDimensionThree.matricial_dimension_eq_three` proves the least positive dimension is three.

## Triage

### What the settlement shows

The sparse companion-matrix realization reaches the published lower bound. Quadratic Cayley–Hamilton explains the obstruction through the specific implication from exponents 5 and 7 to exponent 13, while the cubic witness realizes both positive exponents and omits 13. The result gives a positive answer at dimension three for this semigroup. The classification of all dimension-three realizable semigroups remains Problem 8.4. [Part III, v1, p. 14](https://arxiv.org/pdf/2506.11554v1#page=14)

## ASSUMED-UNVERIFIED

The classification asked for in Problem 8.4 remains open in this dossier. The exact minimum in Problem 8.2 follows from the two Lean theorems above.
