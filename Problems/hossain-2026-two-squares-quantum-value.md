---
slug: hossain-2026-two-squares-quantum-value
bibkey: hossain2026outerplanarity
doi: 10.48550/arXiv.2612.00315
url: https://arxiv.org/abs/2612.00315v1
triage: theorem
motivation_gids:
  - D5/S3/QuantumContext/HossainTwoSquares.result
---

# The quantum value of Hossain's two squares at a cut vertex

## Problem

Determine the exact quantum value of the arrangement $H_8$ from
Proposition S11(c) of Tahmeed Hossain, *Outerplanarity decides
all-versus-nothing proofs of contextuality*, arXiv:2612.00315v1. It consists
of the four-cycles $01230$ and $04560$ sharing only vertex $0$.
Section S6 after Proposition S26 states the wider question.

> The exact value of $\Omega_{\mathrm{Q}}$ on outerplanar arrangements without a Hamiltonian cycle of even length is open

The dossier concerns the $H_8$ instance. [Proposition S11(c)](https://arxiv.org/html/2612.00315v1#S2.p17.1) · [Section S6](https://arxiv.org/html/2612.00315v1#Thmstheorem26.p1.1)

## Motivation

The score is the sum of seven signed expected context products. The signs
range independently over plus and minus one subject to product minus one.
The edge observables are bounded self-adjoint involutions, commuting
whenever they meet at a vertex. The quantum value takes the supremum over
all such realizations, complex Hilbert spaces and states.

## Gap

Proposition S11(c) attains $1+3\sqrt3$ and Table SV gives a matching
numerical moment-matrix upper bound. The missing step is an exact upper
bound for arbitrary states, representations and odd signings.
[Table SV](https://arxiv.org/html/2612.00315v1#S9.T5) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/38567)

## Route

Move the sign on each peripheral context into the neighboring edge
observables. The product condition leaves a single negative sign at the
shared vertex. With $t=\sqrt3$, a square satisfies
[
2(a+c-tb)^2+(2c-a-td)^2
=18I-4t(ab+bc+cd)+2tad.
]
The same identity holds for the second square. If $A=ad$ and $B=ps$,
the central correction is the positive combination
$P_{++}+3P_{--}=I-(A+B)/2+AB$ of their commuting joint projections.
Positivity of the state gives the desired upper bound. The six alternating
Pauli directions of Proposition S11(c), with the two repeated
observables, attain the upper bound in a Bell vector state.

## Falsifier

A legitimate realization, state and odd signing scoring above
$1+3\sqrt3$ would disprove the upper bound. Attainment requires the stated
eight edge observables, all commutations, a normalized state and an odd
signing, with the score exactly equal to the proposed endpoint.

## Evidence

The exact attained maximum is
`D5/S3/QuantumContext/HossainTwoSquares.result`. The Lean proof connects
the matrix realization to the Hilbert-space score by a star algebra
equivalence. The shared source note records the primary paper's
definitions and exact locators.

## Triage

### What the settlement shows

Proved by the result above. The seven-context maximum is $1+3\sqrt3$ in
every universe, and two qubits suffice. The proof uses only the two
local square estimates and the joint projection identity at their shared
vertex. No extra commutation between nonincident edges is required.

The paper's Section S6 question for arbitrary outerplanar arrangements
without an even Hamiltonian cycle remains open in this dossier. In
particular, the proof for a symmetric pair of squares supplies no fan
case or general optimality proof for chained-Bell walks.

## ASSUMED-UNVERIFIED

The bounded literature search does not establish worldwide priority.
