---
bibkey: song2026mixedtransfer
authors: Xingkun Song
year: 2026
title: "Perfect state transfer on mixed graphs: complete classes and transfer times"
doi: 10.48550/arXiv.2610.08333
url: https://arxiv.org/abs/2610.08333v1
claim: "Theorem 1.1 characterizes complete normalized transfer-time sets by rational pairwise cosines and gives connected oriented realizations with return phase +1. Question 4 asks about connected regular mixed and connected oriented Cayley realizations."
strata_touched:
  - D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongQuestion4
  - D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSmall
  - D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix
  - D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification
  - D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularRealization
  - D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer
  - D5/S3/Quantum/Dynamics/SongRealization/CosineWeights
  - D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit
  - D5/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates
  - D5/S3/Quantum/Dynamics/SongRealization/WeightedSelection
  - D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer
license: citation-only
triage: anchor
---

# Perfect state transfer on mixed graphs

Song uses the Hermitian adjacency H, with entry +i on a forward-only arc
and −i on its reverse. In an oriented Cayley graph this is H = iA for
the real signed adjacency A. The propagator is U(t) = exp(−itH).
Perfect transfer is the column equality U(t)eᵤ = γeᵥ with |γ| = 1.
For a nonstationary periodic vertex, the return times to its coordinate
line form Tℤ, where T is the least positive return time. The complete
class's real transfer times normalize as residues t/T modulo one.
[Adjacency, transfers and periods](https://arxiv.org/html/2610.08333v1#S2)

Theorem 1.1 concerns finite sets Λ in ℝ/ℤ containing zero.
Condition (iv) requires cos(2π(x−y)) ∈ ℚ for every pair of members.
The implication (iv) → (ii) gives a connected unweighted oriented graph
with a nonstationary periodic source whose complete transfer-time set
normalizes to Λ and whose return phase at its least positive vertex
period is +1. The implication (i) → (iv) gives necessity for connected
unweighted mixed graphs, including their regular subclass.
[Theorem 1.1](https://arxiv.org/html/2610.08333v1#S1.Thmtheorem1)

Lemma 4.1 starts with a connected integer-weighted mixed graph B
and positive integer cell scales sᵥ, at least one equal to one, subject
to the edge integrality and capacity conditions (4.1). It constructs
independent cells of sizes sᵥ² with normalized inclusion Q, Q†Q = I
and HᵧQ = Q(rB), preserving the oriented case.
At a singleton source, the lifted entry at a vertex in cell v is the
quotient entry at time rt divided by sᵥ. Theorem 4.2 applies this lift
to a Cartesian power of order ℓ ≥ 2 of a connected integer-weighted
mixed graph with at least two vertices and a nonempty marked set. The
marked diagonal vertices are independent. Their amplitudes are the ℓth powers of the original amplitudes
at time rt, and every off-target entry has modulus at most 1/r.
[Lemma 4.1](https://arxiv.org/html/2610.08333v1#S4.Thmtheorem1) ·
[Theorem 4.2](https://arxiv.org/html/2610.08333v1#S4.Thmtheorem2)

The phase-one existence proof takes the positive zero and first harmonic
weights from Lemma 5.1 and equation (5.2), builds a rational skew orbit
as in Lemmas 5.3–5.4, then restricts to the source component and clears
denominators as in §5.3. The Lean coordinate construction uses an
isometric embedding with extra coordinates in place of a square
rational orthogonal extension. The phase-one case of Theorem 1.1
uses Theorem 4.2 with Cartesian exponent two. [Section 5](https://arxiv.org/html/2610.08333v1#S5) · [Completion of Theorem 1.1](https://arxiv.org/html/2610.08333v1#S5.SS3)

The regular realization uses Song's construction for unweighted oriented
graphs with ℓ = 2, singleton marked cells and sᵥ = r elsewhere.
The additional regularity argument establishes a common positive degree
on the complete transfer class via the diagonal of H². It completes the
lift to a common degree with paired equal inclusion rows and opposite
signed attachments whose contributions cancel, extending Q by zero rows
to preserve the intertwiner. The resulting regular transfer theorem
preserves the entire normalized transfer-time set of a source with a
least positive line return of phase +1, retaining that phase. The resulting regular mixed sufficiency theorem
uses the formalized phase-one oriented existence proof as its input.
[Lean endpoint](../../D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.lean)

After Question 4, Song applies Lemma 6.5 and Corollary 6.7 to restrict
the connected oriented Cayley branch to the cyclic grids with orders
1, 2, 3, 4 and 6. Song also observes that A annihilates the all-ones
vector, which supplies the zero eigenvalue in every vertex support and
forces return phase +1.
[Condition (iv)](https://arxiv.org/html/2610.08333v1#S1.I1.i4) ·
[Cayley restriction](https://arxiv.org/html/2610.08333v1#S8.p4)

## Verified locator

ArXiv:2610.08333v1, Section 8, Question 4.

> Which finite sets Λ ⊂ ℝ/ℤ containing zero and satisfying condition (iv) of Theorem 1.1 can be realized by connected regular mixed graphs? Which can be realized by connected oriented Cayley graphs?

[Question 4](https://arxiv.org/html/2610.08333v1#Thmquestion4) ·
[ArXiv v1](https://arxiv.org/abs/2610.08333v1) ·
[DOI 10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333)
