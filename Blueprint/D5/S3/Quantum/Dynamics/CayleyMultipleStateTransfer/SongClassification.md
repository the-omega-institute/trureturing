# Connected oriented Cayley realizations in Song Question 4

## Abstract

Precisely the one-, two-, three-, four- and six-point grids occur in the connected oriented Cayley branch.

**Definition 1.1 (Cayley realizability).**

Lean statement: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.CayleyRealizable`

*Formalization.* `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.CayleyRealizable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

For a given residue set Λ and Lean universe, CayleyRealizable(Λ) holds exactly when there exist a group G in that universe with finite enumeration and decidable equality, a connection set S, a vertex u and a real time T for which Realizes S u T Λ holds.

Song asks in Question 4, “Which finite sets Λ ⊂ ℝ/ℤ containing zero and satisfying condition (iv) of Theorem 1.1 can be realized by connected regular mixed graphs? Which can be realized by connected oriented Cayley graphs?”

**Theorem 1.2 (Exact classification).**

$$\begin{aligned}&\operatorname{Question4Input}(\Lambda) \land \operatorname{CayleyRealizable}(\Lambda)\\& \iff \exists h\in \{1,2,3,4,6\}, \Lambda=\frac{1}{h}\mathbb{Z}/\mathbb{Z}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.question4_cayley_classification` (`✓ std3`). ∎

*Resolves.* `Problems/song-2026-question-four-oriented-cayley-grids` (proved) by `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.question4_cayley_classification`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"song-2026-question-four-oriented-cayley-grids","declaration_gid":"D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.question4_cayley_classification","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

For every Λ ⊆ ℝ/ℤ, the input means that Λ is finite, contains zero, and cos(2π(x−y)) is rational for all real lifts x,y of members of Λ. Cayley realizability means that there exist a finite group G, an inverse-disjoint connection set S whose underlying graph is connected, a vertex u and a real time T. No commutativity or normality condition is imposed on the Cayley data.

Use A_xy = 1_S(x⁻¹y) − 1_S(y⁻¹x), H = iA and U(t) = exp(−itH). The support of u for H has at least two distinct eigenvalues. T is the least positive real time with U(T)e_u = γe_u for a unit complex γ. The set Λ equals all residues t/T for which U(t)e_u = γe_v for some vertex v and unit γ. The Cayley column identity forces phase +1.

The forward implication uses the subgroup restriction. The reverse implication uses the admissibility of every listed grid and the witnesses with least periods 2π/√3, π, 2π/√3, π and π/√3 in the displayed order. The connected regular mixed-graph branch of Question 4 lies outside this result.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.CayleyRealizable`
- Truth anchor: `D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.question4_cayley_classification`
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix](SongSix.md)
- Dependency: [D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSmall](SongSmall.md)
