# Basic

## Abstract

Weighted labels, real contractions, and finite cut entropies.

**Theorem 1.1 (weighted_sum_exchange).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.weighted_sum_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.weighted_sum_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For two finite index types, exchanging the order of a doubly weighted sum preserves its value. Each summand carries one coefficient from each index type.

Weighted Boolean occurrence labels, real contraction maps, and finite graph cut entropies.

**Definition 1.2 (Cube).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Cube`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Cube` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For a natural number n, Cube n is the type of functions from Fin n to Bool.

**Definition 1.3 (SetP).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.SetP`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.SetP` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For a natural number P, SetP P is the type of finite subsets of Fin P.

**Definition 1.4 (bit).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.bit`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.bit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For an ordered field K and a Boolean b, bit b is one when b is true and zero otherwise.

**Definition 1.5 (bits).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.bits`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.bits` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The function bits sends a Boolean cube label to its coordinatewise zero-one vector over K.

**Definition 1.6 (occ).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.occ`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.occ` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For a finite family of party subsets I and a party a, occ I a records membership of a in every subset.

**Definition 1.7 (dist).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.dist`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.dist` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For coordinate weights w and vectors x and y over K, dist w x y is the sum of w(i) times the absolute coordinate difference.

**Definition 1.8 (Spec).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Spec`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Spec` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A specification consists of left and right finite families of party subsets, their coefficient families, and proofs that every coefficient is nonnegative.

**Definition 1.9 (IsRealContractionMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsRealContractionMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsRealContractionMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A real contraction map sends every left occurrence vector to the prescribed right zero-one occurrence vector and contracts the two weighted absolute-difference distances on every pair of Boolean inputs.

**Definition 1.10 (IsBoxRealContractionMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsBoxRealContractionMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsBoxRealContractionMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A box real contraction map is a real contraction map all of whose output coordinates lie between zero and one.

**Definition 1.11 (IsBooleanContractionMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsBooleanContractionMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsBooleanContractionMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A Boolean contraction map sends left occurrence labels to right occurrence labels and contracts their weighted Hamming distances.

**Definition 1.12 (ExistsBooleanContractionMap).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.ExistsBooleanContractionMap`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.ExistsBooleanContractionMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

This proposition asserts the existence of a Boolean contraction map for the given specification.

**Definition 1.13 (clamp).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.clamp`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.clamp` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The scalar clipping function takes the maximum of zero and the minimum of its argument with one.

**Theorem 1.14 (clamp01_preserves_rcm).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.clamp01_preserves_rcm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.clamp01_preserves_rcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Clipping every output coordinate of any real contraction map to the interval from zero to one preserves its boundary values and contraction inequalities.

**Definition 1.15 (Graph).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Graph`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A finite graph model consists of a nonnegative capacity on each ordered pair of vertices and a party-to-vertex boundary map. This structure does not itself require the boundary map to be injective.

**Definition 1.16 (Matches).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Matches`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Matches` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A Boolean cut matches a party subset when the value at each boundary vertex is exactly that party's membership bit.

**Definition 1.17 (TV).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.TV`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.TV` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The weighted total variation of a scalar vertex potential is the sum over all ordered vertex pairs of capacity times absolute potential difference.

**Definition 1.18 (cost).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.cost`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.cost` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The cost of a Boolean cut is the weighted total variation of its zero-one vertex potential.

**Definition 1.19 (feasible).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.feasible`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.feasible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A party subset is feasible when at least one Boolean vertex cut matches its boundary data.

**Definition 1.20 (optimal).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.optimal`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.optimal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

For feasible boundary data, optimal chooses a matching Boolean cut of minimum cost. For infeasible boundary data it is the constant false cut.

**Definition 1.21 (entropy).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.entropy`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.entropy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The entropy value is the cost of the chosen optimal cut. Its minimum-cut interpretation requires feasible boundary data.

**Theorem 1.22 (minimum_cut).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.minimum_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.minimum_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

Whenever a party subset is feasible, its chosen optimal cut matches the boundary data and has cost at most that of every other matching cut.

**Theorem 1.23 (feasible_inj).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.feasible_inj`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.feasible_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

An injective boundary map makes every party subset feasible, without requiring a finite vertex type for this existence statement.

**Definition 1.24 (Holds).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Holds`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Holds` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

The graph inequality compares the coefficient-weighted sum of right cut entropies with the corresponding left sum.

**Definition 1.25 (Valid).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Valid`

*Formalization.* `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Valid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner (2026). *Real contraction maps and holographic entropy inequalities*. DOI: [10.48550/arXiv.2612.19239](https://doi.org/10.48550/arXiv.2612.19239). URL: <https://arxiv.org/abs/2612.19239v1>.

*Commentary.*

A specification is valid when its graph inequality holds for every finite vertex type and every nonnegative-capacity graph whose boundary map is injective.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Cube`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.ExistsBooleanContractionMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Graph`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Holds`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsBooleanContractionMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsBoxRealContractionMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.IsRealContractionMap`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Matches`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.SetP`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Spec`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.TV`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.Valid`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.bit`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.bits`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.clamp`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.clamp01_preserves_rcm`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.cost`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.dist`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.entropy`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.feasible`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.feasible_inj`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.minimum_cut`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.occ`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.optimal`
- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic.weighted_sum_exchange`
