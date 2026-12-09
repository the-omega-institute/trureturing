# Fort parameters on finite graphs

## Abstract

Minimal forts, transversals, packings and real covers describe three zero-forcing parameters.

**Definition 1.1 (Inclusion-minimal forts).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall F \in \operatorname{Finset}\left(V\right),\; \operatorname{IsMinimalFort}\left(G, F\right) \Leftrightarrow \left(\operatorname{IsFort}\left(G, F\right) \land \left(\forall T \in \operatorname{Finset}\left(V\right),\; T \subseteq F \Rightarrow \left(\operatorname{IsFort}\left(G, T\right) \Rightarrow T = F\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/FortParameters.IsMinimalFort` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

No proper subset is a fort.

**Definition 1.2 (Fort transversals).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFortTransversal}\left(G, S\right) \Leftrightarrow \left(\forall F \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, F\right) \Rightarrow \operatorname{Nonempty}\left(\operatorname{inter}\left(S, F\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/FortParameters.IsFortTransversal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A transversal is a set that meets every fort.

**Definition 1.3 (Fort packings).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall P \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; \operatorname{IsFortPacking}\left(G, P\right) \Leftrightarrow \left(\left(\forall F \in \operatorname{Finset}\left(V\right),\; F \in P \Rightarrow \operatorname{IsFort}\left(G, F\right)\right) \land \left(\forall F \in \operatorname{Finset}\left(V\right),\; \forall T \in \operatorname{Finset}\left(V\right),\; \left(F \in P \land \left(T \in P \land F \ne T\right)\right) \Rightarrow \operatorname{Disjoint}\left(F, T\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/FortParameters.IsFortPacking` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A packing consists of forts whose distinct members are pairwise disjoint.

**Definition 1.4 (Fort packing number).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \operatorname{ft}\left(G\right) = \operatorname{sup}\left(\operatorname{packingSizes}\left(G\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/FortParameters.fortPackingNumber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural supremum ranges over cardinalities of all fort packings. The empty packing has size zero.

The fractional estimates use the all-fort feasibility predicate and objective in MojallalQuestion61Apex.

**Theorem 1.5 (Finite neighborhood membership).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall v \in V,\; \forall x \in V,\; x \in \operatorname{finiteNeighbors}\left(G, v\right) \Leftrightarrow \operatorname{Adj}\left(G, v, x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.mem_finiteNeighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in the finite neighborhood is adjacency.

**Theorem 1.6 (The whole nonempty vertex set is a fort).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] [\operatorname{Nonempty}\left(V\right)] \operatorname{IsFort}\left(G, univ\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.univ_isFort` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set is nonempty and there is no outside vertex.

**Theorem 1.7 (The second-neighbor criterion).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall F \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, F\right) \Leftrightarrow \left(\operatorname{Nonempty}\left(F\right) \land \left(\forall v \in V,\; \left(\neg v \in F\right) \Rightarrow \left(\forall x \in V,\; x \in F \Rightarrow \left(\operatorname{Adj}\left(G, v, x\right) \Rightarrow \left(\exists y \in V,\; y \in F \land \left(\operatorname{Adj}\left(G, v, y\right) \land y \ne x\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.isFort_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any outside vertex with one fort neighbor must have a distinct second fort neighbor.

**Theorem 1.8 (A fort contains a minimal fort).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall F \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, F\right) \Rightarrow \left(\exists T \in \operatorname{Finset}\left(V\right),\; T \subseteq F \land \operatorname{IsMinimalFort}\left(G, T\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.exists_minimalFort_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a fort of least cardinality among the subsets of the given fort.

**Theorem 1.9 (Zero forcing is fort transversality).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{IsZeroForcing}\left(G, \operatorname{toSet}\left(S\right)\right) \Leftrightarrow \operatorname{IsFortTransversal}\left(G, S\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.isZeroForcing_iff_isFortTransversal` (`✓ std3`). ∎

*Citation.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Section 2 gives the equivalence. The Lean proof shows that a disjoint fort stays white and that the nonempty set left white after closure is a fort.

**Theorem 1.10 (A transversal bounds ordinary zero forcing).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFortTransversal}\left(G, S\right) \Rightarrow \operatorname{Z}\left(G\right) \le \operatorname{card}\left(S\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.zeroForcingNumber_le_transversal_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each transversal is an admissible initial black set.

**Theorem 1.11 (A minimum transversal realizes the forcing number).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \exists S \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFortTransversal}\left(G, S\right) \land \operatorname{card}\left(S\right) = \operatorname{Z}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.exists_minimum_transversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full vertex set forces and the attainable cardinalities have a minimum.

**Theorem 1.12 (A packing gives a lower bound).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall P \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; \operatorname{IsFortPacking}\left(G, P\right) \Rightarrow \operatorname{card}\left(P\right) \le \operatorname{ft}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.packing_card_le_fortPackingNumber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each packing contributes its cardinality to the bounded set of packing sizes.

**Theorem 1.13 (A maximum packing exists).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \exists P \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; \operatorname{IsFortPacking}\left(G, P\right) \land \operatorname{card}\left(P\right) = \operatorname{ft}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.exists_maximum_packing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Packing sizes form a nonempty bounded set of naturals.

**Theorem 1.14 (A uniform upper bound controls the packing number).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall n \in \mathbb{N},\; \left(\forall P \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; \operatorname{IsFortPacking}\left(G, P\right) \Rightarrow \operatorname{card}\left(P\right) \le n\right) \Rightarrow \operatorname{ft}\left(G\right) \le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.fortPackingNumber_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the bound to a maximum packing.

**Theorem 1.15 (A transversal indicator is a fractional cover).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFortTransversal}\left(G, S\right) \Rightarrow \operatorname{FeasibleWeight}\left(G, \operatorname{indicator}\left(S\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.isFractionalFortCover_indicator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each fort contains at least one vertex of weight one. The other weights are zero or one.

**Theorem 1.16 (A cover gives a fractional upper bound).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall w \in V \to \mathbb{R},\; \operatorname{FeasibleWeight}\left(G, w\right) \Rightarrow \operatorname{Zstar}\left(G\right) \le \operatorname{cost}\left(w\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.fractionalZeroForcingNumber_le_cover_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cover contributes its total weight to the set of feasible costs.

**Theorem 1.17 (A uniform bound gives a fractional lower bound).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall r \in \mathbb{R},\; \left(\forall w \in V \to \mathbb{R},\; \operatorname{FeasibleWeight}\left(G, w\right) \Rightarrow r \le \operatorname{cost}\left(w\right)\right) \Rightarrow r \le \operatorname{Zstar}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.le_fractionalZeroForcingNumber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All feasible costs are at least the given bound. The all-ones cover ensures feasibility.

**Theorem 1.18 (Cost of an indicator).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{cost}\left(\operatorname{indicator}\left(S\right)\right) = (\operatorname{card}\left(S\right) : \mathbb{R})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.indicator_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every member contributes one and every nonmember contributes zero.

**Theorem 1.19 (Fractional zero forcing is bounded by ordinary zero forcing).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \operatorname{Zstar}\left(G\right) \le (\operatorname{Z}\left(G\right) : \mathbb{R})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/FortParameters.fractionalZeroForcingNumber_le_zeroForcingNumber` (`✓ std3`). ∎

*Citation.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Section 2 gives this inequality. The Lean proof takes the indicator of a minimum transversal and casts its cardinality to the reals.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.IsFortPacking`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.IsFortTransversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.IsMinimalFort`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.exists_maximum_packing`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.exists_minimalFort_subset`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.exists_minimum_transversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.fortPackingNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.fortPackingNumber_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.fractionalZeroForcingNumber_le_cover_cost`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.fractionalZeroForcingNumber_le_zeroForcingNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.indicator_cost`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.isFort_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.isFractionalFortCover_indicator`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.isZeroForcing_iff_isFortTransversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.le_fractionalZeroForcingNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.mem_finiteNeighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.packing_card_le_fortPackingNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.univ_isFort`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/FortParameters.zeroForcingNumber_le_transversal_card`
- Dependency: [D5/S3/Combinatorics/GeneralizedPetersen/ZeroForcingThree](../../GeneralizedPetersen/ZeroForcingThree.md)
- Dependency: [D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Apex](MojallalQuestion61Apex.md)
