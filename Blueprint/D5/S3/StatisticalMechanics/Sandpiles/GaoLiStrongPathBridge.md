# Strong path grids and reduced integer Laplacians

## Abstract

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Definition 1.1 (kingGraph).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.kingGraph`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.kingGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.2 (kingGraph adj).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.kingGraph_adj`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.kingGraph_adj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Two distinct pairs are adjacent exactly when both absolute coordinate differences are at most one.

**Definition 1.3 (laplacian).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.laplacian`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.laplacian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Definition 1.4 (maximalStable).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalStable`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalStable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Definition 1.5 (reducedLaplacian).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.reducedLaplacian`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.reducedLaplacian` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Definition 1.6 (Integer-image condition at a sink).**

$$\forall (i: \mathbb{N}), (\forall (j: \mathbb{N}), (\forall (s: \operatorname{Fin}\left(i\right) \times \operatorname{Fin}\left(j\right)), ((\operatorname{maximalIdentityAt}\left(i, j, s\right)) \Leftrightarrow (\exists (f: \{v: \operatorname{Fin}\left(i\right) \times \operatorname{Fin}\left(j\right) // v \ne s\} \to \mathbb{Z}), (\forall (v: \{v: \operatorname{Fin}\left(i\right) \times \operatorname{Fin}\left(j\right) // v \ne s\}), (\sum_{w: \{v: \operatorname{Fin}\left(i\right) \times \operatorname{Fin}\left(j\right) // v \ne s\}} ((\operatorname{SimpleGraph}.\operatorname{lapMatrix}\left(\mathbb{Z}, \operatorname{kingGraph}\left(i, j\right), \operatorname{Subtype}.\operatorname{val}\left(v\right), \operatorname{Subtype}.\operatorname{val}\left(w\right)\right)) \cdot (f\left(w\right))) = ((\operatorname{Nat}.\operatorname{cast}\left(\operatorname{SimpleGraph}.\operatorname{degree}\left(\operatorname{kingGraph}\left(i, j\right), \operatorname{Subtype}.\operatorname{val}\left(v\right)\right)\right): \mathbb{Z})) - ((1: \mathbb{Z}))))))))$$

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt` (`✓ std3`).

*Citation.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Delete the row and column of the sink from the full degree-minus-adjacency integer Laplacian. The degree-minus-one vector on every remaining vertex belongs to the image over the integers. The literature supplies the recurrence of maximal stable configurations and the uniqueness of the recurrent representative of the zero class.

**Definition 1.7 (CMIP).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.CMIP`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.CMIP` (`✓ std3`).

*Citation.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

The integer-image condition holds for every possible sink.

**Definition 1.8 (Conjecture 6.2).**

$$(\operatorname{conjecture}) \Leftrightarrow (\forall (i: \mathbb{N}), (\forall (j: \mathbb{N}), ((2 \le i) \Rightarrow ((i \le j) \Rightarrow ((\forall (s: \operatorname{Fin}\left(i\right) \times \operatorname{Fin}\left(j\right)), (\operatorname{maximalIdentityAt}\left(i, j, s\right))) \Leftrightarrow ((i = 2) \land (j = 2 \lor \operatorname{Nat}.\operatorname{mod}\left(j, 3\right) = 1)))))))$$

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.conjecture62` (`✓ std3`).

*Citation.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

The ordered strong path grids have complete maximal identity precisely at width two and length two or length congruent to one modulo three.

**Definition 1.9 (closedPath).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.closedPath`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.closedPath` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Definition 1.10 (pathWeight).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.pathWeight`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.pathWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.11 (path neighbors).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.path_neighbors`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.path_neighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.12 (pathWeight eq).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.pathWeight_eq`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.pathWeight_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.13 (closedNeighbors kingGraph).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.closedNeighbors_kingGraph`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.closedNeighbors_kingGraph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.14 (degree add one kingGraph).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.degree_add_one_kingGraph`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.degree_add_one_kingGraph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.15 (laplacian apply).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.laplacian_apply`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.laplacian_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.16 (maximalStable eq).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalStable_eq`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalStable_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Definition 1.17 (mass).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.18 (sum pathWeight).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.sum_pathWeight`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.sum_pathWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.19 (mass eq).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_eq`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Definition 1.20 (spike).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.spike`

*Formalization.* `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.spike` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.21 (sum laplacian eq zero).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.sum_laplacian_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.sum_laplacian_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.22 (maximalIdentityAt iff grounded).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt_iff_grounded`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt_iff_grounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.23 (maximalIdentityAt iff full).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt_iff_full`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt_iff_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Strong path adjacency, exact integer sink equations and total-mass annihilation.

**Theorem 1.24 (mass vertex difference mem range).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_vertex_difference_mem_range`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_vertex_difference_mem_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

The repository's full-Laplacian formulation uses a difference of sink solutions to realize the total mass times a vertex difference. This is the compatibility argument of Gao and Li, Section 4, Lemma 4.1.

**Theorem 1.25 (mass annihilation).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_annihilation`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_annihilation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

The total mass sends each zero-sum integer vector into the full Laplacian image. This formalizes the annihilation argument following Gao and Li's Lemma 4.1.

**Theorem 1.26 (mass annihilation reduced).**

Lean statement: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_annihilation_reduced`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_annihilation_reduced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yibo Gao, Rupert Li (2021). *Compatible recurrent identities of the sandpile group and maximal stable configurations*. DOI: [10.1016/j.dam.2020.08.028](https://doi.org/10.1016/j.dam.2020.08.028). URL: <https://arxiv.org/abs/2008.10079v1>.

*Commentary.*

Grounding at the sink transports the full-Laplacian result to the reduced integer Laplacian. This gives the critical-group annihilator from the discussion following Gao and Li's Lemma 4.1.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.CMIP`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.closedNeighbors_kingGraph`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.closedPath`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.conjecture62`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.degree_add_one_kingGraph`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.kingGraph`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.kingGraph_adj`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.laplacian`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.laplacian_apply`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_annihilation`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_annihilation_reduced`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_eq`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.mass_vertex_difference_mem_range`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt_iff_full`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalIdentityAt_iff_grounded`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalStable`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.maximalStable_eq`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.pathWeight`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.pathWeight_eq`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.path_neighbors`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.reducedLaplacian`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.spike`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.sum_laplacian_eq_zero`
- Truth anchor: `D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge.sum_pathWeight`
- Dependency: [D5/S3/Combinatorics/Graph/Products/LatticeRouting](../../Combinatorics/Graph/Products/LatticeRouting.md)
