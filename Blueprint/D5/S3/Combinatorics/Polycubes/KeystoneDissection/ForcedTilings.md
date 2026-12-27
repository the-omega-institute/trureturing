# Regions with Exactly One Chair Tiling

## Abstract

In every positive dimension other than two, scaled chairs and the orthant have exactly one tiling by unit chairs.

The notation is that of `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs`: cells are vectors of $\mathbb{Z}^{d}$, $Q_{d} = \{ 0, 1 \}^{d}$ is the block of side two, the unit chairs are the translates of $K_{o} = Q_{d} \setminus \{ o \}$ for $o \in Q_{d}$, a tiling is a partition into unit chairs, $\operatorname{double}(F)$ replaces every cell $z$ of $F$ by the block $2z + Q_{d}$, and $\operatorname{dissect}$ is the rule that cuts every chair, doubled in size, into $2^{d}$ unit chairs. An exponent on $\operatorname{double}$ or $\operatorname{dissect}$ counts repetitions.

A chair of side $2^{k + 1}$ can be cut into $2^{d}$ chairs of side $2^{k}$, each of these into smaller ones, and so on down to unit chairs. Is the result the only tiling by unit chairs? There are two versions of the question. In the first the intermediate chairs are prescribed. In the second only the unit chairs of the last step are given and no hierarchy is assumed.

**Definition 1.1 (Step-by-step dissections).**

$$\begin{aligned}&\forall(d, k \in \mathbb{N})(o \in \mathbb{Z}^{d})(T : \mathbb{N} \to \operatorname{Set}(\operatorname{Set}(\mathbb{Z}^{d}))), \;\operatorname{IsHierarchicalDissection}(k, o, T) \Leftrightarrow\\&\quad T_{k} = \{ \operatorname{double}^{k}(K_{o}) \}\\&\quad \land \;(\forall j \leq k, \;\forall P \in T_{j}, \;\exists t \subseteq \mathbb{Z}^{d}, \;\operatorname{IsChair}(t) \land P = \operatorname{double}^{j}(t))\\&\quad \land \;(\forall j \leq k, \;\forall P, R \in T_{j}, \;P \neq R \Rightarrow \operatorname{Disjoint}(P, R))\\&\quad \land \;(\forall j \leq k, \;\operatorname{union}(T_{j}) = \operatorname{double}^{k}(K_{o}))\\&\quad \land \;(\forall j < k, \;\forall P \in T_{j + 1}, \;\exists S \subseteq T_{j}, \;\operatorname{union}(S) = P)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.IsHierarchicalDissection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set $T_{j}$ is the state in which all pieces have scale $2^{j}$. It is a partition of the large chair, the coarsest level is the large chair itself, and each piece of one level is cut into pieces of the next finer level.

**Theorem 1.2 (Step-by-step dissections are unique).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d)(k \in \mathbb{N})(o \in Q_{d})(T : \mathbb{N} \to \operatorname{Set}(\operatorname{Set}(\mathbb{Z}^{d}))),\\&\quad \operatorname{IsHierarchicalDissection}(k, o, T) \Leftrightarrow\\&\quad \quad \forall j \leq k, \;T_{j} = \{ \operatorname{double}^{j}(t) \mid t \in \operatorname{dissect}^{k - j}(\{ K_{o} \}) \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isHierarchicalDissection_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This holds in every positive dimension, the plane included. Each step cuts a chair of double size, which is possible in one way by `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.isTiling_double_vadd_notched_iff`. The levels above $k$ do not matter.

**Theorem 1.3 (The scaled chair has one tiling).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d)(k \in \mathbb{N}, \;d \neq 2 \lor k \leq 1)(o \in Q_{d})(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{d})),\\&\quad \operatorname{IsTiling}(\tau, \operatorname{double}^{k}(K_{o})) \Leftrightarrow \tau = \operatorname{dissect}^{k}(\{ K_{o} \})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No hierarchy is assumed. In dimension three and higher every tiling of the large chair by unit chairs is the result of the repeated dissection, so the intermediate chairs can be recovered from the smallest pieces. This follows from `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn`, because a chair has only one tiling.

In the plane this remains true for $k \leq 1$ and fails for all larger $k$, see `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_iff`.

**Theorem 1.4 (The orthant has one tiling).**

$$\begin{aligned}&\forall(d \in \mathbb{N}, \;0 < d, \;d \neq 2),\\&\quad (\forall m \leq k \in \mathbb{N}, \;\operatorname{dissect}^{m}(\{ K_{\mathbf{1}} \}) \subseteq \operatorname{dissect}^{k}(\{ K_{\mathbf{1}} \}))\\&\quad \land \;\forall(\tau \subseteq \operatorname{Set}(\mathbb{Z}^{d})), \;\operatorname{IsTiling}(\tau, \{ x \in \mathbb{Z}^{d} \mid \forall i, \;0 \leq x_{i} \}) \Leftrightarrow\\&\quad \quad \tau = \{ T \mid \exists k \in \mathbb{N}, \;T \in \operatorname{dissect}^{k}(\{ K_{\mathbf{1}} \}) \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_orthant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the notch $\mathbf{1}$ the chair $K_{\mathbf{1}}$ is one of the pieces of the dissected chair of double size. The tilings of the chairs of side $2^{k + 1}$ are therefore nested, and their union covers the orthant. There is no other tiling of the orthant.

For $d \geq 3$ the uniqueness follows from the doubling theorem. The orthant is its own enlargement, so a tiling of it is the $k$-fold dissection of another tiling for every $k$. That tiling is itself a dissection, so its piece at the corner is $K_{\mathbf{1}}$. The $k$-fold dissection of this piece covers the chair of side $2^{k + 1}$ at the corner.

The whole space $\mathbb{Z}^{d}$ with $d \geq 2$ has more than one tiling, because a tiling can be translated.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling.iterate_dissect_bijOn`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.IsHierarchicalDissection`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isHierarchicalDissection_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_iterate_double_notched_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings.isTiling_orthant_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.existsUnique_isTiling_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs.isTiling_double_vadd_notched_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling](Doubling.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece](ForcedPiece.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
- Narrative reference: [D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs](UnitChairs.md)
