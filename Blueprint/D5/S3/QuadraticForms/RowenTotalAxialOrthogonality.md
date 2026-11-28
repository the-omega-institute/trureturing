# An axial algebra with total canonical orthogonality

## Abstract

A three-dimensional rational primitive axial algebra has total canonical orthogonality.

**Definition 1.1 (Axes for the four-scalar spectrum).**

$$\forall (L: \operatorname{LinearMap}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q}), \operatorname{Module.End}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)\right)), (\forall (x: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((\operatorname{IsAxis}\left(L, x\right)) \Leftrightarrow ((x \ne 0) \land ((L\left(x, x\right) = x) \land ((L\left(x\right) - 0\cdot 1)(L\left(x\right) - 1\cdot 1)(L\left(x\right) - 2\cdot 1)(L\left(x\right) - 3\cdot 1) = 0)))))$$

*Formalization.* `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.IsAxis` (`✓ std3`).

*Citation.* Louis Halle Rowen (2026). *The axial radical*. DOI: [10.48550/arXiv.2611.29405](https://doi.org/10.48550/arXiv.2611.29405). URL: <https://arxiv.org/abs/2611.29405v1>.

*Commentary.*

Rowen's nonzero idempotent condition and the annihilating polynomial of left multiplication are specialized to the spectrum {0, 1, 2, 3}. Endomorphism multiplication is composition.

**Definition 1.2 (The three basic fusion rules).**

$$\forall (S: \operatorname{Finset}\left(\mathbb{Q}\right)), (\forall (L: \operatorname{LinearMap}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q}), \operatorname{Module.End}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)\right)), (\forall (x: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((\operatorname{BasicFusion}\left(S, L, x\right)) \Leftrightarrow ((\forall (u: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((u \in \operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right)) \Rightarrow (\forall (v: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((v \in \operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right)) \Rightarrow (L\left(u, v\right) \in \operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right)))))) \land ((\forall (u: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((u \in \operatorname{Max.max}\left(\operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right), \operatorname{Module.End.eigenspace}\left(L\left(x\right), 1\right)\right)) \Rightarrow (\forall (v: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((v \in \operatorname{Max.max}\left(\operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right), \operatorname{Module.End.eigenspace}\left(L\left(x\right), 1\right)\right)) \Rightarrow (L\left(u, v\right) \in \operatorname{Max.max}\left(\operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right), \operatorname{Module.End.eigenspace}\left(L\left(x\right), 1\right)\right)))))) \land (\forall (r: \mathbb{Q}), ((r \in S) \Rightarrow (\forall (u: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((u \in \operatorname{Max.max}\left(\operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right), \operatorname{Module.End.eigenspace}\left(L\left(x\right), 1\right)\right)) \Rightarrow (\forall (v: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((v \in \operatorname{Module.End.eigenspace}\left(L\left(x\right), r\right)) \Rightarrow (L\left(u, v\right) \in \operatorname{Module.End.eigenspace}\left(L\left(x\right), r\right)))))))))))))$$

*Formalization.* `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.BasicFusion` (`✓ std3`).

*Citation.* Louis Halle Rowen (2026). *The axial radical*. DOI: [10.48550/arXiv.2611.29405](https://doi.org/10.48550/arXiv.2611.29405). URL: <https://arxiv.org/abs/2611.29405v1>.

*Commentary.*

The join of the actual 0- and 1-eigenspaces is their sum as rational subspaces. The three clauses give closure of the 0-eigenspace, closure of the sum, and preservation of each eigenspace under left multiplication by an element of the sum.

**Definition 1.3 (Orthogonality in Rowen's sense).**

$$\forall (S: \operatorname{Finset}\left(\mathbb{Q}\right)), (\forall (L: \operatorname{LinearMap}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q}), \operatorname{Module.End}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)\right)), (\forall (X: \operatorname{Set}\left((\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)), (\forall (R: (\operatorname{Fin}\left(3\right) \to \mathbb{Q}) \to \left((\operatorname{Fin}\left(3\right) \to \mathbb{Q}) \to \operatorname{Prop}\right)), ((\operatorname{Admissible}\left(S, L, X, R\right)) \Leftrightarrow ((\forall (x: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((x \in X) \Rightarrow (\forall (mu: \mathbb{Q}), ((mu \in S) \Rightarrow (\forall (nu: \mathbb{Q}), ((nu \in S) \Rightarrow ((mu \ne nu) \Rightarrow (\forall (u: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((u \in \operatorname{Module.End.eigenspace}\left(L\left(x\right), mu\right)) \Rightarrow (\forall (v: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((v \in \operatorname{Module.End.eigenspace}\left(L\left(x\right), nu\right)) \Rightarrow (R\left(u, v\right))))))))))))) \land ((\forall (u: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\forall (v: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((R\left(u, v\right)) \Leftrightarrow (R\left(v, u\right))))) \land ((\forall (n: \mathbb{N}), (\forall (f: \operatorname{Fin}\left(n\right) \to (\operatorname{Fin}\left(3\right) \to \mathbb{Q})), (\forall (t: \operatorname{Fin}\left(n\right) \to \mathbb{Q}), (\forall (w: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((\forall (i: \operatorname{Fin}\left(n\right)), (R\left(f\left(i\right), w\right))) \Rightarrow (R\left(\sum_{i \in \operatorname{Fin}\left(n\right)} (t\left(i\right)\cdot f\left(i\right)), w\right))))))) \land (\forall (u: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\forall (y: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\forall (v: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((R\left(u, L\left(y, v\right)\right)) \Rightarrow (R\left(L\left(y, u\right), v\right)))))))))))))$$

*Formalization.* `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.Admissible` (`✓ std3`).

*Citation.* Louis Halle Rowen (2026). *The axial radical*. DOI: [10.48550/arXiv.2611.29405](https://doi.org/10.48550/arXiv.2611.29405). URL: <https://arxiv.org/abs/2611.29405v1>.

*Commentary.*

Different eigenspaces at a chosen axis are orthogonal. The relation is symmetric and closed under finite linear combinations, and transfers any left multiplication from the second argument to the first.

**Definition 1.4 (Minimal orthogonality).**

$$\forall (S: \operatorname{Finset}\left(\mathbb{Q}\right)), (\forall (L: \operatorname{LinearMap}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q}), \operatorname{Module.End}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)\right)), (\forall (X: \operatorname{Set}\left((\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)), (\forall (u: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\forall (v: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((\operatorname{canonical}\left(S, L, X, u, v\right)) \Leftrightarrow (\forall (R: (\operatorname{Fin}\left(3\right) \to \mathbb{Q}) \to \left((\operatorname{Fin}\left(3\right) \to \mathbb{Q}) \to \operatorname{Prop}\right)), ((\operatorname{Admissible}\left(S, L, X, R\right)) \Rightarrow (R\left(u, v\right)))))))))$$

*Formalization.* `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.canonical` (`✓ std3`).

*Citation.* Louis Halle Rowen (2026). *The axial radical*. DOI: [10.48550/arXiv.2611.29405](https://doi.org/10.48550/arXiv.2611.29405). URL: <https://arxiv.org/abs/2611.29405v1>.

*Commentary.*

Intersect every relation satisfying the four conditions. The clauses are preserved under intersection, so this is the least relation described by Rowen. Symmetry gives both directions of the multiplication transfer and allows linear combinations in either argument, as in the staged definition.

**Definition 1.5 (The three-dimensional rational witness claim).**

$$(\operatorname{claim}) \Leftrightarrow (\operatorname{let} S: \operatorname{Finset}\left(\mathbb{Q}\right) := \left\{0, 1, 2, 3\right\}, \exists (L: \operatorname{LinearMap}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q}), \operatorname{Module.End}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)\right)), (\exists (X: \operatorname{Set}\left((\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)), ((\operatorname{Nontrivial}\left((\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)) \land ((\operatorname{FaithfulSMul}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)) \land ((\operatorname{Module.finrank}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right) = 3) \land ((0 \in S) \land ((1 \in S) \land ((\operatorname{IsUnit}\left((2: \mathbb{Q})\right)) \land ((\forall (mu: \mathbb{Q}), ((mu \in S) \Rightarrow (\forall (nu: \mathbb{Q}), ((nu \in S) \Rightarrow ((mu \ne nu) \Rightarrow (\operatorname{IsUnit}\left(mu - nu\right))))))) \land ((\forall (x: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\forall (y: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (L\left(x, y\right) = L\left(y, x\right)))) \land ((\operatorname{Set.Finite}\left(X\right)) \land ((\operatorname{OmegaMath.RationalSpinFactor.Generates}\left(L, X\right)) \land ((\forall (x: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((x \in X) \Rightarrow ((\operatorname{IsAxis}\left(L, x\right)) \land ((\operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right) = \operatorname{Bot.bot}) \land ((\operatorname{Module.End.eigenspace}\left(L\left(x\right), 1\right) = \operatorname{Submodule.span}\left(\mathbb{Q}, \left\{x\right\}\right)) \land (\operatorname{BasicFusion}\left(S, L, x\right))))))) \land ((\operatorname{Admissible}\left(S, L, X, \operatorname{canonical}\left(S, L, X\right)\right)) \land (\{x: \operatorname{Fin}\left(3\right) \to \mathbb{Q} | \forall (y: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\operatorname{canonical}\left(S, L, X, x, y\right))\} = \operatorname{Set.univ})))))))))))))))$$

*Formalization.* `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Louis Halle Rowen (2026). *The axial radical*. DOI: [10.48550/arXiv.2611.29405](https://doi.org/10.48550/arXiv.2611.29405). URL: <https://arxiv.org/abs/2611.29405v1>.

*Commentary.*

The present construction answers Rowen's Question 5.1(3) with a witness over the rationals. It fixes the dimension and spectrum and requires vanishing zero eigenspaces. The map L is bilinear and gives multiplication by L(x,y). The finite set X consists of primitive axes whose zero eigenspaces vanish. Generates requires every multiplication-closed subspace containing X to be the whole space. The set in the final equality is the radical of the canonical relation.

**Theorem 1.6 (The canonical relation can be total).**

$$\operatorname{let} S: \operatorname{Finset}\left(\mathbb{Q}\right) := \left\{0, 1, 2, 3\right\}, \exists (L: \operatorname{LinearMap}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q}), \operatorname{Module.End}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)\right)), (\exists (X: \operatorname{Set}\left((\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)), ((\operatorname{Nontrivial}\left((\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)) \land ((\operatorname{FaithfulSMul}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right)) \land ((\operatorname{Module.finrank}\left(\mathbb{Q}, (\operatorname{Fin}\left(3\right) \to \mathbb{Q})\right) = 3) \land ((0 \in S) \land ((1 \in S) \land ((\operatorname{IsUnit}\left((2: \mathbb{Q})\right)) \land ((\forall (mu: \mathbb{Q}), ((mu \in S) \Rightarrow (\forall (nu: \mathbb{Q}), ((nu \in S) \Rightarrow ((mu \ne nu) \Rightarrow (\operatorname{IsUnit}\left(mu - nu\right))))))) \land ((\forall (x: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\forall (y: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (L\left(x, y\right) = L\left(y, x\right)))) \land ((\operatorname{Set.Finite}\left(X\right)) \land ((\operatorname{OmegaMath.RationalSpinFactor.Generates}\left(L, X\right)) \land ((\forall (x: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), ((x \in X) \Rightarrow ((\operatorname{IsAxis}\left(L, x\right)) \land ((\operatorname{Module.End.eigenspace}\left(L\left(x\right), 0\right) = \operatorname{Bot.bot}) \land ((\operatorname{Module.End.eigenspace}\left(L\left(x\right), 1\right) = \operatorname{Submodule.span}\left(\mathbb{Q}, \left\{x\right\}\right)) \land (\operatorname{BasicFusion}\left(S, L, x\right))))))) \land ((\operatorname{Admissible}\left(S, L, X, \operatorname{canonical}\left(S, L, X\right)\right)) \land (\{x: \operatorname{Fin}\left(3\right) \to \mathbb{Q} | \forall (y: \operatorname{Fin}\left(3\right) \to \mathbb{Q}), (\operatorname{canonical}\left(S, L, X, x, y\right))\} = \operatorname{Set.univ}))))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.result` (`✓ std3`). ∎

*Resolves.* `Problems/rowen-2026-total-axial-orthogonality` (proved) by `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rowen-2026-total-axial-orthogonality","declaration_gid":"D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Louis Halle Rowen (2026). *The axial radical*. DOI: [10.48550/arXiv.2611.29405](https://doi.org/10.48550/arXiv.2611.29405). URL: <https://arxiv.org/abs/2611.29405v1>.

*Commentary.*

Take the standard basis a, b, c as idempotents. Define ab = 2a + 2b, ac = 2a + 2c, and bc = 2b + 3c, and extend by commutativity and bilinearity. The eigenbases at a, b, and c are respectively (a, b + 2a, c + 2a), (b, a + 2b, b + c), and (c, a + 2c, b + 3c), with eigenvalues (1, 2, 2), (1, 2, 3), and (1, 2, 2). The only eigenvectors at eigenvalue 1 are on the axis line, and the zero eigenspace vanishes. Left multiplication by any vector on the axis line preserves each eigenspace. The chosen axes X = {a, b, c} generate the algebra because they form a basis.

Write v = a + 2b, w = b + c, u = a + 2c, and z = b + 3c. In any admissible relation, the b-eigenspaces show that v is orthogonal to both w and b, hence to c. The c-eigenspaces give orthogonality of c to u and z. The identity v - u - 2z = -8c forces c to be orthogonal to itself and, by the c-eigenbasis, to every vector. The vectors orthogonal to the whole space form a subspace closed under all left multiplications by the transfer rule (Rowen, Lemma 3.5). The products ac and bc then put a and b in that subspace, so it is the whole space.

## References

- Truth anchor: `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.Admissible`
- Truth anchor: `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.BasicFusion`
- Truth anchor: `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.IsAxis`
- Truth anchor: `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.canonical`
- Truth anchor: `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.claim`
- Truth anchor: `D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.result`
