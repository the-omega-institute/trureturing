# Signed Weighted LGV: Network

## Abstract

A ranked weighted quiver supplies arbitrary source and sink maps and arbitrary edge weights. Complete vertex sets include both endpoints. No endpoint injectivity, nonzero-weight, positivity or nontrivial-ring assumption is imposed.

**Definition 1.1 (RankedQuiverNetwork).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.RankedQuiverNetwork`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Network.RankedQuiverNetwork` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A weighted quiver with designated source and sink maps and a natural-valued rank strictly decreasing on every arrow. Finite vertices and arrow types are required by the all-path enumeration, rather than by the network structure itself.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The structure and its fields are: structure RankedQuiverNetwork (R : Type u) (V : Type v) (ι : Type w) [Quiver V] where source : ι → V sink : ι → V rank : V → ℕ rank_decreases : ∀ {a b : V}, (a ⟶ b) → rank b < rank a edgeWeight : ∀ {a b : V}, (a ⟶ b) → R.

**Definition 1.2 (toFinitePathNetwork).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.toFinitePathNetwork`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Network.toFinitePathNetwork` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Forget the quiver presentation and retain the finite path-network data.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: [∀ a b : V, Fintype (a ⟶ b)] (N : RankedQuiverNetwork R V ι) : FinitePathNetwork R ι where Path i j.

**Theorem 1.3 (toFinitePathNetwork weight).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.toFinitePathNetwork_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Network.toFinitePathNetwork_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The abstract finite-network weight of an actual quiver path is its product of arrow weights.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem toFinitePathNetwork_weight [Monoid R] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (N : RankedQuiverNetwork R V ι) {i j : ι} (p : Quiver.Path (N.source i) (N.sink j)) : N.toFinitePathNetwork.weight p = Quiver.Path.weight N.edgeWeight p.

**Definition 1.4 (pathMatrix).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.pathMatrix`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Network.pathMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The weighted path matrix of a ranked quiver network.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def pathMatrix [Semiring R] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (N : RankedQuiverNetwork R V ι) : Matrix ι ι R.

**Definition 1.5 (vertexFinset).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.vertexFinset`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Network.vertexFinset` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The finite set of vertices visited by a quiver path, including endpoints.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def vertexFinset [DecidableEq V] {a b : V} (p : Quiver.Path a b) : Finset V.

**Theorem 1.6 (mem vertexFinset).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.mem_vertexFinset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Network.mem_vertexFinset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Membership in the finite vertex set is equivalent to membership in the complete vertex list.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: {a b : V} (p : Quiver.Path a b) (x : V) : x ∈ vertexFinset p ↔ x ∈ p.vertices.

**Definition 1.7 (VertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.VertexDisjoint`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Network.VertexDisjoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Two paths are vertex-disjoint when their complete vertex sets are disjoint.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def VertexDisjoint [DecidableEq V] {a b c d : V} (p : Quiver.Path a b) (q : Quiver.Path c d) : Prop.

**Theorem 1.8 (not vertexDisjoint iff).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.not_vertexDisjoint_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Network.not_vertexDisjoint_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Two paths fail to be vertex-disjoint exactly when some vertex belongs to both complete vertex lists.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: {a b c d : V} (p : Quiver.Path a b) (q : Quiver.Path c d) : ¬ VertexDisjoint p q ↔ ∃ x : V, x ∈ p.vertices ∧ x ∈ q.vertices.

**Definition 1.9 (SignedVertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.SignedVertexDisjoint`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Network.SignedVertexDisjoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Pairwise vertex-disjointness, expressed through the abstract ordered LGV API.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def SignedVertexDisjoint [Monoid R] [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ} (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) : Prop.

**Definition 1.10 (instDecidablePredSignedVertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.instDecidablePredSignedVertexDisjoint`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Network.instDecidablePredSignedVertexDisjoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The indicated finite types give the displayed enumeration or decidability instance.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: instance instDecidablePredSignedVertexDisjoint [Monoid R] [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ} (N : RankedQuiverNetwork R V (Fin n)) : DecidablePred N.SignedVertexDisjoint.

**Theorem 1.11 (weight comp mul weight comp eq swap).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Network.weight_comp_mul_weight_comp_eq_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Network.weight_comp_mul_weight_comp_eq_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the two tails of paths meeting at x preserves their combined multiplicative weight.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem weight_comp_mul_weight_comp_eq_swap [CommMonoid R] (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p₁ : Quiver.Path a x) (p₂ : Quiver.Path x b) (q₁ : Quiver.Path c x) (q₂ : Quiver.Path x d) : Quiver.Path.weight N.edgeWeight (p₁.comp p₂) * Quiver.Path.weight N.edgeWeight (q₁.comp q₂) = Quiver.Path.weight N.edgeWeight (p₁.comp q₂) * Quiver.Path.weight N.edgeWeight (q₁.comp p₂).

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.RankedQuiverNetwork`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.SignedVertexDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.VertexDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.instDecidablePredSignedVertexDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.mem_vertexFinset`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.not_vertexDisjoint_iff`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.pathMatrix`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.toFinitePathNetwork`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.toFinitePathNetwork_weight`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.vertexFinset`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Network.weight_comp_mul_weight_comp_eq_swap`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Finite](Finite.md)
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Path](Path.md)
