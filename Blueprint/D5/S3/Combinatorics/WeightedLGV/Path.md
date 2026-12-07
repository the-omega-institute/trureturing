# Signed Weighted LGV: Path

## Abstract

Exact-length paths are enumerated by their final arrow; a supplied strictly decreasing natural rank bounds every actual quiver path, including the trivial path. Finite hom types preserve parallel arrows.

**Definition 1.1 (ExactLength).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.ExactLength`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Path.ExactLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Paths of exactly n edges from a to b.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: abbrev ExactLength (a b : V) (n : ℕ) := {p : Path a b // p.length = n}.

**Definition 1.2 (exactLengthSuccEquiv).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.exactLengthSuccEquiv`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Path.exactLengthSuccEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A positive-length path is uniquely a shorter path followed by its last edge.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def exactLengthSuccEquiv (a b : V) (n : ℕ) : ExactLength a b (n + 1) ≃ Σ c : V, ExactLength a c n × (c ⟶ b).

**Theorem 1.3 (finite exactLength).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.finite_exactLength`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Path.finite_exactLength` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Exact-length paths are finite when vertices and edge types are finite.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem finite_exactLength [Finite V] [∀ a b : V, Finite (a ⟶ b)] (n : ℕ) (a b : V) : Finite (ExactLength a b n).

**Definition 1.4 (instFintypeExactLength).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.instFintypeExactLength`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Path.instFintypeExactLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A canonical noncomputable enumeration of exact-length paths.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: noncomputable instance instFintypeExactLength [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (a b : V) (n : ℕ) : Fintype (ExactLength a b n).

**Definition 1.5 (boundedPathsEquivSigma).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.boundedPathsEquivSigma`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Path.boundedPathsEquivSigma` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Uniformly bounded paths are indexed by their exact length.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def boundedPathsEquivSigma (a b : V) (n : ℕ) : BoundedPaths a b n ≃ Σ m : Fin (n + 1), ExactLength a b m.

**Definition 1.6 (instFintypeBoundedPaths).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.instFintypeBoundedPaths`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Path.instFintypeBoundedPaths` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Uniformly bounded paths form a finite type.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: noncomputable instance instFintypeBoundedPaths [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (a b : V) (n : ℕ) : Fintype (BoundedPaths a b n).

**Theorem 1.7 (length add rank le).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.length_add_rank_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Path.length_add_rank_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Along a path in a strictly rank-decreasing quiver, length plus final rank is at most initial rank.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem length_add_rank_le (rank : V → ℕ) (hdecrease : ∀ {a b : V}, (a ⟶ b) → rank b < rank a) {a b : V} (p : Path a b) : p.length + rank b ≤ rank a.

**Definition 1.8 (equivBoundedPathsOfRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.equivBoundedPathsOfRank`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Path.equivBoundedPathsOfRank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

In a strictly rank-decreasing quiver, every path has the source-rank bound.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def equivBoundedPathsOfRank (rank : V → ℕ) (hdecrease : ∀ {a b : V}, (a ⟶ b) → rank b < rank a) (a b : V) : Path a b ≃ BoundedPaths a b (rank a).

**Definition 1.9 (fintypeOfRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Path.fintypeOfRank`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Path.fintypeOfRank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A canonical noncomputable enumeration of all paths in a strictly rank-decreasing finite quiver.

All universe levels are arbitrary. Names are interpreted in Quiver.Path. Section notation: variable {V : Type u} [Quiver.{v} V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: noncomputable def fintypeOfRank [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (rank : V → ℕ) (hdecrease : ∀ {a b : V}, (a ⟶ b) → rank b < rank a) (a b : V) : Fintype (Path a b).

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.ExactLength`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.boundedPathsEquivSigma`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.equivBoundedPathsOfRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.exactLengthSuccEquiv`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.finite_exactLength`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.fintypeOfRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.instFintypeBoundedPaths`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.instFintypeExactLength`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Path.length_add_rank_le`
