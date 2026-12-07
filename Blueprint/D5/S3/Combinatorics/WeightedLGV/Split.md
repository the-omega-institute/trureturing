# Signed Weighted LGV: Split

## Abstract

Strict rank decrease gives unique splitting at a visited vertex. Exchanging the two suffixes restores both paths when repeated and preserves their combined multiplicative weight.

**Theorem 1.1 (mem vertices comp iff).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.mem_vertices_comp_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.mem_vertices_comp_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The vertices of a composite path are the union of the vertices of its two parts. The joining vertex is present in the right-hand part.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_vertices_comp_iff {a b c x : V} (p : Quiver.Path a b) (q : Quiver.Path b c) : x ∈ (p.comp q).vertices ↔ x ∈ p.vertices ∨ x ∈ q.vertices.

**Theorem 1.2 (vertices nodup).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.vertices_nodup`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.vertices_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A path in a strictly ranked quiver visits each vertex at most once.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem vertices_nodup (N : RankedQuiverNetwork R V ι) {a b : V} (p : Quiver.Path a b) : p.vertices.Nodup.

**Theorem 1.3 (rank mem le start).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.rank_mem_le_start`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.rank_mem_le_start` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The rank of every vertex visited by a path is at most its initial rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem rank_mem_le_start (N : RankedQuiverNetwork R V ι) {a b x : V} (p : Quiver.Path a b) (hx : x ∈ p.vertices) : N.rank x ≤ N.rank a.

**Theorem 1.4 (eq start of mem vertices of rank eq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.eq_start_of_mem_vertices_of_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.eq_start_of_mem_vertices_of_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex of the same rank as the start of a ranked path is that start.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem eq_start_of_mem_vertices_of_rank_eq (N : RankedQuiverNetwork R V ι) {a b x : V} (p : Quiver.Path a b) (hx : x ∈ p.vertices) (hrank : N.rank x = N.rank a) : x = a.

**Theorem 1.5 (eq end of mem vertices of rank eq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.eq_end_of_mem_vertices_of_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.eq_end_of_mem_vertices_of_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex of the same rank as the end of a ranked path is that end.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem eq_end_of_mem_vertices_of_rank_eq (N : RankedQuiverNetwork R V ι) {a b x : V} (p : Quiver.Path a b) (hx : x ∈ p.vertices) (hrank : N.rank x = N.rank b) : x = b.

**Theorem 1.6 (eq of mem vertices of rank eq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.eq_of_mem_vertices_of_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.eq_of_mem_vertices_of_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A ranked path contains at most one vertex of each rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem eq_of_mem_vertices_of_rank_eq (N : RankedQuiverNetwork R V ι) {a b x y : V} (p : Quiver.Path a b) (hx : x ∈ p.vertices) (hy : y ∈ p.vertices) (hrank : N.rank x = N.rank y) : x = y.

**Theorem 1.7 (mem left of mem comp of rank lt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.mem_left_of_mem_comp_of_rank_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.mem_left_of_mem_comp_of_rank_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Above the joining vertex, every vertex of a composite path belongs to its left part.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_left_of_mem_comp_of_rank_lt (N : RankedQuiverNetwork R V ι) {a b c y : V} (p : Quiver.Path a b) (q : Quiver.Path b c) (hy : y ∈ (p.comp q).vertices) (hby : N.rank b < N.rank y) : y ∈ p.vertices.

**Definition 1.8 (PathSplit).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.PathSplit`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Split.PathSplit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A decomposition of p at a specified vertex x.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The structure and its fields are: structure PathSplit {a b : V} (p : Quiver.Path a b) (x : V) where left : Quiver.Path a x right : Quiver.Path x b comp_eq : left.comp right = p.

**Definition 1.9 (splitAtVertex).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A path split exists at every visited vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def splitAtVertex (_N : RankedQuiverNetwork R V ι) {a b x : V} (p : Quiver.Path a b) (hx : x ∈ p.vertices) : PathSplit p x.

**Theorem 1.10 (splitAtVertex comp).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Composing the two components of the canonical split recovers the original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem splitAtVertex_comp (N : RankedQuiverNetwork R V ι) {a b x : V} (p : Quiver.Path a b) (hx : x ∈ p.vertices) : (N.splitAtVertex p hx).left.comp (N.splitAtVertex p hx).right = p.

**Theorem 1.11 (pathSplit unique).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.pathSplit_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.pathSplit_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Two decompositions of the same ranked path at the same vertex have equal left components and equal right components.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem pathSplit_unique (N : RankedQuiverNetwork R V ι) {a b x : V} {p : Quiver.Path a b} (p₁ q₁ : Quiver.Path a x) (p₂ q₂ : Quiver.Path x b) (hp : p₁.comp p₂ = p) (hq : q₁.comp q₂ = p) : p₁ = q₁ ∧ p₂ = q₂.

**Theorem 1.12 (PathSplit.ext).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.ext`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.ext` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Any two bundled splits of a ranked path at the same vertex are equal.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem PathSplit.ext (N : RankedQuiverNetwork R V ι) {a b x : V} {p : Quiver.Path a b} {s t : PathSplit p x} (hleft : s.left = t.left) : s = t.

**Theorem 1.13 (splitAtVertex eq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical split agrees with any displayed decomposition at x.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem splitAtVertex_eq (N : RankedQuiverNetwork R V ι) {a b x : V} {p : Quiver.Path a b} (hx : x ∈ p.vertices) (p₁ : Quiver.Path a x) (p₂ : Quiver.Path x b) (hp : p₁.comp p₂ = p) : N.splitAtVertex p hx = ⟨p₁, p₂, hp⟩.

**Theorem 1.14 (splitAtVertex eq of comp).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_eq_of_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_eq_of_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

When a displayed prefix and suffix compose to the original path, they determine its canonical split at their joining vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem splitAtVertex_eq_of_comp (N : RankedQuiverNetwork R V ι) {a b x : V} (p₁ : Quiver.Path a x) (p₂ : Quiver.Path x b) (hx : x ∈ (p₁.comp p₂).vertices) : N.splitAtVertex (p₁.comp p₂) hx = ⟨p₁, p₂, rfl⟩.

**Definition 1.15 (swapFirstAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.swapFirstAt`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Split.swapFirstAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The first path obtained by exchanging the tails of p and q at x.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def swapFirstAt (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) : Quiver.Path a d.

**Definition 1.16 (swapSecondAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.swapSecondAt`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Split.swapSecondAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The second path obtained by exchanging the tails of p and q at x.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def swapSecondAt (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) : Quiver.Path c b.

**Theorem 1.17 (mem swapFirstAt vertices).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.mem_swapFirstAt_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.mem_swapFirstAt_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The first tail-swapped path contains the chosen common vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_swapFirstAt_vertices (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) : x ∈ (N.swapFirstAt p q hp hq).vertices.

**Theorem 1.18 (mem swapSecondAt vertices).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.mem_swapSecondAt_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.mem_swapSecondAt_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The second tail-swapped path contains the chosen common vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_swapSecondAt_vertices (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) : x ∈ (N.swapSecondAt p q hp hq).vertices.

**Theorem 1.19 (swapFirstAt twice).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.swapFirstAt_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.swapFirstAt_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the same two paths twice at the same vertex restores the first path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapFirstAt_twice (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) : N.swapFirstAt (N.swapFirstAt p q hp hq) (N.swapSecondAt p q hp hq) (N.mem_swapFirstAt_vertices p q hp hq) (N.mem_swapSecondAt_vertices p q hp hq) = p.

**Theorem 1.20 (swapSecondAt twice).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.swapSecondAt_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.swapSecondAt_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the same two paths twice at the same vertex restores the second path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSecondAt_twice (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) : N.swapSecondAt (N.swapFirstAt p q hp hq) (N.swapSecondAt p q hp hq) (N.mem_swapFirstAt_vertices p q hp hq) (N.mem_swapSecondAt_vertices p q hp hq) = q.

**Theorem 1.21 (mem original first of mem swapFirstAt of rank lt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.mem_original_first_of_mem_swapFirstAt_of_rank_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.mem_original_first_of_mem_swapFirstAt_of_rank_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex above the swap vertex in the first swapped path was already in the first original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_original_first_of_mem_swapFirstAt_of_rank_lt (N : RankedQuiverNetwork R V ι) {a b c d x y : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) (hy : y ∈ (N.swapFirstAt p q hp hq).vertices) (hxy : N.rank x < N.rank y) : y ∈ p.vertices.

**Theorem 1.22 (mem original second of mem swapSecondAt of rank lt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.mem_original_second_of_mem_swapSecondAt_of_rank_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.mem_original_second_of_mem_swapSecondAt_of_rank_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex above the swap vertex in the second swapped path was already in the second original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_original_second_of_mem_swapSecondAt_of_rank_lt (N : RankedQuiverNetwork R V ι) {a b c d x y : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) (hy : y ∈ (N.swapSecondAt p q hp hq).vertices) (hxy : N.rank x < N.rank y) : y ∈ q.vertices.

**Theorem 1.23 (weight swapFirstAt mul weight swapSecondAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Split.weight_swapFirstAt_mul_weight_swapSecondAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Split.weight_swapFirstAt_mul_weight_swapSecondAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Tail swapping preserves the product of the two path weights.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {ι : Type w}; variable [Quiver V]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem weight_swapFirstAt_mul_weight_swapSecondAt [CommMonoid R] (N : RankedQuiverNetwork R V ι) {a b c d x : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hp : x ∈ p.vertices) (hq : x ∈ q.vertices) : Quiver.Path.weight N.edgeWeight (N.swapFirstAt p q hp hq) * Quiver.Path.weight N.edgeWeight (N.swapSecondAt p q hp hq) = Quiver.Path.weight N.edgeWeight p * Quiver.Path.weight N.edgeWeight q.

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.PathSplit`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.eq_end_of_mem_vertices_of_rank_eq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.eq_of_mem_vertices_of_rank_eq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.eq_start_of_mem_vertices_of_rank_eq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.ext`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.mem_left_of_mem_comp_of_rank_lt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.mem_original_first_of_mem_swapFirstAt_of_rank_lt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.mem_original_second_of_mem_swapSecondAt_of_rank_lt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.mem_swapFirstAt_vertices`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.mem_swapSecondAt_vertices`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.mem_vertices_comp_iff`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.pathSplit_unique`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.rank_mem_le_start`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_comp`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_eq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.splitAtVertex_eq_of_comp`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.swapFirstAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.swapFirstAt_twice`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.swapSecondAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.swapSecondAt_twice`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.vertices_nodup`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Split.weight_swapFirstAt_mul_weight_swapSecondAt`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Network](Network.md)
