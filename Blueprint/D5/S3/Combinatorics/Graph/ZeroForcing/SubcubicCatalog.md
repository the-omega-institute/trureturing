# Coverage certificates for connected subcubic graphs

## Abstract

A finite graph catalog can certify coverage by checking every permitted one-vertex augmentation.

**Definition 1.1 (Decode unordered edges).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.decode`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.decode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Interpret a natural number as a bit code for the strict lower triangle of an undirected adjacency matrix on Fin n.

**Definition 1.2 (Augmentation certificates).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.Certificates`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.Certificates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each proposed neighborhood of the new vertex, supply a child graph code and the images of the vertices, packed in base n plus one.

**Definition 1.3 (Check a parent row).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.checkRow`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.checkRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each nonempty neighborhood of size at most three made of vertices of degree at most two in the parent, verify membership of the child code in the next catalog. Verify that the supplied vertex map is injective and preserves adjacency in both directions.

**Definition 1.4 (Coverage up to graph isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.Covers`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.Covers` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every connected simple graph on Fin n with decidable adjacency and maximum degree at most three is isomorphic to a graph encoded by some entry in the catalog.

**Theorem 1.5 (The singleton base case).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The one-element list containing code zero covers the connected subcubic graphs of order one.

**Theorem 1.6 (From checked augmentations to coverage).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n, assume the parent list covers order n and that each parent has a certificate row passing the check against the child list. Then the child list covers order n plus one. Delete a vertex of the input graph while preserving connectivity by choosing a spanning-tree leaf. Relabel the induced graph via its parent representative. All the neighbors of the deleted vertex have degree at most two after deletion. Restoring the vertex is one of the checked augmentations. The two finite vertex sets have the same cardinality, so the checked injective adjacency equivalence yields a graph isomorphism.

**Theorem 1.7 (Checked catalogs through order six).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_through_six`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_through_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive order at most six, there exists a catalog containing an isomorphic copy of every connected subcubic graph. The five augmentation levels check 1, 3, 14, 45, and 117 neighborhoods, respectively.

**Definition 1.8 (Catalog masks through order ten).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.catalog`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.catalog` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The catalog contains 1, 1, 2, 6, 10, 29, 64, 194, 531, and 1733 edge masks in orders one through ten, respectively.

**Theorem 1.9 (Coverage through order ten).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_through_ten`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_through_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each parent at orders six through nine, enumerate the singletons, pairs, and triples among vertices with degree below three. For each such sublist, decode the corresponding child index and packed permutation. The checker validates the child index and compares every unordered vertex pair, including the new vertex. The four levels check 384, 1158, 4069, and 13807 augmentations, respectively. Equality of the parent list with the preceding level gives coverage by induction. The concrete checked instance is catalog at orders one through ten. For example, the unique augmentation of the order-one mask 0 is checked against the order-two edge mask 1 and used in covers_succ. The packed checks continue the same coverage argument through order ten. SubcubicMinimum.small_component_bound uses covers_through_ten to obtain the representative code and graph isomorphism needed to transport the verified score.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.Certificates`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.Covers`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.catalog`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.checkRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_succ`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_through_six`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.covers_through_ten`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.decode`
