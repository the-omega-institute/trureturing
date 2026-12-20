# Subcubic extensions of a 102-point component

## Abstract

An extension bound for a rooted cubic component in the nine-cube

**Definition 1.1 (The cubic support in little-endian coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.coreSupport`

*Formalization.* `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.coreSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The listed vertices have three neighbors each within the support. They leave 175 vertices outside the closed neighborhood.

**Definition 1.2 (A proposed extension of an automorphic image above 233 vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The extension contains an image of the support under a cube automorphism and every vertex has induced degree at most three.

**Theorem 1.3 (Every such extension has at most 233 vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each vertex of the cubic support has reached the degree limit. An extension can therefore add vertices only outside its closed neighborhood. In that residual graph, a retained vertex of degree d greater than three forces at least d minus three of its neighbors to be omitted. If the vertex is itself omitted, its omission covers that same requirement.

Nonnegative integer weights give a combined requirement of 91,696. The contribution per omitted vertex is at most 2,048 plus a vertex-specific allowance. The allowances total 3,588 even if all are charged. Hence at least 44 residual vertices are omitted and the extension has at most 102 + 175 minus 44 vertices.

Pulling an extension back along a cube automorphism preserves its cardinality and induced degrees. The bound excludes this entire orbit as a component of a 258-vertex subcubic candidate in Hong, Wu and Xia's Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.coreSupport`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.result`
- Narrative reference: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9StarDegreeDeletion](../Q9StarDegreeDeletion.md)
