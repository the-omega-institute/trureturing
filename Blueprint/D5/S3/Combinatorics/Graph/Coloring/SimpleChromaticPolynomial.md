# The ordinary chromatic polynomial and clique gluing

## Abstract

Coloring a finite simple graph is equivalent to coloring its symmetric digraph with acyclic color classes.

**Definition 1.1 (Chromatic polynomial from digons).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.chromaticPolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.chromaticPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Replace each undirected edge with both directed arcs and take the dichromatic polynomial of the result.

**Theorem 1.2 (Proper colorings at natural palettes).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.eval_chromaticPolynomial_nat`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.eval_chromaticPolynomial_nat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An edge with equal endpoint colors creates a monochromatic digon. A proper coloring has no monochromatic arc, so each color class is acyclic. The bijection identifies natural evaluations with proper-coloring counts.

**Theorem 1.3 (Product identity for clique gluing).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.chromaticPolynomial_glue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.chromaticPolynomial_glue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Colorings on both sides paste when they agree on the shared clique. A palette permutation relates any two injective colorings of the clique. Thus the product of the separate coloring counts equals the glued coloring count times the number of palette injections. Equality at natural palettes determines the polynomial identity.

**Theorem 1.4 (Clique number under gluing).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.cliqueNum_glue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.cliqueNum_glue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A clique meeting a fresh vertex lies in the incoming piece. If it contains only old vertices, all of its adjacencies come from the old graph, since the shared vertices already form a clique. Both sides embed in the union.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.chromaticPolynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.chromaticPolynomial_glue`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.cliqueNum_glue`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.eval_chromaticPolynomial_nat`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/DichromaticPartitionExpansion](DichromaticPartitionExpansion.md)
- Dependency: [D5/S3/Combinatorics/Graph/Domination/AlikhaniGhanbariHenningCliqueGluing](../Domination/AlikhaniGhanbariHenningCliqueGluing.md)
