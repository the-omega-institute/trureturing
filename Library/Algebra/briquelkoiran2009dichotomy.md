---
bibkey: briquelkoiran2009dichotomy
authors: Irénée Briquel, Pascal Koiran
year: 2009
title: "A Dichotomy Theorem for Polynomial Evaluation"
doi: 10.1007/978-3-642-03816-7_17
url: https://perso.ens-lyon.fr/pascal.koiran/Publis/mfcs09.dichotomy_theorem.pdf
claim: "The partial permanent sums the entry products of injective partial maps. The ordinary permanent is a projection of the partial permanent using the constant −1, a construction credited to Jerrum via Bürgisser."
strata_touched:
  - D5/S3/Geometry/AngularReadouts/RookCancellation
license: citation-only
triage: anchor
---

# Briquel and Koiran on partial permanents

## Verified locator

- DOI: 10.1007/978-3-642-03816-7_17 (MFCS, pp. 187–198).
- Author copy: https://perso.ens-lyon.fr/pascal.koiran/Publis/mfcs09.dichotomy_theorem.pdf
- Section 3, author-copy pp. 6–7, defines the partial permanent using injective partial maps of a square index set and encodes those maps by Boolean constraints. Theorem 3 concerns the completeness of the resulting polynomial family.
- Section 5, author-copy p. 11, cites reference [2] for the projection that uses −1. The cited source is Peter Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*, §3.3.1, Theorem 3.7 (Jerrum), p. 42, [DOI 10.1007/978-3-662-04179-6](https://doi.org/10.1007/978-3-662-04179-6).

## Scope

The projection expresses the ordinary permanent by specializing a larger partial permanent. Bürgisser's proof adds a private edge of weight −1 for each original vertex on both sides of the bipartite graph and sums over choices of those edges at unmatched vertices. The two choices at an unmatched row already sum to zero, and a partial matching meeting every row of a square board meets every column.

The cited complexity results are stated over fields of characteristic different from two. The repository's row-only identity uses Boolean choices only at unassigned rows and holds over any commutative ring. In the repository's three-literal CNF construction those choices are realized by private row markers.
