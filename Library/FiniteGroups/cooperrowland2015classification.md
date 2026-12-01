---
bibkey: cooperrowland2015classification
authors: Bobbe Cooper, Eric Rowland
year: 2015
title: Classification of automorphic conjugacy classes in the free group on two generators
doi: 10.1090/conm/633/12648
url: https://arxiv.org/abs/1307.8216v2
claim: "Section 5 conjectures the counts of non-root automorphic conjugacy classes of minimal length n and graph size one at weight three (3n - 11 for n at least 7) and weight five ((35n^3 - 645n^2 + 3988n - 8262)/6 for n at least 11)."
strata_touched: []
license: citation-only
triage: anchor
---

# Classification of automorphic conjugacy classes in the free group on two generators

## Verified locator

Bobbe Cooper and Eric Rowland, *Classification of automorphic conjugacy
classes in the free group on two generators*, appears in *Algorithmic
Problems of Group Theory, Their Complexity, and Applications to
Cryptography*, Contemporary Mathematics **633** (2015), pp. 13–40.
The source locators below use the printed pages of arXiv:1307.8216v2.
[DOI 10.1090/conm/633/12648](https://doi.org/10.1090/conm/633/12648) ·
[Pinned preprint](https://arxiv.org/abs/1307.8216v2) ·
[Author-hosted chapter](https://ericrowland.github.io/papers/Classification_of_automorphic_conjugacy_classes_in_the_free_group_on_two_generators.pdf)

- Section 1, pp. 2–3, states the nonincreasing Whitehead path theorem,
  identifies the four principal moves modulo inner automorphisms in
  (1.1), and derives Corollary 1.3, the principal-move minimality test.
  [Whitehead's theorem](https://arxiv.org/pdf/1307.8216v2#page=2) ·
  [Principal moves and Corollary 1.3](https://arxiv.org/pdf/1307.8216v2#page=3)
- Section 1, pp. 4–5, counts each cyclic subword together with its
  inverse, defines root words after Theorem 1.6, and proves that all
  minima of a root class are root words in Theorem 1.8.
  [Definition](https://arxiv.org/pdf/1307.8216v2#page=4) ·
  [Theorem 1.8](https://arxiv.org/pdf/1307.8216v2#page=5)
- Section 2, pp. 5–6, defines $J$ using inner automorphisms and signed
  permutations. The graph $\Gamma(W)$ has $J$-classes of minima for
  vertices and principal one-letter moves between minima for edges.
  It is connected by Whitehead's theorem, and its definition permits
  loops. [Vertices and edges](https://arxiv.org/pdf/1307.8216v2#page=5) ·
  [Connectivity](https://arxiv.org/pdf/1307.8216v2#page=6)
- Section 5 defines weight and proves its invariance among minima on
  p. 20. Two consecutive unnumbered conjectures on p. 21 concern
  non-root classes of size one. The weight-three count is $3n-11$ for
  $n\ge7$. The weight-five count is
  $(35n^3-645n^2+3988n-8262)/6$ for $n\ge11$.
  The same weight-five conjecture appears in v1 and the published
  chapter. [Weight](https://arxiv.org/pdf/1307.8216v2#page=20) ·
  [Conjecture](https://arxiv.org/pdf/1307.8216v2#page=21) ·
  [v1, §5](https://arxiv.org/pdf/1307.8216v1#page=20)

The weight-three dossier derives the count by classifying the possible
signed gaps and applying the source's Whitehead path theorem. It also
shows that a weight-three minimum with $n\ge7$ has no level principal
move, so each corresponding one-vertex graph is loopless.
[Proof](../../Problems/cooper-rowland-weight-three-singleton-classes.md#route)

The weight-five dossier counts the full automorphism orbits by passing
from minima to signed rotations of five indexed gaps. The admissible
sign cells with one through five nonzero gaps number $20,160,600,700,0$,
and each orbit has twenty records. Assigning the positive magnitudes
gives the conjectured cubic, including $691$ classes at $n=11$.
The orbit count follows from the written proof. Standalone Lean checks
cover the finite census, cubic identity and parity obstruction.
[Weight-five proof](../../Problems/cooper-rowland-weight-five-singleton-classes.md#route) ·
[Weight-five evidence](../../Problems/cooper-rowland-weight-five-singleton-classes.md#evidence)

## Prior and later literature

- Cooper and Rowland's *Growing words in the free group on two
  generators*, Lemmas 2–3 and Theorems 4 and 7, gives the earlier
  length-change and root-word criteria. [Preprint](https://arxiv.org/abs/0909.0561)
- Kapovich, Schupp and Shpilrain, *Generic properties of Whitehead's
  algorithm and isomorphism rigidity of random one-relator groups*,
  Proposition 1.2 and Definition 1.3, give peak reduction and strict
  minimality. Proposition 4.3 identifies strictly minimal orbits at a
  fixed length with cyclic rotations and signed relabelings.
  Proposition 8.1 gives a level factorization of a specified
  automorphism. Lemma 8.2 computes the stabilizers under strict minimality,
  absence of a proper power and absence of a signed relabeling symmetry.
  [Preprint](https://arxiv.org/abs/math/0303386)
- Donghi Lee, *A tighter bound for the number of words of minimum length
  in an automorphic orbit*, §5, proof of Theorem 1.4, already records
  that odd multiplicity of the less frequent generator rules out level
  moves of degree one in rank two. The level family $\Lambda(u)$
  generated by those moves therefore has cardinality one. The theorem
  assumes unequal unsigned counts when both generators occur and
  bounds the number of shortest cyclic words in a given orbit.
  [Hypothesis 1.1 and Theorem 1.4](https://arxiv.org/pdf/math/0401269v3#page=2) ·
  [Preprint, p. 11](https://arxiv.org/pdf/math/0401269v3#page=11)

The bounded search covered the retrieved Semantic Scholar citations and
a Crossref keyword query for Cooper–Rowland's weight-three singleton
count. Crossref returned the source chapter and unrelated conjugacy
results among the top matches. The OpenAlex source record reported
three citations, while retrieval of their listing was rate limited.
[Semantic Scholar citation query](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1307.8216/citations?fields=title,year,externalIds,openAccessPdf&limit=100) ·
[OpenAlex source record](https://openalex.org/W2142086445)

- *Uniform Hyperbolicity of Automorphism Orbit Graphs in Rank Two*,
  §1.2, cites Cooper–Rowland's finite graphs of minima while studying
  the geometry of whole-orbit graphs. [Preprint](https://arxiv.org/abs/2611.14566)
- *JSJ decompositions and polytopes for two-generator one-relator groups*
  uses Cooper–Rowland's Theorem 1.1 for an orbit-size bound.
  [Preprint](https://arxiv.org/abs/2101.02193)
- *Short, Highly Imprimitive Words Yield Hyperbolic One-Relator Groups*,
  §4.1 and Lemma 4.1, includes a finite census of cyclic-subgroup orbits
  through length 16, with inverse words identified.
  [Preprint](https://arxiv.org/abs/2006.15923)
- *Automorphic orbits in free groups: recent progress*, §§2–3, surveys
  Whitehead's algorithm and sizes of individual orbits.
  [Survey](https://arxiv.org/abs/2510.00889v4)

The search also covered MathDB's public search results for the arXiv
identifier, the conjectures' wording and both formulas, and checked
nearby entries citing the paper. Entry 326025 concerns weight four.
The original Khan chapter and thesis were unavailable in full text.
The examined papers and MathDB entries yielded no earlier proof of
either exact oriented enumeration. The enumeration in the dossiers
comes from the signed-gap orbit counts, with the Whitehead reduction
and odd-multiplicity obstruction credited above. Publication priority
remains unverified.
[MathDB search](https://mathdb.com/api/search?q=automorphic%20conjugacy&limit=25) ·
[MathDB nearby entry](https://mathdb.com/p/326025) ·
[Khan's chapter record](https://doi.org/10.1090/conm/349/06360)
